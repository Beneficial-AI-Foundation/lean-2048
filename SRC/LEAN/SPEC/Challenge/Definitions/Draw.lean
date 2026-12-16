/-
What is on the screen: a pure function from the game's state and the time since the last action to a
list of shapes. The window only puts these shapes on the screen.

Sizes, colours, texts and timings are those of the original 2048 by Gabriele Cirulli
(style/main.scss, index.html; MIT licence, see LICENSE), moved up a little to fit in a window.
All lengths are in hundredths of a pixel, all times in milliseconds.
-/
import Challenge.Definitions.Game

namespace Lean2048

/-- A colour: red, green and blue from 0 to 255. -/
structure Color where
  r : Nat
  g : Nat
  b : Nat
deriving DecidableEq, Repr

/-- What a shape is for. -/
inductive Layer where
  | page | score | best | gain | button | grid | tile | message
deriving DecidableEq, Repr

/-- Where a text is anchored: at its left end, its middle or its right end. -/
inductive Align where
  | left | middle | right
deriving DecidableEq, Repr

/-- The things the window can draw. `x` and `y` are the left top corner of a box, and the anchor of
a text (vertically its middle). A text is a list of pieces, each bold or not. -/
inductive Shape where
  | box (layer : Layer) (x y w h radius : Int) (fill : Color)
  | text (layer : Layer) (x y : Int) (size : Nat) (align : Align) (color : Color)
      (pieces : List (Bool × String))
  | glow (layer : Layer) (x y : Int) (level : Nat)
  | veil (layer : Layer) (x y w h radius : Int) (fill : Color) (percent : Nat)
deriving DecidableEq, Repr

/-! ### Colours -/

def cream : Color := ⟨0xfa, 0xf8, 0xef⟩
def ink : Color := ⟨0x77, 0x6e, 0x65⟩
def light : Color := ⟨0xf9, 0xf6, 0xf2⟩
def white : Color := ⟨0xff, 0xff, 0xff⟩
def frame : Color := ⟨0xbb, 0xad, 0xa0⟩
def cellColor : Color := ⟨0xcd, 0xc1, 0xb4⟩
def labelColor : Color := ⟨0xee, 0xe4, 0xda⟩
def buttonColor : Color := ⟨0x8f, 0x7a, 0x66⟩
def overColor : Color := ⟨0xee, 0xe4, 0xda⟩
def wonColor : Color := ⟨0xed, 0xc2, 0x2e⟩

/-- `part` thousandths of `top` over `bottom`. -/
def blend (top bottom : Color) (part : Nat) : Color :=
  let mix := fun (a b : Nat) => (a * part + b * (1000 - part) + 500) / 1000
  ⟨mix top.r bottom.r, mix top.g bottom.g, mix top.b bottom.b⟩

/-- The background of a tile. -/
def tileColor (v : Nat) : Color :=
  match v with
  | 2 => ⟨0xee, 0xe4, 0xda⟩
  | 4 => ⟨0xed, 0xe0, 0xc8⟩
  | 8 => ⟨0xf2, 0xb1, 0x79⟩
  | 16 => ⟨0xf5, 0x95, 0x63⟩
  | 32 => ⟨0xf6, 0x7c, 0x5f⟩
  | 64 => ⟨0xf6, 0x5e, 0x3b⟩
  | 128 => ⟨0xed, 0xcf, 0x72⟩
  | 256 => ⟨0xed, 0xcc, 0x61⟩
  | 512 => ⟨0xed, 0xc8, 0x50⟩
  | 1024 => ⟨0xed, 0xc5, 0x3f⟩
  | 2048 => ⟨0xed, 0xc2, 0x2e⟩
  | _ => ⟨0x3c, 0x3a, 0x32⟩

/-- The colour of the number on a tile. -/
def numberColor (v : Nat) : Color := if v ≤ 4 then ink else light

/-- The size of the number on a tile. -/
def numberSize (v : Nat) : Nat :=
  if v < 100 then 5500 else if v < 1000 then 4500 else if v ≤ 2048 then 3500 else 3000

/-- The golden glow around the tiles from 128 to 2048: level 1 to 5, 0 for none. -/
def glowLevel (v : Nat) : Nat :=
  match v with
  | 128 => 1
  | 256 => 2
  | 512 => 3
  | 1024 => 4
  | 2048 => 5
  | _ => 0

/-- How much white the thin edge of a glowing tile has, in thousandths. -/
def edgePart (v : Nat) : Nat := [0, 143, 190, 238, 286, 333].getD (glowLevel v) 0

/-! ### Timing -/

/-- One coordinate of a CSS timing curve with control values `a` and `b`, at `s` thousandths. -/
def curveAt (a b s : Nat) : Nat :=
  let u := 1000 - s
  (3 * u * u * s * a + 3 * u * s * s * b + s * s * s * 1000) / 1000000000

/-- The curve parameter at which the first coordinate reaches `x`, by halving. -/
def curveFind (a b x : Nat) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | n + 1, low, high =>
    let s := (low + high) / 2
    if curveAt a b s < x then curveFind a b x n s high else curveFind a b x n low s

/-- A CSS timing curve `cubic-bezier(x1, y1, x2, y2)`, everything in thousandths. -/
def curve (x1 y1 x2 y2 : Nat) (x : Nat) : Nat :=
  if x = 0 then 0 else if 1000 ≤ x then 1000
  else curveAt y1 y2 (curveFind x1 x2 x 11 0 1000)

def ease : Nat → Nat := curve 250 100 250 1000
def easeInOut : Nat → Nat := curve 420 0 580 1000
def easeIn : Nat → Nat := curve 420 0 1000 1000

/-- How much of an animation has passed, in thousandths: it starts at `delay` and lasts `length`. -/
def progress (t delay length : Nat) : Nat := min 1000 ((t - delay) * 1000 / length)

/-- After this time the tiles stand still. -/
def settled : Nat := 300

/-- A message starts to appear at this time. -/
def messageStart : Nat := 1200

/-- After this time nothing on the screen changes until the next action. -/
def finished : Nat := 2000

/-! ### Places -/

def windowWidth : Int := 58000
def windowHeight : Int := 81600
def left : Int := 4000
def boardTop : Int := 20200

/-- The left edge of a column of tiles, and the top edge of a row. -/
def columnLeft (c : Nat) : Int := left + 1500 + 12100 * (c : Int)
def rowTop (r : Nat) : Int := boardTop + 1500 + 12100 * (r : Int)

/-- The side of a tile. -/
def tileSide : Int := 10700

/-! ### Tiles -/

/-- A tile with the number `v`. `x` and `y` are the left top corner it has at full size, `scale` is
its size and `solid` how visible it is, both in thousandths. -/
def tileShapes (x y : Int) (scale solid v : Nat) : List Shape :=
  if scale = 0 then [] else
  let side := tileSide * (scale : Int) / 1000
  let dx := (tileSide - side) / 2
  let fill := blend (tileColor v) cellColor solid
  let glow := if glowLevel v = 0 ∨ scale < 900 then [] else [Shape.glow .tile x y (glowLevel v)]
  let edge := if edgePart v = 0 then [] else
    [Shape.box .tile (x + dx) (y + dx) side side 300 (blend white fill (edgePart v))]
  let rim : Int := if edgePart v = 0 then 0 else 100
  glow ++ edge ++
  [ .box .tile (x + dx + rim) (y + dx + rim) (side - 2 * rim) (side - 2 * rim) (300 - rim) fill,
    .text .tile (x + tileSide / 2) (y + tileSide / 2) (numberSize v * scale / 1000) .middle
      (blend (numberColor v) fill solid) [(true, toString v)] ]

/-- A tile standing still in a cell. -/
def restingTile (cell : Nat × Nat) (v : Nat) : List Shape :=
  tileShapes (columnLeft cell.2) (rowTop cell.1) 1000 1000 v

/-- A point between `a` and `b`, `part` thousandths of the way. -/
def between (a b : Int) (part : Nat) : Int := a + (b - a) * (part : Int) / 1000

/-- A tile on its journey. -/
def glidingTile (g : Glide) (t : Nat) : List Shape :=
  let part := easeInOut (progress t 0 100)
  tileShapes (between (columnLeft g.start.2) (columnLeft g.stop.2) part)
    (between (rowTop g.start.1) (rowTop g.stop.1) part) 1000 1000 g.value

/-- The size of a merged tile: it pops up to 1.2 and shrinks to 1. -/
def popScale (t : Nat) : Nat :=
  let p := progress t 100 200
  if p ≤ 500 then ease (2 * p) * 1200 / 1000 else 1200 - ease (2 * p - 1000) * 200 / 1000

/-- The size and visibility of a new tile: it grows from nothing. -/
def appearScale (t : Nat) : Nat := ease (progress t 100 200)

/-- The tile in one cell while the board is still moving: a new tile grows, tiles on their way to
the cell glide there, and a merged tile pops up over the two it was made of. -/
def movingTile (e : Effects) (cell : Nat × Nat) (v t : Nat) : List Shape :=
  let x := columnLeft cell.2
  let y := rowTop cell.1
  if e.born.contains cell then tileShapes x y (appearScale t) (appearScale t) v
  else
    match e.glides.filter fun g => g.stop == cell with
    | [] => restingTile cell v
    | [g] => glidingTile g t
    | several => several.flatMap (glidingTile · t) ++ tileShapes x y (popScale t) 1000 v

/-- All tiles, `t` milliseconds after the last action. -/
def tiles (s : State) (t : Nat) : List Shape :=
  allCells.flatMap fun cell =>
    let v := cellAt s.board cell
    if v = 0 then []
    else if settled ≤ t then restingTile cell v
    else movingTile s.effects cell v t

/-! ### Title, scores, texts -/

/-- The width of a number in the bold font at 25 pixels (from the font's own table of widths). -/
def scoreWidth (n : Nat) : Int :=
  ((Nat.toDigits 10 n).map fun c =>
    if c = '0' ∨ c = '1' ∨ c = '4' ∨ c = '7' then (1563 : Int) else 1470).sum

/-- A box with a label and a number, its right edge at `x`. -/
def scoreBox (layer : Layer) (x : Int) (label : String) (n : Nat) : List Shape :=
  let w := scoreWidth n + 5000
  [ .box .page (x - w) 1600 w 5500 300 frame,
    .text .page (x - w / 2) 3250 1300 .middle labelColor [(true, label)],
    .text layer (x - w / 2) 5450 2500 .middle white [(true, toString n)] ]

/-- The right edge of the score box. -/
def scoreRight (s : State) : Int := left + 50000 - (scoreWidth s.best + 5000) - 487

/-- The points of the last move float up from the score and fade, as in the original. -/
def gainShapes (s : State) (t : Nat) : List Shape :=
  if s.effects.points = 0 ∨ 600 ≤ t then []
  else
    let part := easeIn (progress t 0 600)
    let y : Int := 5350 - 75 * (part : Int) / 10
    let under := if y < 1600 then cream else frame
    [.text .gain (scoreRight s - 3000) y 2500 .right (blend ink under (900 * (1000 - part) / 1000))
      [(true, "+" ++ toString s.effects.points)]]

/-! ### Buttons -/

/-- A button: what it does, its text and its place. -/
structure Button where
  action : Action
  label : String
  x : Int
  y : Int
  w : Int
  h : Int
deriving DecidableEq, Repr

def newGameButton : Button := ⟨.newGame, "New Game", left + 37124, 12000, 12876, 4000⟩
def keepGoingButton : Button := ⟨.keepGoing, "Keep going", left + 12265, boardTop + 34100, 13338, 4000⟩
def tryAgainButton : Button := ⟨.newGame, "Try again", left + 26989, boardTop + 34100, 11645, 4000⟩
def tryAgainAlone : Button := { tryAgainButton with x := left + 19627 }

/-- The buttons on the screen. -/
def buttons (s : State) (t : Nat) : List Button :=
  newGameButton ::
    (if t ≤ messageStart then []
     else if s.over then [tryAgainAlone]
     else if s.won then [keepGoingButton, tryAgainButton]
     else [])

/-- The point lies on the button. -/
def Button.covers (b : Button) (x y : Int) : Bool :=
  decide (b.x ≤ x ∧ x < b.x + b.w ∧ b.y ≤ y ∧ y < b.y + b.h)

def Button.shapes (b : Button) (fill color : Color) : List Shape :=
  [ .box .button b.x b.y b.w b.h 300 fill,
    .text .button (b.x + b.w / 2) (b.y + 2075) 1800 .middle color [(true, b.label)] ]

/-! ### Messages -/

/-- "Game over!" or "You win!" over the board, fading in. -/
def messageShapes (s : State) (t : Nat) : List Shape :=
  if t ≤ messageStart then []
  else
    let part := ease (progress t messageStart 800)
    let show_ := fun (veil : Color) (color : Color) (text : String) (bs : List Button) =>
      let under := blend veil cellColor (part / 2)
      [ Shape.veil .message left boardTop 50000 50000 600 veil (part / 20),
        .text .message (left + 25000) (boardTop + 25200) 6000 .middle (blend color under part)
          [(true, text)] ]
      ++ bs.flatMap fun b => b.shapes (blend buttonColor under part) (blend light under part)
    if s.over then show_ overColor ink "Game over!" [tryAgainAlone]
    else if s.won then show_ wonColor light "You win!" [keepGoingButton, tryAgainButton]
    else []

/-! ### The whole window -/

/-- The texts and boxes that never change. -/
def pageShapes : List Shape :=
  [ .box .page 0 0 windowWidth windowHeight 0 cream,
    .text .page left 6400 8000 .left ink [(true, "2048")],
    .text .page left 14150 1800 .left ink
      [(false, "Join the numbers and get to the "), (true, "2048 tile!")] ]
  ++ newGameButton.shapes buttonColor light ++
  [ .box .grid left boardTop 50000 50000 600 frame ]
  ++ (allCells.map fun cell =>
      .box .grid (left + 1500 + 12125 * (cell.2 : Int)) (boardTop + 1500 + 12125 * (cell.1 : Int))
        10625 10625 300 cellColor)
  ++
  [ .text .page left 73100 1800 .left ink
      [(true, "HOW TO PLAY: "), (false, "Use your "), (true, "arrow keys"),
       (false, " to move the tiles. When")],
    .text .page left 75700 1800 .left ink
      [(false, "two tiles with the same number touch, they "), (true, "merge into one!")],
    .text .page left 78300 1200 .left ink
      [(true, "NOTE: "), (false, "This is Lean 2048, a remake. It is not the official version of 2048.")],
    .text .page left 80000 1200 .left ink
      [(false, "The original 2048 was created by "), (true, "Gabriele Cirulli"),
       (false, ", who is not involved in this remake.")] ]

/-- Everything in the window, from back to front, `t` milliseconds after the last action. -/
def draw (s : State) (t : Nat) : List Shape :=
  pageShapes
  ++ scoreBox .score (scoreRight s) "SCORE" s.score
  ++ scoreBox .best (left + 50000) "BEST" s.best
  ++ tiles s t
  ++ messageShapes s t
  ++ gainShapes s t

end Lean2048
