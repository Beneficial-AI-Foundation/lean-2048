/-
How the shapes of CODE/Draw.lean become drawing commands of lean-gtk. Pure: the same shapes, fonts and zoom always
give the same commands. What the commands mean, pixel by pixel, is defined and proved in lean-gtk.
-/
import Challenge.Definitions.App
import LeanGtk.Graphics.DisplayList
import LeanGtk.Text.Render
import LeanGtk.Text.Measure

namespace Lean2048.Window

open LeanGtk

/-- What the window needs besides the shapes: the two faces of Clear Sans, and the soft glow around a tile, blurred
once when the app starts. -/
structure Look where
  normal : Fallback .default
  bold : Fallback .default
  glow : Mask

/-- A length in hundredths of a pixel, `zoom` times enlarged, to the nearest 1/64 of a pixel. -/
def len (zoom : Rat) (hundredths : Int) : Len := Len.ofRat (hundredths * zoom / 100)

def rgba (c : Color) : Rgba := .ofRgb (.ofNat c.r) (.ofNat c.g) (.ofNat c.b)

/-- The colour, `percent` solid. -/
def seeThrough (c : Color) (percent : Nat) : Rgba :=
  .ofStraight ⟨.ofNat c.r, .ofNat c.g, .ofNat c.b, .ofNat ((255 * percent + 50) / 100)⟩

/-- A rectangle by its left top corner, width and height. -/
def rect (zoom : Rat) (x y w h : Int) : Rect :=
  ⟨len zoom x, len zoom y, len zoom (x + w), len zoom (y + h)⟩

/-! ### Text -/

/-- The words set in one face: positions of the letters and the width of the whole. Nothing if the font is damaged. -/
def setWords (look : Look) (size : Len) (piece : Bool × String) : Option (ShapedRun .default) :=
  (shape (if piece.1 then look.bold else look.normal) size piece.2).toOption

/-- The letters of the pieces, one piece behind the other. -/
def letters (color : Rgba) (baseline : Len) : Len → List (ShapedRun .default) → List DisplayList
  | _, [] => []
  | x, run :: rest =>
    ((run.paint (.solid color) ⟨x, baseline⟩).toOption.map TextPaint.displayList).toList ++
      letters color baseline (x + ⟨run.advance⟩) rest

/-- How far below the middle of a line its letters stand: half of what the font rises above the baseline more than it
goes below it. -/
def drop (look : Look) (size : Len) : Len :=
  let line := look.bold.primary.line
  .ofRat (size.toRat * (line.ascender + line.descender : Int) / (2 * look.bold.primary.unitsPerEm))

def textCommands (look : Look) (zoom : Rat) (x y : Int) (size : Nat) (align : Align) (color : Color)
    (pieces : List (Bool × String)) : DisplayList :=
  let size' := len zoom size
  let runs := pieces.filterMap (setWords look size')
  let width : Len := ⟨(runs.map fun run => (run.advance : Int)).sum⟩
  let start := match align with
    | .left => len zoom x
    | .middle => len zoom x - ⟨width.units / 2⟩
    | .right => len zoom x - width
  .container (letters (rgba color) (len zoom y + drop look size') start runs)

/-! ### The glow of the tiles from 128 to 2048 -/

/-- The glow of the original is a shadow of 30 pixels around a square 10 pixels larger than the tile. -/
def glowMask (zoom : Rat) : Mask :=
  let half := (len zoom 6350).toRat.floor
  let side := (2 * half).toNat
  Blur.blurR (44 * zoom).floor.toNat (Mask.ofFn (-half) (-half) side side fun _ _ => 255)

/-- How solid the glow is, from 0 to 255: 0.2381, 0.31746, 0.39683, 0.47619 and 0.55556 in the original. -/
def glowStrength (level : Nat) : Nat := [0, 61, 81, 101, 121, 142].getD level 0

/-! ### Shapes -/

/-- The pixels a rectangle touches. Lengths count 1/64 of a pixel. -/
def pixels (r : Rect) : IRect :=
  ⟨r.x0.units / 64, r.y0.units / 64, (r.x1.units + 63) / 64, (r.y1.units + 63) / 64⟩

/-- The pixels a shape may paint. For a line of text: the whole width of the window, and 0.7 times the size of the
letters above and below its middle. For the glow: 108 pixels to each side of the middle of the tile. -/
def reach (zoom : Rat) : Shape → IRect
  | .box _ x y w h _ _ | .veil _ x y w h _ _ _ => pixels (rect zoom x y w h)
  | .text _ _ y size _ _ _ => pixels (rect zoom 0 (y - 7 * size / 10) windowWidth (14 * size / 10))
  | .glow _ x y _ => pixels (rect zoom (x + 5350 - 10800) (y + 5350 - 10800) 21600 21600)

/-- What a shape paints. -/
def content (look : Look) (zoom : Rat) : Shape → DisplayList
  | .box _ x y w h radius fill => .roundedRect (rect zoom x y w h) (len zoom radius) (.solid (rgba fill))
  | .text _ x y size align color pieces => textCommands look zoom x y size align color pieces
  | .glow _ x y level =>
    .shadow (look.glow.shift ((len zoom (x + 5350)).units / 64) ((len zoom (y + 5350)).units / 64))
      ⟨0, 0, 0, .ofStraight ⟨0xf3, 0xd7, 0x74, .ofNat (glowStrength level)⟩⟩
  | .veil _ x y w h radius fill percent =>
    .roundedRect (rect zoom x y w h) (len zoom radius) (.solid (seeThrough fill percent))

/-- The drawing command for a shape: its content, and nothing outside its reach. -/
def paintShape (look : Look) (zoom : Rat) (s : Shape) : DisplayList :=
  .clip (.rect (reach zoom s)) (content look zoom s)

/-- The drawing commands for a list of shapes, from back to front. -/
def paint (look : Look) (zoom : Rat) (shapes : List Shape) : DisplayList :=
  .container (shapes.map (paintShape look zoom))

end Lean2048.Window
