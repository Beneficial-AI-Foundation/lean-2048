/-
The app around the game: which action a key or a click stands for, when the animation started, and
the list of shapes written as commands for the window. Everything here is still pure; reading the
clock, the random numbers and the saved file is in CODE/Main.lean.
-/
import Challenge.Definitions.Draw

namespace Lean2048

/-- The game and the time of the last action that moved something on the board. -/
structure App where
  game : State
  since : Nat
deriving DecidableEq, Repr

/-- The systems the app runs on. -/
inductive Desktop where
  | mac | windows | linux
deriving DecidableEq, Repr

/-- What the window reports. `state` is the number Tk gives for the keys that are held down together with
the key; `x` and `y` are where the player clicked, in hundredths of a pixel. -/
inductive Input where
  | key (name : String) (system : Desktop) (state : Nat)
  | click (x y : Int)
  | tick
deriving DecidableEq, Repr

/-- Is Shift, Control, Alt or Command (Option, the Windows key of Linux) held down? In Tk's number each key
has its own power of two, and not the same one on every system: 8 is Command on a Mac and Alt on Linux,
but on Windows it is Num Lock. -/
def held (system : Desktop) (state : Nat) : Bool :=
  let keys := match system with
    | .mac => [1, 4, 8, 16]
    | .windows => [1, 4, 131072]
    | .linux => [1, 4, 8, 64]
  keys.any fun key => state / key % 2 == 1

/-- The keys of the original: arrow keys, WASD, the vi keys HJKL, and R for a new game. -/
def keyAction (name : String) : Option Action :=
  if name ∈ ["Up", "w", "W", "k", "K"] then some (.move .up)
  else if name ∈ ["Right", "d", "D", "l", "L"] then some (.move .right)
  else if name ∈ ["Down", "s", "S", "j", "J"] then some (.move .down)
  else if name ∈ ["Left", "a", "A", "h", "H"] then some (.move .left)
  else if name ∈ ["r", "R"] then some .newGame
  else none

/-- The action a key or a click stands for, if any. -/
def App.actionOf (a : App) (i : Input) (now : Nat) : Option Action :=
  match i with
  | .key name system state => if held system state then none else keyAction name
  | .click x y => ((buttons a.game (now - a.since)).find? (·.covers x y)).map (·.action)
  | .tick => none

/-- The app's answer to one report of the window: the game takes one `step`, or nothing happens. The
animation starts again when the board changed or a new game began. -/
def App.handle (a : App) (i : Input) (now : Nat) (r : Rolls) : App :=
  match a.actionOf i now with
  | none => a
  | some action =>
    let game := step a.game action r
    { game := game,
      since := if game.board ≠ a.game.board ∨ action = .newGame then now else a.since }

/-- What is on the screen now. -/
def App.screen (a : App) (now : Nat) : List Shape := draw a.game (now - a.since)

/-- The screen is still changing, so the window should ask again soon. -/
def App.moving (a : App) (now : Nat) : Bool := decide (now - a.since < finished)

/-! ### Commands for the window (see CODE/window.tcl) -/

def hexDigits (n : Nat) : String :=
  String.ofList [Nat.digitChar (n / 16 % 16), Nat.digitChar (n % 16)]

def Color.command (c : Color) : String := "#" ++ hexDigits c.r ++ hexDigits c.g ++ hexDigits c.b

def Align.command : Align → String
  | .left => "w"
  | .middle => "center"
  | .right => "e"

def numbers (ns : List Int) : String := " ".intercalate (ns.map toString)

/-- The name of a layer; the window shows a hand over the layer `button`. -/
def Layer.command : Layer → String
  | .page => "page" | .score => "score" | .best => "best" | .gain => "gain"
  | .button => "button" | .grid => "grid" | .tile => "tile" | .message => "message"

def Shape.command : Shape → String
  | .box layer x y w h radius fill =>
    s!"box {layer.command} {numbers [x, y, w, h, radius]} {fill.command}"
  | .text layer x y size align color pieces =>
    s!"text {layer.command} {numbers [x, y, size]} {align.command} {color.command}" ++
      String.join (pieces.map fun (bold, content) =>
        " " ++ (if bold then "bold" else "normal") ++ " {" ++ content ++ "}")
  | .glow layer x y level => s!"glow {layer.command} {numbers [x, y]} {level}"
  | .veil layer x y w h radius fill percent =>
    s!"veil {layer.command} {numbers [x, y, w, h, radius]} {fill.command} {percent}"

/-- The commands that draw the shapes. -/
def commands (shapes : List Shape) : String :=
  "\n".intercalate ("clear" :: shapes.map Shape.command)

end Lean2048
