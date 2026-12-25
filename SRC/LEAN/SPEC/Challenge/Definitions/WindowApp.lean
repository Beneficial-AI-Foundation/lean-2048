/-
The app as a program of lean-gtk: a model, what each message does to it, and the picture for it. Everything here is
pure. The rules of the game, the keys, the buttons and the picture are those of CODE; nothing is decided here
again. What touches the world, random numbers and the saved file, is asked for with an `Fx` and done in Window/Main.
-/
import Challenge.Definitions.WindowPaint
import LeanGtk.App.Program
import LeanGtk.Widgets.Canvas

namespace Lean2048.Window

open LeanGtk

/-- The game with its last action (CODE/App.lean), the time of the picture on the screen in milliseconds, and the line
about the saved game if there is one, and whether the text about the app is open. The time only runs while something
moves. -/
structure Model where
  app : App
  now : Nat
  notice : Option String
  about : Bool := false

/-- What the app asks of the world. There is nothing else. -/
inductive Fx where
  /-- Random numbers for what the player just did. -/
  | roll (input : Input)
  /-- Save this game. -/
  | save (game : State)

/-- The answers. -/
inductive Reply where
  | rolled (input : Input) (rolls : Rolls)
  | saved (notice : Option String)

inductive Msg where
  | input (i : Input)
  | reply (r : Reply)
  | time (now : Nat)
  | about
  | nothing

/-- The keys held together with another, as the number that `held .linux` reads. -/
def heldNumber (m : Modifiers) : Nat :=
  (if m.shift then 1 else 0) + (if m.capsLock then 2 else 0) + (if m.control then 4 else 0) +
    (if m.alt then 8 else 0) + (if m.numLock then 16 else 0) + (if m.meta then 64 else 0)

/-- The name of a key, as `keyAction` reads it. -/
def keyName : LogicalKey → String
  | .up => "Up" | .down => "Down" | .left => "Left" | .right => "Right"
  | .character c => String.singleton c
  | _ => ""

/-- Pressing a key; letting go of it does nothing. F1 opens the text about the app. -/
def ofKey (e : KeyEvent) : Msg :=
  if e.down then
    if e.logical = .function 1 then .about else .input (.key (keyName e.logical) .linux (heldNumber e.modifiers))
  else .nothing

/-- A place in the window, in hundredths of a pixel. -/
def hundredths (l : Len) : Int := l.units * 100 / 64

/-- Letting go of the first mouse button is a click. -/
def ofPointer (e : Event) : Msg :=
  match e.raw with
  | .pointer { action := .up 1, position, .. } => .input (.click (hundredths position.x) (hundredths position.y))
  | _ => .nothing

/-- What a message does. A key or a click that stands for an action asks for random numbers, and the action happens when
they are there, with the same `App.handle` as everywhere. A changed game is saved. While the text about the app is open,
the next key or click only closes it. -/
def update (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) :=
  match msg with
  | .input i =>
    if m.about then ({ m with about := false }, [])
    else (m, if (m.app.actionOf i m.now).isSome then [.app (.roll i)] else [])
  | .reply (.rolled i r) =>
    let app := m.app.handle i m.now r
    ({ m with app }, if app.game = m.app.game then [] else [.app (.save app.game)])
  | .reply (.saved notice) => ({ m with notice }, [])
  | .time now => ({ m with now := max m.now now }, [])
  | .about => ({ m with about := true }, [])
  | .nothing => (m, [])

/-- The version of the app. SRC/PACKAGE/package.py checks that it is the same everywhere. -/
def version : String := "1.0.0"

/-- The text about the app, over the board. -/
def aboutShapes : List Shape :=
  let line := fun (y : Int) (bold : Bool) (text : String) => Shape.text .message 6000 y 1500 .left ink [(bold, text)]
  [ .box .message 4000 20200 50000 50000 600 frame,
    .box .message 4500 20700 49000 49000 300 cream,
    .text .message 6000 24500 3000 .left ink [(true, "Lean 2048 " ++ version)],
    line 29500 false "The game 2048 with its rules written and proved in Lean 4.",
    line 35000 false "This is a remake, not the official version. The original 2048",
    line 37300 false "was created by Gabriele Cirulli, who is not involved in this",
    line 39600 false "remake (github.com/gabrielecirulli/2048, MIT licence).",
    line 45100 false "The window is drawn by lean-gtk, a toolkit written in Lean by",
    line 47400 false "the Beneficial AI Foundation (MIT licence).",
    line 52900 false "Font: Clear Sans, © 2012 Intel Corporation,",
    line 55200 false "Apache License 2.0.",
    line 64000 true "Press a key or click to go on." ]

/-- The shapes on the screen: those of the game, the line about the saved game, and the text about the app. -/
def Model.shapes (m : Model) : List Shape :=
  m.app.screen m.now ++ (m.notice.map fun text =>
    Shape.text .page 4000 18100 1300 .left ⟨0xa3, 0x3a, 0x2e⟩ [(false, text)]).toList ++
  if m.about then aboutShapes else []

/-- The size of the window in pixels. -/
def windowSize : Size := ⟨580, 816⟩

/-- A view that shows drawing commands made for the zoom of the screen. -/
def sheet (commands : Rat → DisplayList) : View Msg :=
  .emit { kind := .custom "Lean 2048"
          props := { minimum := windowSize, clipped := true, accessibilityLabel := some "2048"
                     accessibilityRole := some .image
                     draw := some fun _ scale _ => commands scale.factor } }

/-- The program. -/
def program (look : Look) (first : Model) : Program Model Msg Fx Reply where
  init := (first, [])
  update := update
  scene m :=
    { title := "Lean 2048", content := sheet fun zoom => paint look zoom m.shapes
      options := { initial := some windowSize, minimum := some windowSize, maximum := some windowSize } }
  subscriptions m :=
    [.rawKeys ofKey, .activated fun e _ => ofPointer e] ++
      if m.app.moving m.now then [.frames fun f => .time (f.time / 1000000)] else []
  onEffect _ r := some (.reply r)

end Lean2048.Window
