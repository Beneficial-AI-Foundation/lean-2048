/-
The app as a program of lean-gtk: a model, what each message does to it, and the picture for it. Everything here is
pure. The rules of the game, the keys, the buttons and the picture are those of SRC/LEAN; nothing is decided here
again. What touches the world, random numbers and the saved file, is asked for with an `Fx` and done in Window/Main.
-/
import Window.Paint
import LeanGtk.App.Program
import LeanGtk.Widgets.Canvas

namespace Lean2048.Window

open LeanGtk

/-- The game with its last action (CODE/App.lean), the time of the picture on the screen in milliseconds, and the line
about the saved game if there is one. The time only runs while something moves. -/
structure Model where
  app : App
  now : Nat
  notice : Option String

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

/-- Pressing a key; letting go of it does nothing. -/
def ofKey (e : KeyEvent) : Msg :=
  if e.down then .input (.key (keyName e.logical) .linux (heldNumber e.modifiers)) else .nothing

/-- A place in the window, in hundredths of a pixel. -/
def hundredths (l : Len) : Int := l.units * 100 / 64

/-- Letting go of the first mouse button is a click. -/
def ofPointer (e : Event) : Msg :=
  match e.raw with
  | .pointer { action := .up 1, position, .. } => .input (.click (hundredths position.x) (hundredths position.y))
  | _ => .nothing

/-- What a message does. A key or a click that stands for an action asks for random numbers, and the action happens when
they are there, with the same `App.handle` as everywhere. A changed game is saved. -/
def update (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) :=
  match msg with
  | .input i => (m, if (m.app.actionOf i m.now).isSome then [.app (.roll i)] else [])
  | .reply (.rolled i r) =>
    let app := m.app.handle i m.now r
    ({ m with app }, if app.game = m.app.game then [] else [.app (.save app.game)])
  | .reply (.saved notice) => ({ m with notice }, [])
  | .time now => ({ m with now := max m.now now }, [])
  | .nothing => (m, [])

/-- The shapes on the screen: those of the game, and the line about the saved game. -/
def Model.shapes (m : Model) : List Shape :=
  m.app.screen m.now ++ (m.notice.map fun text =>
    Shape.text .page 4000 18100 1300 .left ⟨0xa3, 0x3a, 0x2e⟩ [(false, text)]).toList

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
