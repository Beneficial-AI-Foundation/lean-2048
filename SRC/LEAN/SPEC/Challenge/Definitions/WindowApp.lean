/-
The app as a program of lean-gtk: a model, what each message does to it, and the picture for it. Everything here is
pure. The rules of the game, the keys, the buttons and the picture are those of CODE; nothing is decided here
again. What touches the world, random numbers and the saved file, is asked for with an `Fx` and done in Window/World.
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
  | closeAbout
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

/-- What closes the window with the text about the app: a click there, or a key. Not Shift and the like, and
not F1, which may still be held down from opening it. -/
def ofAbout (e : Event) : Msg :=
  match e.raw with
  | .pointer { action := .up 1, .. } => .closeAbout
  | .key { down := true, logical, .. } =>
    if logical ∈ [.shift, .control, .alt, .meta, .function 1] then .nothing else .closeAbout
  | _ => .nothing

/-- While the text about the app is open, closing a window closes only that. -/
def ofWindow (e : WindowEvent) : Msg := if e = .closeRequested then .closeAbout else .nothing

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
  | .closeAbout => ({ m with about := false }, [])
  | .nothing => (m, [])

/-- The version of the app. SRC/PACKAGE/package.py checks that it is the same everywhere. -/
def version : String := "1.0.0"

/-- The size of the text about the app in pixels. -/
def aboutSize : Size := ⟨500, 500⟩

/-- The text about the app, with its upper left corner here. -/
def aboutText (left top : Int) : List Shape :=
  let line := fun (y : Int) (bold : Bool) (text : String) =>
    Shape.text .message (left + 2000) (top + y) 1500 .left ink [(bold, text)]
  [ .text .message (left + 2000) (top + 4300) 3000 .left ink [(true, "Lean 2048 " ++ version)],
    line 9300 false "The game 2048 with its rules written and proved in Lean 4.",
    line 14800 false "This is a remake, not the official version. The original 2048",
    line 17100 false "was created by Gabriele Cirulli, who is not involved in this",
    line 19400 false "remake (github.com/gabrielecirulli/2048, MIT licence).",
    line 24900 false "The window is drawn by lean-gtk, a toolkit written in Lean by",
    line 27200 false "the Beneficial AI Foundation (MIT licence).",
    line 32700 false "Font: Clear Sans, © 2012 Intel Corporation,",
    line 35000 false "Apache License 2.0.",
    line 43800 true "Press a key or click to go on." ]

/-- The text about the app in a window of its own. -/
def aboutPage : List Shape := .box .page 0 0 50000 50000 0 cream :: aboutText 0 0

/-- The text about the app over the board, for systems where lean-gtk shows one window only. -/
def aboutOverBoard : List Shape :=
  [.box .message 4000 20200 50000 50000 600 frame, .box .message 4500 20700 49000 49000 300 cream] ++ aboutText 4000 20200

/-- The shapes in the window of the game: those of the game, and the line about the saved game. -/
def Model.shapes (m : Model) : List Shape :=
  m.app.screen m.now ++ (m.notice.map fun text =>
    Shape.text .page 4000 18100 1300 .left ⟨0xa3, 0x3a, 0x2e⟩ [(false, text)]).toList

/-- The size of the window in pixels. -/
def windowSize : Size := ⟨580, 816⟩

/-- The mouse pointer: a hand over a button that a click would press. -/
def hand (m : Model) (x y : Int) : Option PointerShape :=
  if !m.about && (buttons m.app.game (m.now - m.app.since)).any (·.covers x y) then some .pointer else none

/-- A view that shows drawing commands made for the zoom of the screen, with this mouse pointer. -/
def sheet (size : Size) (label : String) (pointer : Point → Option PointerShape) (commands : Rat → DisplayList) :
    View Msg :=
  .emit { kind := .custom "Lean 2048"
          props := { minimum := size, clipped := true, accessibilityLabel := some label
                     accessibilityRole := some .image, pointer := some pointer
                     draw := some fun _ scale _ => commands scale.factor } }

/-- A window of exactly this size. -/
def fixed (size : Size) : WindowOptions := { initial := some size, minimum := some size, maximum := some size }

/-- The window with the text about the app. -/
def aboutKey : WindowKey := .named "about"

/-- The program. The text about the app has a window of its own; until that is closed, a key or a click in either window
only closes it. -/
def program (look : Look) (first : Model) : Program Model Msg Fx Reply where
  init := (first, [])
  update := update
  scene m :=
    let game : Scene Msg :=
      { title := "Lean 2048", options := fixed windowSize
        content := sheet windowSize "2048" (fun p => hand m (hundredths p.x) (hundredths p.y)) fun zoom =>
          paint look zoom m.shapes }
    if m.about then
      game.addWindow aboutKey "About Lean 2048" (options := fixed aboutSize)
        (sheet aboutSize "About Lean 2048" (fun _ => none) fun zoom => paint look zoom aboutPage)
    else game
  subscriptions m :=
    [.inWindow .main (.rawKeys ofKey), .inWindow .main (.activated fun e _ => ofPointer e)] ++
      (if m.app.moving m.now then [.frames fun f => .time (f.time / 1000000)] else []) ++
      if m.about then [.inWindow aboutKey (.activated fun e _ => ofAbout e), .windowEvents ofWindow] else []
  onEffect _ r := some (.reply r)

end Lean2048.Window
