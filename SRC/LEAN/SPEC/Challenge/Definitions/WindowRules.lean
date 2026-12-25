/-
The words the claims about the window are written with. Nothing here runs in the app.
-/
import Challenge.Definitions.WindowApp
import Challenge.Definitions.Rules
import LeanGtk.App.Windows
import LeanGtk.Tree.Paint
import LeanGtk.Graphics.Denote

namespace Lean2048.Window

open LeanGtk

/-- The pixels of the window at normal size (one pixel for each unit). -/
def wholeWindow : IRect := ⟨0, 0, 580, 816⟩

/-- The pixels of the window on a screen with this scale. -/
def windowAt (scale : Scale) : IRect := scale.snapRectAt ⟨0, 0⟩ ⟨0, 0, 580, 816⟩

/-- A strip in the upper left part of the tile in a cell, above its number: 60 pixels wide and 11 pixels high,
3 pixels away from the left and the top edge of the tile. -/
def strip (cell : Nat × Nat) : IRect :=
  ⟨58 + 121 * cell.2, 220 + 121 * cell.1, 118 + 121 * cell.2, 231 + 121 * cell.1⟩

/-- The pixel lies in the rectangle. -/
def In (r : IRect) (p : Px) : Prop := r.contains ⟨p.1, p.2⟩

/-- The pixel has exactly this red, green and blue, and nothing shines through. -/
def Shows (pixel : Rgba) (c : Color) : Prop :=
  pixel.r = .ofNat c.r ∧ pixel.g = .ofNat c.g ∧ pixel.b = .ofNat c.b ∧ pixel.a = 255

/-- The colour the drawing commands give to a pixel that had the colour `before`. -/
def colour (commands : DisplayList) (p : Px) (before : Rgba) : Rgba := commands.denote p before

/-- The model after a list of messages. -/
def Model.after (m : Model) (messages : List Msg) : Model := messages.foldl (fun m msg => (update msg m).1) m

/-- `frame` is a picture that lean-gtk prepares for the model `m`, with the function it uses for every picture, in a window
of the size the program asks for: `settings` are the scale of the screen and the like, `old` is what was there before. -/
def Pictured {lim : Limits} (look : Look) (m : Model) (settings : Snapshot.Context lim)
    (frame : Snapshot.Frame Model Msg Fx lim) : Prop :=
  settings.constraints = .tight windowSize ∧ settings.origin = ⟨0, 0⟩ ∧ settings.clip = none ∧
  ∃ first old asked, Snapshot.buildWith Snapshot.keyed settings (program look first) old ⟨m, asked⟩ = .ok frame

/-- One use of the program: `machine` is what lean-gtk's window runtime has become after a start and any inputs,
`messages` are those the program has got so far, and `asked` is everything the runtime was asked to do. -/
def Used {lim : Limits} (look : Look) (first : Model) (machine : Windows.Machine Model Msg Fx Reply lim)
    (messages : List Msg) (asked : List (Cmd Msg Fx)) : Prop :=
  ∃ seen records slots, Windows.Run (program look first) .ordinary machine seen records slots ∧
    messages = seen.map (·.2) ∧ asked = (records ++ slots).map (·.2.command)

end Lean2048.Window
