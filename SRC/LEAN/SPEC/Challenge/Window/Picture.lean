import Challenge.Definitions.WindowRules

namespace Lean2048.Window

open LeanGtk

variable {lim : Limits}

/-- What lean-gtk paints is exactly the drawing of the current state. When its painter makes the picture of the window,
every pixel of the window gets the colour that the app's drawing commands for the state of the game give it, and no
pixel outside the window changes. This holds for every zoom, for every part of the window that is painted (`region`),
and whatever was there before. How the picture gets from lean-gtk to the screen is not part of this claim. This is
stated for the program as it runs on Linux. On Mac and Windows one more step fits the window to the screen, and no claim
covers it. -/
theorem picture_is_the_drawing_of_the_state {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame) (region : IRegion)
    (before : Surface) (p : Px) (there : region.contains ⟨p.1, p.2⟩ ∧ before.InB p.1 p.2) :
    (In (windowAt settings.scale) p → (frame.painted.render region before).get p.1 p.2 =
      colour (paint look settings.scale.factor m.shapes) p (before.get p.1 p.2)) ∧
    (¬ In (windowAt settings.scale) p →
      (frame.painted.render region before).get p.1 p.2 = before.get p.1 p.2) := sorry

/-- The picture is complete: at normal size (zoom 1) every pixel of the window that is painted gets a new colour that
does not depend on the old one, so nothing of an older picture shines through. This is stated for the program as it runs
on Linux. On Mac and Windows one more step fits the window to the screen, and no claim covers it. -/
theorem picture_covers_the_window {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame)
    (normal : settings.scale = .one) (region : IRegion) (before other : Surface) {p : Px} (hp : In wholeWindow p)
    (painted : region.contains ⟨p.1, p.2⟩) (h₁ : before.InB p.1 p.2) (h₂ : other.InB p.1 p.2) :
    (frame.painted.render region before).get p.1 p.2 = (frame.painted.render region other).get p.1 p.2 := sorry

/-- A resting tile has the colour that belongs to its number. This is about the pixels that lean-gtk paints: every pixel
of a strip in the upper left part of the tile (60 pixels wide and 11 high, above the number) gets exactly this colour,
whatever the letters look like and whatever was there before. This is for a window at normal size (zoom 1), from 0.6
seconds after the last action, as long as neither a message nor the text about the app lies over the board. This is
stated for the program as it runs on Linux. On Mac and Windows one more step fits the window to the screen, and no claim
covers it. -/
theorem tiles_have_the_colour_of_their_number {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame)
    (normal : settings.scale = .one) (still : 600 ≤ m.now - m.app.since)
    (clear : m.now - m.app.since ≤ messageStart ∨ (m.app.game.over = false ∧ m.app.game.won = false))
    (closed : m.about = false) {cell : Nat × Nat} (on : OnBoard cell) (tile : cellAt m.app.game.board cell ≠ 0) {p : Px}
    (hp : In (strip cell) p) (region : IRegion) (before : Surface)
    (there : region.contains ⟨p.1, p.2⟩ ∧ before.InB p.1 p.2) :
    Shows ((frame.painted.render region before).get p.1 p.2) (tileColor (cellAt m.app.game.board cell)) := sorry

end Lean2048.Window
