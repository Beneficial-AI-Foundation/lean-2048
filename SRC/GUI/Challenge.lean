import Window.Rules

namespace Lean2048.Window

open LeanGtk

variable {lim : Limits}

/-- What lean-gtk paints is exactly the drawing of the current state. When its painter makes the picture of the window,
every pixel of the window gets the colour that the app's drawing commands for the state of the game give it, and no pixel
outside the window changes. This holds for every zoom, for every part of the window that is painted (`region`), and
whatever was there before. How the picture gets from lean-gtk to the screen is not part of this claim. -/
theorem picture_is_the_drawing_of_the_state {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame) (region : IRegion)
    (before : Surface) (p : Px) (there : region.contains ⟨p.1, p.2⟩ ∧ before.InB p.1 p.2) :
    (In (windowAt settings.scale) p → (frame.painted.render region before).get p.1 p.2 =
      colour (paint look settings.scale.factor m.shapes) p (before.get p.1 p.2)) ∧
    (¬ In (windowAt settings.scale) p →
      (frame.painted.render region before).get p.1 p.2 = before.get p.1 p.2) := sorry

/-- The picture is complete: at normal size (zoom 1) every pixel of the window that is painted gets a new colour that does not
depend on the old one, so nothing of an older picture shines through. -/
theorem picture_covers_the_window {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame)
    (normal : settings.scale = .one) (region : IRegion) (before other : Surface) {p : Px} (hp : In wholeWindow p)
    (painted : region.contains ⟨p.1, p.2⟩) (h₁ : before.InB p.1 p.2) (h₂ : other.InB p.1 p.2) :
    (frame.painted.render region before).get p.1 p.2 = (frame.painted.render region other).get p.1 p.2 := sorry

/-- A resting tile has the colour that belongs to its number. This is about the pixels that lean-gtk paints: every pixel
of a strip in the upper left part of the tile (60 pixels wide and 11 high, above the number) gets exactly this colour,
whatever the letters look like and whatever was there before. This is for a window at normal size (zoom 1), from 0.6
seconds after the last action, as long as neither a message nor the text about the app lies over the board. -/
theorem tiles_have_the_colour_of_their_number {look : Look} {m : Model} {settings : Snapshot.Context lim}
    {frame : Snapshot.Frame Model Msg Fx lim} (pictured : Pictured look m settings frame)
    (normal : settings.scale = .one) (still : 600 ≤ m.now - m.app.since)
    (clear : m.now - m.app.since ≤ messageStart ∨ (m.app.game.over = false ∧ m.app.game.won = false))
    (closed : m.about = false) {cell : Nat × Nat} (on : OnBoard cell) (tile : cellAt m.app.game.board cell ≠ 0) {p : Px}
    (hp : In (strip cell) p) (region : IRegion) (before : Surface)
    (there : region.contains ⟨p.1, p.2⟩ ∧ before.InB p.1 p.2) :
    Shows ((frame.painted.render region before).get p.1 p.2) (tileColor (cellAt m.app.game.board cell)) := sorry

/-- A click on a button that is on the screen does what the button says, all the way from lean-gtk's report of the mouse:
the program asks for random numbers, and when they come, the game takes the step of that button. (While the text about the
app is open, a click only closes it.) -/
theorem click_on_a_button_works (m : Model) (closed : m.about = false) (e : Event) (x y : Len)
    (up : ∃ click : PointerEvent, e.raw = .pointer click ∧ click.action = .up 1 ∧ click.position = ⟨x, y⟩)
    {b : Button} (there : b ∈ buttons m.app.game (m.now - m.app.since))
    (on : b.covers (hundredths x) (hundredths y) = true) :
    ∃ i, update (ofPointer e) m = (m, [.app (.roll i)]) ∧
      ∀ r, (update (.reply (.rolled i r)) m).1.app.game = step m.app.game b.action r := sorry

/-- The arrow keys move the tiles, all the way from lean-gtk's report of the key, if Shift, Control, Alt and the Windows
key are not held down. (While the text about the app is open, a key only closes it.) -/
theorem arrow_keys_work (m : Model) (closed : m.about = false) (e : KeyEvent) (down : e.down = true)
    (free : e.modifiers.shift = false ∧ e.modifiers.control = false ∧ e.modifiers.alt = false ∧
      e.modifiers.meta = false)
    {d : Dir} (pressed : (e.logical, d) ∈ [(LogicalKey.up, Dir.up), (.down, .down), (.left, .left), (.right, .right)]) :
    ∃ i, update (ofKey e) m = (m, [.app (.roll i)]) ∧
      ∀ r, (update (.reply (.rolled i r)) m).1.app.game = step m.app.game (.move d) r := sorry

/-- Every change of the game is saved at once: when a message changes the game, the program asks to save exactly the new
game, and nothing else. -/
theorem every_change_is_saved (msg : Msg) (m : Model) (changed : (update msg m).1.app.game ≠ m.app.game) :
    (update msg m).2 = [.app (.save (update msg m).1.app.game)] := sorry

/-- Besides its window, the program does only two things: it asks for random numbers, and it saves the game that is being
played. In every use, everything it asks lean-gtk to do is one of these two. It never asks for a file dialog, the
clipboard, a web address, a notification or anything else that lean-gtk offers. -/
theorem program_only_asks_for_random_numbers_and_saving {look : Look} {first : Model}
    {machine : Windows.Machine Model Msg Fx Reply lim} {messages : List Msg} {asked : List (Cmd Msg Fx)}
    (used : Used look first machine messages asked) :
    ∀ c ∈ asked, (∃ i, c = .app (.roll i)) ∨
      ∃ past, past <+: messages ∧ c = .app (.save (first.after past).app.game) := sorry

/-- In every use of the program, whatever lean-gtk reports to it and in whatever order, the game follows the rules: from
any saved text it only reaches states that a player can get to by allowed steps. The windows that lean-gtk draws from
are always those the program made for such a state, never for a half-finished one. -/
theorem window_always_plays_by_the_rules {look : Look} {saved : String} {r : Rolls} {now : Nat}
    {notice : Option String} {machine : Windows.Machine Model Msg Fx Reply lim} {messages : List Msg}
    {asked : List (Cmd Msg Fx)}
    (used : Used look { app := { game := start saved r, since := now }, now, notice } machine messages asked) :
    Reachable machine.state.model.app.game ∧
    ∃ shown : Model, Reachable shown.app.game ∧ ∀ first, (program look first).windows shown lim
      machine.state.cfg.context.scale = .ok machine.state.declared := sorry

end Lean2048.Window
