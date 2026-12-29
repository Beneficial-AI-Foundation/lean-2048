import Challenge.Definitions.WindowRules

namespace Lean2048.Window

open LeanGtk

variable {lim : Limits}

/-- A click on a button that is on the screen does what the button says, all the way from lean-gtk's report of the
mouse: the program asks for random numbers, and when they come, the game takes the step of that button. (While the text
about the app is open, a click only closes it.) This is stated for the program as it runs on Linux. On Mac and Windows
one more step fits the window to the screen, and no claim covers it. -/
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

/-- The program asks to save every change of the game at once: when a message changes the game, it asks to save exactly
the new game, and nothing else. (Writing the file is not part of the proof.) -/
theorem every_change_is_saved (msg : Msg) (m : Model) (changed : (update msg m).1.app.game ≠ m.app.game) :
    (update msg m).2 = [.app (.save (update msg m).1.app.game)] := sorry

/-- Besides drawing its window, the program asks lean-gtk for only two things: random numbers, and to save the game that
is being played. In every use, everything it asks lean-gtk to do is one of these two. It never asks for a file dialog,
the clipboard, a web address, a notification or anything else that lean-gtk offers. (Opening the saved game at the start
is not part of this claim.) This is stated for the program as it runs on Linux. On Mac and Windows one more step fits
the window to the screen, and no claim covers it. -/
theorem program_only_asks_for_random_numbers_and_saving {look : Look} {first : Model}
    {machine : Windows.Machine Model Msg Fx Reply lim} {messages : List Msg} {asked : List (Cmd Msg Fx)}
    (used : Used look first machine messages asked) :
    ∀ c ∈ asked, (∃ i, c = .app (.roll i)) ∨
      ∃ past, past <+: messages ∧ c = .app (.save (first.after past).app.game) := sorry

/-- In every use of the program, whatever lean-gtk reports to it and in whatever order, the game follows the rules: from
any saved text it only reaches states that a player can get to by allowed steps. The windows that lean-gtk draws from
are always those the program made for such a state, never for a half-finished one. This is stated for the program as it
runs on Linux. On Mac and Windows one more step fits the window to the screen, and no claim covers it. -/
theorem window_always_plays_by_the_rules {look : Look} {saved : String} {r : Rolls} {now : Nat}
    {notice : Option String} {machine : Windows.Machine Model Msg Fx Reply lim} {messages : List Msg}
    {asked : List (Cmd Msg Fx)}
    (used : Used look { app := { game := start saved r, since := now }, now, notice } machine messages asked) :
    Reachable machine.state.model.app.game ∧
    ∃ shown : Model, Reachable shown.app.game ∧ ∀ first, (program look first).windows shown lim
      machine.state.cfg.context.scale = .ok machine.state.declared := sorry

end Lean2048.Window
