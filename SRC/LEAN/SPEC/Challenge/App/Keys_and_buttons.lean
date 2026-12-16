import Challenge.Definitions.Rules

namespace Lean2048

/-- The arrow keys and the keys W, A, S and D make the move in their direction, as long as Shift,
Control, Command or Alt is not held down. -/
theorem arrow_keys_and_wasd_move (a : App) (now : Nat) (r : Rolls) {m : Nat} (hm : held m = false) :
    (∀ key ∈ ["Up", "w"], (a.handle (.key key m) now r).game = step a.game (.move .up) r) ∧
    (∀ key ∈ ["Left", "a"], (a.handle (.key key m) now r).game = step a.game (.move .left) r) ∧
    (∀ key ∈ ["Down", "s"], (a.handle (.key key m) now r).game = step a.game (.move .down) r) ∧
    (∀ key ∈ ["Right", "d"], (a.handle (.key key m) now r).game = step a.game (.move .right) r) := sorry

/-- A click on "New Game" or "Try again" begins a new game, and a click on "Keep going" goes on with
this one. -/
theorem buttons_do_what_they_say (a : App) (now : Nat) (r : Rolls) {b : Button}
    (hb : b ∈ buttons a.game (now - a.since)) {x y : Int} (hc : b.covers x y = true) :
    (b.label = "Keep going" ∧ (a.handle (.click x y) now r).game = step a.game .keepGoing r) ∨
    ((b.label = "New Game" ∨ b.label = "Try again") ∧
      (a.handle (.click x y) now r).game = step a.game .newGame r) := sorry

/-- A click that hits no button changes nothing. -/
theorem clicks_beside_the_buttons_do_nothing (a : App) (now : Nat) (r : Rolls) {x y : Int}
    (hc : ∀ b ∈ buttons a.game (now - a.since), b.covers x y = false) :
    a.handle (.click x y) now r = a := sorry

/-- Every button that can be clicked is in the picture, with its text in the middle of the area that
reacts to clicks. -/
theorem buttons_are_where_they_are_drawn (s : State) (t : Nat) {b : Button} (hb : b ∈ buttons s t) :
    ∃ y color, b.covers (b.x + b.w / 2) y = true ∧
      .text .button (b.x + b.w / 2) y 1800 .middle color [(true, b.label)] ∈ draw s t := sorry

end Lean2048
