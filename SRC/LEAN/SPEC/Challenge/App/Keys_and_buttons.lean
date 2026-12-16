import Challenge.Definitions.Rules

namespace Lean2048

/-- The keys do what they did in the original: the arrow keys, W, A, S, D and H, J, K, L make the move in their
direction, and R begins a new game. Capital letters, as typed with Caps Lock on, do the same. This is for a key
pressed without Shift, Control, Alt or Command. -/
theorem keys_do_what_they_should (a : App) (now : Nat) (r : Rolls) {system : Desktop} {state : Nat}
    (h : held system state = false) :
    (∀ key ∈ ["Up", "w", "W", "k", "K"],
      (a.handle (.key key system state) now r).game = step a.game (.move .up) r) ∧
    (∀ key ∈ ["Left", "a", "A", "h", "H"],
      (a.handle (.key key system state) now r).game = step a.game (.move .left) r) ∧
    (∀ key ∈ ["Down", "s", "S", "j", "J"],
      (a.handle (.key key system state) now r).game = step a.game (.move .down) r) ∧
    (∀ key ∈ ["Right", "d", "D", "l", "L"],
      (a.handle (.key key system state) now r).game = step a.game (.move .right) r) ∧
    (∀ key ∈ ["r", "R"], (a.handle (.key key system state) now r).game = step a.game .newGame r) := sorry

/-- Which keys count as held down, in Tk's numbers. On a Mac: Shift 1, Control 4, Command 8 and Option 16, but
not Caps Lock 2, and not 96, which a Mac adds for every arrow key. On Windows: Shift 1, Control 4 and Alt 131072, but not Caps Lock 2 and Num Lock 8. On Linux:
Shift 1, Control 4, Alt 8 and the Windows key 64, but not Caps Lock 2 and Num Lock 16. -/
theorem held_keys_are_recognised :
    (∀ locks ∈ [0, 2, 96, 2 + 96], held .mac locks = false ∧
      ∀ key ∈ [1, 4, 8, 16], held .mac (locks + key) = true) ∧
    (∀ locks ∈ [0, 2, 8, 2 + 8], held .windows locks = false ∧
      ∀ key ∈ [1, 4, 131072], held .windows (locks + key) = true) ∧
    (∀ locks ∈ [0, 2, 16, 2 + 16], held .linux locks = false ∧
      ∀ key ∈ [1, 4, 8, 64], held .linux (locks + key) = true) := sorry

/-- The player is never left without a button. At every moment "New Game" can be clicked, "Keep going" can be
clicked exactly while the text "You win!" is in the picture, and "Try again" exactly while "You win!" or "Game
over!" is in the picture. -/
theorem buttons_are_there_when_needed (s : State) (t : Nat) :
    (∃ b ∈ buttons s t, b.label = "New Game") ∧
    ((∃ b ∈ buttons s t, b.label = "Keep going") ↔ "You win!" ∈ textsOf .message (draw s t)) ∧
    ((∃ b ∈ buttons s t, b.label = "Try again") ↔
      "You win!" ∈ textsOf .message (draw s t) ∨ "Game over!" ∈ textsOf .message (draw s t)) := sorry

/-- A click on "New Game" or "Try again" begins a new game, and a click on "Keep going" goes on with
this one. -/
theorem buttons_do_what_they_say (a : App) (now : Nat) (r : Rolls) {b : Button}
    (hb : b ∈ buttons a.game (now - a.since)) {x y : Int} (hc : b.covers x y = true) :
    (b.label = "Keep going" ∧ (a.handle (.click x y) now r).game = step a.game .keepGoing r) ∨
    ((b.label = "New Game" ∨ b.label = "Try again") ∧
      (a.handle (.click x y) now r).game = step a.game .newGame r) := sorry

/-- The buttons in the picture are exactly the ones that can be clicked, and each has its text in the middle of
the area that reacts to clicks. -/
theorem buttons_are_where_they_are_drawn (s : State) (t : Nat) :
    textsOf .button (draw s t) = (buttons s t).map (·.label) ∧
    ∀ b ∈ buttons s t, ∃ y color, b.covers (b.x + b.w / 2) y = true ∧
      .text .button (b.x + b.w / 2) y 1800 .middle color [(true, b.label)] ∈ draw s t := sorry

/-- Nothing else changes anything: not time passing, not a key pressed together with Shift, Control, Alt or
Command, not any other key, and not a click beside the buttons. -/
theorem everything_else_does_nothing (a : App) (now : Nat) (r : Rolls) :
    a.handle .tick now r = a ∧
    (∀ key system state, (held system state = true ∨ key ∉ ["Up", "Down", "Left", "Right",
        "w", "a", "s", "d", "h", "j", "k", "l", "r", "W", "A", "S", "D", "H", "J", "K", "L", "R"]) →
      a.handle (.key key system state) now r = a) ∧
    (∀ x y, (∀ b ∈ buttons a.game (now - a.since), b.covers x y = false) →
      a.handle (.click x y) now r = a) := sorry

end Lean2048
