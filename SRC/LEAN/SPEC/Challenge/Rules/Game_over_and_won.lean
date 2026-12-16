import Challenge.Definitions.Rules

namespace Lean2048

/-- In these claims a game is "over" and "You win!" waits for an answer exactly when the rules say so. Over:
no direction would change the board. "You win!": there is a tile of 2048 or more, "Keep going" was not
chosen in this game, and a move is still possible. -/
theorem over_and_won_are_exact {s : State} (h : Reachable s) :
    (s.over = true ↔ ∀ d, ¬ CanMove s.board d) ∧
    (s.won = true ↔ (∃ cell, OnBoard cell ∧ 2048 ≤ cellAt s.board cell) ∧ s.keep = false ∧
      ∃ d, CanMove s.board d) := sorry

end Lean2048
