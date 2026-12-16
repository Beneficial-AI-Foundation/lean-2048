import Challenge.Definitions.Rules

namespace Lean2048

/-- The picture has the text "Game over!" exactly when no direction would change the board. The
message fades in, so this is about the picture from two seconds after the last action on. -/
theorem game_over_is_shown_exactly_when_no_move_is_left {s : State} (h : Reachable s) {t : Nat}
    (ht : finished ≤ t) :
    "Game over!" ∈ textsOf .message (draw s t) ↔ ∀ d, ¬ CanMove s.board d := sorry

/-- After a move that changed the board, the picture has the text "You win!" exactly when this move
made a 2048 tile, no tile was 2048 or higher before, and another move is still possible. This is
about the picture from two seconds after the move on. -/
theorem win_is_shown_exactly_when_2048_is_first_made {s : State} (h : Reachable s) (d : Dir)
    (r : Rolls) (hp : Playing s) (hm : CanMove s.board d) {t : Nat} (ht : finished ≤ t) :
    "You win!" ∈ textsOf .message (draw (step s (.move d) r) t) ↔
      (∀ cell, OnBoard cell → cellAt s.board cell < 2048) ∧ 2048 ∈ mergedOnBoard d s.board ∧
      ∃ d', CanMove (step s (.move d) r).board d' := sorry

end Lean2048
