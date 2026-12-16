import Challenge.Definitions.Rules

namespace Lean2048

/-- From 0.3 seconds after the last action on, the picture shows exactly the board: a cell with a
tile shows its number once, an empty cell shows no number, and there is no tile anywhere else. -/
theorem picture_shows_the_board (s : State) {t : Nat} (ht : settled ≤ t) :
    (∀ cell, OnBoard cell → numbersIn cell (draw s t) =
      if cellAt s.board cell = 0 then [] else [toString (cellAt s.board cell)]) ∧
    (textsOf .tile (draw s t)).length =
      (allCells.filter fun cell => cellAt s.board cell != 0).length := sorry

/-- At every moment the picture shows the score and the best score, each once, and each straight below its
own label: the score below "SCORE", the best score below "BEST". -/
theorem scores_are_shown (s : State) (t : Nat) :
    textsOf .score (draw s t) = [toString s.score] ∧ textsOf .best (draw s t) = [toString s.best] ∧
    (∃ x, .text .page x 3250 1300 .middle labelColor [(true, "SCORE")] ∈ draw s t ∧
      .text .score x 5450 2500 .middle white [(true, toString s.score)] ∈ draw s t) ∧
    (∃ x, .text .page x 3250 1300 .middle labelColor [(true, "BEST")] ∈ draw s t ∧
      .text .best x 5450 2500 .middle white [(true, toString s.best)] ∈ draw s t) := sorry

/-- For 0.6 seconds after a move that merged tiles, and no longer, the picture has a plus sign and the
points of this move: the sum of the tiles it made by merging. After a move without merging it has no such
number. -/
theorem points_float_up {s : State} (h : Reachable s) (d : Dir) (r : Rolls) (hp : Playing s)
    (hm : CanMove s.board d) (t : Nat) :
    textsOf .gain (draw (step s (.move d) r) t) =
      if (mergedOnBoard d s.board).sum = 0 ∨ 600 ≤ t then []
      else ["+" ++ toString (mergedOnBoard d s.board).sum] := sorry

/-- No points float up when a new game begins or when the app is opened. -/
theorem no_points_without_a_move (s : State) (saved : String) (r : Rolls) (t : Nat) :
    textsOf .gain (draw (step s .newGame r) t) = [] ∧ textsOf .gain (draw (start saved r) t) = [] := sorry

end Lean2048
