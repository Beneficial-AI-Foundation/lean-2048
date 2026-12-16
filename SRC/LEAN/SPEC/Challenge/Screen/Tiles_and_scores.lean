import Challenge.Definitions.Rules

namespace Lean2048

/-- From 0.3 seconds after the last action on, the picture shows exactly the board: a cell with a
tile shows its number once, an empty cell shows no number, and there is no tile anywhere else. -/
theorem picture_shows_the_board (s : State) {t : Nat} (ht : settled ≤ t) :
    (∀ cell, OnBoard cell → numbersIn cell (draw s t) =
      if cellAt s.board cell = 0 then [] else [toString (cellAt s.board cell)]) ∧
    (textsOf .tile (draw s t)).length =
      (allCells.filter fun cell => cellAt s.board cell != 0).length := sorry

/-- At every moment the picture shows the current score as the score and the current best score as
the best score. -/
theorem scores_are_shown (s : State) (t : Nat) :
    textsOf .score (draw s t) = [toString s.score] ∧ textsOf .best (draw s t) = [toString s.best] := sorry

/-- For 0.6 seconds after a move that merged tiles, the picture has a plus sign and the points of
this move: the sum of the tiles it made by merging. After a move without merging it has no such
number. -/
theorem points_float_up {s : State} (h : Reachable s) (d : Dir) (r : Rolls) (hp : Playing s)
    (hm : CanMove s.board d) {t : Nat} (ht : t < 600) :
    textsOf .gain (draw (step s (.move d) r) t) =
      if (mergedOnBoard d s.board).sum = 0 then []
      else ["+" ++ toString (mergedOnBoard d s.board).sum] := sorry

end Lean2048
