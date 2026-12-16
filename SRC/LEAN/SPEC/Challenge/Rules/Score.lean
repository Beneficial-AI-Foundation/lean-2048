import Challenge.Definitions.Rules

namespace Lean2048

/-- When a move changes the board, the score grows by exactly the sum of the tiles that this move
made by merging. -/
theorem score_grows_by_the_merged_tiles {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    (step s (.move d) r).score = s.score + (mergedOnBoard d s.board).sum := sorry

/-- The best score is exact: whatever the player does, afterwards it is the larger of the best score before
and the score now. So it is never below the score and never falls, also when a new game begins. -/
theorem best_is_the_highest_score {s : State} (h : Reachable s) (a : Action) (r : Rolls) :
    (step s a r).best = max s.best (step s a r).score := sorry

end Lean2048
