import Challenge.Definitions.Rules

namespace Lean2048

/-- When a move changes the board, the score grows by exactly the sum of the tiles that this move
made by merging. -/
theorem score_grows_by_the_merged_tiles {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    (step s (.move d) r).score = s.score + (mergedOnBoard d s.board).sum := sorry

/-- The best score is never below the score. -/
theorem best_is_never_below_the_score {s : State} (h : Reachable s) : s.score ≤ s.best := sorry

/-- The best score never falls, whatever the player does, also when a new game begins. -/
theorem best_never_falls (s : State) (a : Action) (r : Rolls) : s.best ≤ (step s a r).best := sorry

end Lean2048
