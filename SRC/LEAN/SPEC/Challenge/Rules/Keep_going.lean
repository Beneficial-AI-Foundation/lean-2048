import Challenge.Definitions.Rules

namespace Lean2048

/-- After "Keep going" the game goes on with the same tiles, score and best score, and moves count
again. "You win!" does not come back in this game, whatever moves follow. -/
theorem keep_going_continues {s : State} (hw : s.won = true) (r : Rolls) :
    (step s .keepGoing r).board = s.board ∧ (step s .keepGoing r).score = s.score ∧
    (step s .keepGoing r).best = s.best ∧ Playing (step s .keepGoing r) ∧
    ∀ ms : List (Dir × Rolls), (moves (step s .keepGoing r) ms).won = false := sorry

end Lean2048
