import Challenge.Definitions.Rules

namespace Lean2048

/-- When "You win!" is on the screen and the player chooses "Keep going", the game goes on with the same
tiles, score and best score, and moves count again. "You win!" does not come back in this game, whatever moves follow. -/
theorem keep_going_continues {s : State} (hw : s.won = true) (r : Rolls) :
    (step s .keepGoing r).board = s.board ∧ (step s .keepGoing r).score = s.score ∧
    (step s .keepGoing r).best = s.best ∧ Playing (step s .keepGoing r) ∧
    ∀ ms : List (Dir × Rolls), (moves (step s .keepGoing r) ms).won = false := sorry

/-- The game remembers "Keep going" exactly: a new game begins without it, choosing it while "You win!"
waits sets it, and moves never change it. -/
theorem keep_going_is_remembered (s : State) (d : Dir) (r : Rolls) :
    (step s .newGame r).keep = false ∧ (step s .keepGoing r).keep = (s.keep || s.won) ∧
    (step s (.move d) r).keep = s.keep := sorry

end Lean2048
