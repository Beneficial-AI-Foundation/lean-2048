import Challenge.Definitions.Rules

namespace Lean2048

/-- The text that the app saves holds the whole game: opening it gives back the same tiles, the same
score, the same best score, and whether "Keep going" was pressed. -/
theorem saved_game_comes_back {s : State} (h : Reachable s) (r : Rolls) :
    (start (save s) r).board = s.board ∧ (start (save s) r).score = s.score ∧
    (start (save s) r).best = s.best ∧ (start (save s) r).keep = s.keep := sorry

/-- Whatever the saved file contains, and whatever keys, clicks, times and random numbers follow,
the game in the app is always one that comes from opening that file or beginning a new game and then
making allowed steps. -/
theorem app_always_plays_by_the_rules (saved : String) (r : Rolls) (now : Nat)
    (reports : List (Input × Nat × Rolls)) :
    Reachable (App.run { game := start saved r, since := now } reports).game := sorry

end Lean2048
