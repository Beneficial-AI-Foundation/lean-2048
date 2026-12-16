import Challenge.Definitions.Rules

namespace Lean2048

/-- Whatever the saved file contains, and whatever keys, clicks, times and random numbers follow,
the game in the app is always one that comes from opening that file or beginning a new game and then
making allowed steps. -/
theorem app_always_plays_by_the_rules (saved : String) (r : Rolls) (now : Nat)
    (reports : List (Input × Nat × Rolls)) :
    Reachable (App.run { game := start saved r, since := now } reports).game := sorry

end Lean2048
