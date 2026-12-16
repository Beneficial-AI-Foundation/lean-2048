import Challenge.Definitions.Rules

namespace Lean2048

/-- The app saves the whole game: the next time it is opened, the tiles and the score are the same, and
so is whether "Keep going" was pressed. Spaces or empty lines behind the saved text do no harm. (For the
best score, see the next claim; a lost game is not opened again.) -/
theorem saved_game_comes_back {s : State} (h : Reachable s) (hover : s.over = false) (old : String)
    {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).board = s.board ∧
    (start (saveOver old s ++ spaces) r).score = s.score ∧
    (start (saveOver old s ++ spaces) r).keep = s.keep := sorry

/-- Saving never lowers the best score in the file: it becomes the larger one of the best score in the
app and the best score that was in the file before, for example from a second window of the app. -/
theorem saving_keeps_the_higher_best_score {s : State} (h : Reachable s) (old : String)
    {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).best = max s.best (start old r).best := sorry

/-- A game that was lost is not opened again: the app begins a new one, as the original does. -/
theorem lost_game_is_not_opened_again {s : State} (h : Reachable s) (hover : s.over = true)
    (old : String) {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).board = (step s .newGame r).board ∧
    (start (saveOver old s ++ spaces) r).score = 0 ∧
    (start (saveOver old s ++ spaces) r).keep = false := sorry

/-- A damaged file does not cost the best score: if the saved text cannot be opened as a game, but
begins with 2048, a format number and a best score, the new game starts with this best score. -/
theorem best_score_survives_a_damaged_file (format rest : List Char) (best : Nat) (r : Rolls)
    (hf : ∀ c ∈ format, c ≠ ' ') {saved : String}
    (e : saved = String.ofList ("2048 ".toList ++ format ++ ' ' :: (Nat.toDigits 10 best ++ ' ' :: rest)))
    (hn : savedGame saved = none) : (start saved r).best = best := sorry

end Lean2048
