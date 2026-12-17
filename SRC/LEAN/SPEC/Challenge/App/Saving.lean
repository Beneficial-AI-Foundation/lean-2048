import Challenge.Definitions.Rules

namespace Lean2048

/-- The text that the app saves holds the game: when the app starts from this text, the tiles and the score are
the same, and so is whether "Keep going" was pressed. Spaces or empty lines behind the text do no harm. (For the
best score, see the next claim; a lost game is not opened again. This is about the text: when the app saves, and
writing and reading the file, are not part of the proof.) -/
theorem saved_game_comes_back {s : State} (h : Reachable s) (hover : s.over = false) (old : String)
    {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).board = s.board ∧
    (start (saveOver old s ++ spaces) r).score = s.score ∧
    (start (saveOver old s ++ spaces) r).keep = s.keep := sorry

/-- The text that the app saves never has a lower best score than the text it was made to replace: its best score is
the larger one of the best score in the app and the best score that the app finds in the old text, for example from
a second window of the app. (This is about the two texts: reading the old one from the file and writing the new one,
also when two windows save at the same moment, are not part of the proof.) -/
theorem saving_keeps_the_higher_best_score {s : State} (h : Reachable s) (old : String)
    {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).best = max s.best (start old r).best := sorry

/-- A game that was lost is not opened again: the app begins a new one, as the original does. -/
theorem lost_game_is_not_opened_again {s : State} (h : Reachable s) (hover : s.over = true)
    (old : String) {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).board = (step s .newGame r).board ∧
    (start (saveOver old s ++ spaces) r).score = 0 ∧
    (start (saveOver old s ++ spaces) r).keep = false := sorry

/-- Damage behind the best score does not cost the best score: if the saved text cannot be opened as a game, but
still begins with 2048, a format number (or anything else without a space) and a best score as the app writes it,
each followed by one space, the new game starts with this best score. (With other damage it can be lost. This is
about the text that the app has read from the file; reading it is not part of the proof.) -/
theorem best_score_survives_a_damaged_file (format rest : List Char) (best : Nat) (r : Rolls)
    (hf : ∀ c ∈ format, c ≠ ' ') {saved : String}
    (e : saved = String.ofList ("2048 ".toList ++ format ++ ' ' :: (Nat.toDigits 10 best ++ ' ' :: rest)))
    (hn : savedGame saved = none) : (start saved r).best = best := sorry

end Lean2048
