/- The claims about the saved game. -/
import PROOF.App

namespace Lean2048

theorem trimEnd_append {text spaces : List Char} (hs : ∀ c ∈ spaces, c.isWhitespace = true)
    {front : List Char} {last : Char} (e : text = front ++ [last]) (hl : last.isWhitespace = false) :
    trimEnd (text ++ spaces) = text := by
  subst e
  unfold trimEnd
  rw [List.reverse_append, List.dropWhile_append_of_pos fun c hc => hs c (List.mem_reverse.mp hc)]
  simp [hl]

theorem digit_not_space {c : Char} (h : c.isDigit = true) : c.isWhitespace = false := by
  cases e : c.isWhitespace
  · rfl
  · simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at e
    rcases e with ((e | e) | e) | e <;> subst e <;> exact absurd h (by decide)

theorem digits_end (n : Nat) : ∃ front last, Nat.toDigits 10 n = front ++ [last] ∧
    last.isWhitespace = false := by
  have hne : Nat.toDigits 10 n ≠ [] := Nat.toDigits_ne_nil
  refine ⟨_, _, (List.dropLast_concat_getLast hne).symm, digit_not_space ?_⟩
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) (List.getLast_mem hne)

theorem writeNumbers_end (ns : List Nat) (h : ns ≠ []) : ∃ front last,
    writeNumbers ns = front ++ [last] ∧ last.isWhitespace = false := by
  induction ns with
  | nil => exact absurd rfl h
  | cons n rest ih =>
    cases rest with
    | nil => exact digits_end n
    | cons m rest =>
      obtain ⟨front, last, e, hl⟩ := ih (by simp)
      exact ⟨Nat.toDigits 10 n ++ ' ' :: front, last, by rw [writeNumbers, e]; simp; simp, hl⟩

/-- A good state can be opened from its saved text. -/
theorem savedGame_save {s : State} (g : Good s) {spaces : String}
    (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) : ∃ e, savedGame (save s ++ spaces) =
      some { board := s.board, score := s.score, best := s.best, keep := s.keep, effects := e } := by
  obtain ⟨front, last, he, hl⟩ := writeNumbers_end (saveNumbers s) (by simp [saveNumbers])
  have read : readNumbers (trimEnd (save s ++ spaces).toList) = some (saveNumbers s) := by
    rw [String.toList_append, save, String.toList_ofList, trimEnd_append hs he hl]
    exact readNumbers_write _ (by simp [saveNumbers])
  obtain ⟨e, hopen⟩ := openNumbers_save g
  exact ⟨e, by rw [savedGame, read]; exact hopen⟩

theorem start_best (saved : String) (r : Rolls) : (start saved r).best = savedBest saved := by
  unfold start
  split
  · rename_i s h; simp only [savedBest, h]; split <;> rfl
  · rfl

theorem good_best {s : State} (g : Good s) (b : Nat) : Good { s with best := max s.best b } :=
  ⟨g.four, g.cells, g.some, Nat.le_trans g.best (Nat.le_max_left ..), g.keep⟩

/-- The text that the app saves holds the game: when the app starts from this text, the tiles and the score are
the same, and so is whether "Keep going" was pressed. Spaces or empty lines behind the text do no harm. (For the
best score, see the next claim; a lost game is not opened again. This is about the text: when the app saves, and
writing and reading the file, are not part of the proof.) -/
theorem saved_game_comes_back {s : State} (h : Reachable s) (hover : s.over = false) (old : String)
    {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).board = s.board ∧
    (start (saveOver old s ++ spaces) r).score = s.score ∧
    (start (saveOver old s ++ spaces) r).keep = s.keep := by
  obtain ⟨e, he⟩ := savedGame_save (good_best h.good (savedBest old)) hs
  have ho : (State.mk s.board s.score (max s.best (savedBest old)) s.keep e).over = false := hover
  unfold start saveOver
  rw [he]
  simp [ho]

/-- The text that the app saves never has a lower best score than the text it was made to replace: its best score is
the larger one of the best score in the app and the best score that the app finds in the old text, for example from
a second window of the app. (This is about the two texts: reading the old one from the file and writing the new one,
also when two windows save at the same moment, are not part of the proof.) -/
theorem saving_keeps_the_higher_best_score {s : State} (h : Reachable s) (old : String)
    {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).best = max s.best (start old r).best := by
  obtain ⟨e, he⟩ := savedGame_save (good_best h.good (savedBest old)) hs
  rw [start_best, start_best, saveOver, savedBest, he]

/-- A game that was lost is not opened again: the app begins a new one, as the original does. -/
theorem lost_game_is_not_opened_again {s : State} (h : Reachable s) (hover : s.over = true)
    (old : String) {spaces : String} (hs : ∀ c ∈ spaces.toList, c.isWhitespace = true) (r : Rolls) :
    (start (saveOver old s ++ spaces) r).board = (step s .newGame r).board ∧
    (start (saveOver old s ++ spaces) r).score = 0 ∧
    (start (saveOver old s ++ spaces) r).keep = false := by
  obtain ⟨e, he⟩ := savedGame_save (good_best h.good (savedBest old)) hs
  have ho : (State.mk s.board s.score (max s.best (savedBest old)) s.keep e).over = true := hover
  unfold start saveOver
  rw [he]
  simp only [ho, ite_true]
  exact ⟨rfl, rfl, rfl⟩

/-- Damage behind the best score does not cost the best score: if the saved text cannot be opened as a game, but
still begins with 2048, a format number (or anything else without a space) and a best score as the app writes it,
each followed by one space, the new game starts with this best score. (With other damage it can be lost. This is
about the text that the app has read from the file; reading it is not part of the proof.) -/
theorem best_score_survives_a_damaged_file (format rest : List Char) (best : Nat) (r : Rolls)
    (hf : ∀ c ∈ format, c ≠ ' ') {saved : String}
    (e : saved = String.ofList ("2048 ".toList ++ format ++ ' ' :: (Nat.toDigits 10 best ++ ' ' :: rest)))
    (hn : savedGame saved = none) : (start saved r).best = best := by
  obtain ⟨front, last, he, hl⟩ := digits_end best
  have ht : trimEnd (Nat.toDigits 10 best) = Nat.toDigits 10 best := by
    simpa using trimEnd_append (spaces := []) (by simp) he hl
  have hw : words saved.toList =
      ['2', '0', '4', '8'] :: format :: Nat.toDigits 10 best :: words rest := by
    rw [e, String.toList_ofList]
    have : "2048 ".toList ++ format ++ ' ' :: (Nat.toDigits 10 best ++ ' ' :: rest) =
        ['2', '0', '4', '8'] ++ ' ' :: (format ++ ' ' :: (Nat.toDigits 10 best ++ ' ' :: rest)) := by
      simp [show "2048 ".toList = ['2', '0', '4', '8', ' '] from by decide]
    rw [this, words_append _ (by decide), words_append _ hf, words_append _ (digits_no_space best)]
  rw [start_best, savedBest, hn]
  simp only [hw, ht, readNumber_digits, show readNumber ['2', '0', '4', '8'] = some 2048 by decide]
  rfl

end Lean2048
