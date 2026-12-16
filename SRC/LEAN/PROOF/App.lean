/- The claims about the running app: keys, buttons, saving and opening. -/
import PROOF.Screen

namespace Lean2048

/-! ### The running app plays the game -/

theorem handle_game (a : App) (i : Input) (now : Nat) (r : Rolls) :
    (a.handle i now r).game = a.game ∨ ∃ action, (a.handle i now r).game = step a.game action r := by
  unfold App.handle
  split
  · left; rfl
  · rename_i action _; right; exact ⟨action, rfl⟩

/-- Whatever the saved file contains, and whatever keys, clicks, times and random numbers follow,
the game in the app is always one that comes from opening that file or beginning a new game and then
making allowed steps. -/
theorem app_always_plays_by_the_rules (saved : String) (r : Rolls) (now : Nat)
    (reports : List (Input × Nat × Rolls)) :
    Reachable (App.run { game := start saved r, since := now } reports).game := by
  have run : ∀ (reports : List (Input × Nat × Rolls)) (a : App), Reachable a.game →
      Reachable (App.run a reports).game := by
    intro reports
    induction reports with
    | nil => intro a h; exact h
    | cons m ms ih =>
      intro a h
      apply ih
      rcases handle_game a m.1 m.2.1 m.2.2 with e | ⟨action, e⟩ <;> rw [e]
      · exact h
      · exact .step _ _ _ h
  exact run reports _ (.start saved r)

/-! ### Keys and buttons -/

/-- The arrow keys and the keys W, A, S and D make the move in their direction, as long as Shift,
Control, Command or Alt is not held down. -/
theorem arrow_keys_and_wasd_move (a : App) (now : Nat) (r : Rolls) {m : Nat} (hm : held m = false) :
    (∀ key ∈ ["Up", "w"], (a.handle (.key key m) now r).game = step a.game (.move .up) r) ∧
    (∀ key ∈ ["Left", "a"], (a.handle (.key key m) now r).game = step a.game (.move .left) r) ∧
    (∀ key ∈ ["Down", "s"], (a.handle (.key key m) now r).game = step a.game (.move .down) r) ∧
    (∀ key ∈ ["Right", "d"], (a.handle (.key key m) now r).game = step a.game (.move .right) r) := by
  have k : ∀ key action, keyAction key = some action →
      (a.handle (.key key m) now r).game = step a.game action r := by
    intro key action e
    simp [App.handle, App.actionOf, hm, e]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨k _ _ (by decide), k _ _ (by decide)⟩, ⟨k _ _ (by decide), k _ _ (by decide)⟩,
    ⟨k _ _ (by decide), k _ _ (by decide)⟩, ⟨k _ _ (by decide), k _ _ (by decide)⟩⟩

theorem buttons_cases (s : State) (t : Nat) : buttons s t = [newGameButton] ∨
    buttons s t = [newGameButton, tryAgainAlone] ∨
    buttons s t = [newGameButton, keepGoingButton, tryAgainButton] := by
  unfold buttons
  split
  · left; rfl
  · split
    · right; left; rfl
    · split
      · right; right; rfl
      · left; rfl

/-- Two buttons beside or above each other have no point in common. -/
theorem not_both {b b' : Button} {x y : Int} (h : b.y + b.h ≤ b'.y ∨ b.x + b.w ≤ b'.x)
    (hc : b'.covers x y = true) : b.covers x y = false := by
  cases e : b.covers x y
  · rfl
  · have h1 := of_decide_eq_true hc
    have h2 := of_decide_eq_true e
    omega

/-- A click on "New Game" or "Try again" begins a new game, and a click on "Keep going" goes on with
this one. -/
theorem buttons_do_what_they_say (a : App) (now : Nat) (r : Rolls) {b : Button}
    (hb : b ∈ buttons a.game (now - a.since)) {x y : Int} (hc : b.covers x y = true) :
    (b.label = "Keep going" ∧ (a.handle (.click x y) now r).game = step a.game .keepGoing r) ∨
    ((b.label = "New Game" ∨ b.label = "Try again") ∧
      (a.handle (.click x y) now r).game = step a.game .newGame r) := by
  have find : (buttons a.game (now - a.since)).find? (·.covers x y) = some b := by
    rcases buttons_cases a.game (now - a.since) with e | e | e <;> rw [e] at hb ⊢ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      simp only [List.find?_cons, List.find?_nil]
    · subst hb; simp [hc]
    · rcases hb with rfl | rfl
      · simp [hc]
      · have h1 : newGameButton.covers x y = false := not_both (by decide) hc
        simp [h1, hc]
    · rcases hb with rfl | rfl | rfl
      · simp [hc]
      · have h1 : newGameButton.covers x y = false := not_both (by decide) hc
        simp [h1, hc]
      · have h1 : newGameButton.covers x y = false := not_both (by decide) hc
        have h2 : keepGoingButton.covers x y = false := not_both (by decide) hc
        simp [h1, h2, hc]
  have game : (a.handle (.click x y) now r).game = step a.game b.action r := by
    simp [App.handle, App.actionOf, find]
  rw [game]
  rcases buttons_cases a.game (now - a.since) with e | e | e <;> rw [e] at hb <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  · subst hb; right; exact ⟨.inl rfl, rfl⟩
  · rcases hb with rfl | rfl <;> right
    · exact ⟨.inl rfl, rfl⟩
    · exact ⟨.inr rfl, rfl⟩
  · rcases hb with rfl | rfl | rfl
    · right; exact ⟨.inl rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨.inr rfl, rfl⟩

/-- A click that hits no button changes nothing. -/
theorem clicks_beside_the_buttons_do_nothing (a : App) (now : Nat) (r : Rolls) {x y : Int}
    (hc : ∀ b ∈ buttons a.game (now - a.since), b.covers x y = false) :
    a.handle (.click x y) now r = a := by
  have find : (buttons a.game (now - a.since)).find? (·.covers x y) = none := by
    rw [List.find?_eq_none]; intro b hb; simp [hc b hb]
  simp [App.handle, App.actionOf, find]

/-- Every button that can be clicked is in the picture, with its text in the middle of the area that
reacts to clicks. -/
theorem buttons_are_where_they_are_drawn (s : State) (t : Nat) {b : Button} (hb : b ∈ buttons s t) :
    ∃ y color, b.covers (b.x + b.w / 2) y = true ∧
      .text .button (b.x + b.w / 2) y 1800 .middle color [(true, b.label)] ∈ draw s t := by
  have first : ∃ y color, newGameButton.covers (newGameButton.x + newGameButton.w / 2) y = true ∧
      .text .button (newGameButton.x + newGameButton.w / 2) y 1800 .middle color
        [(true, newGameButton.label)] ∈ draw s t := by
    refine ⟨newGameButton.y + 2075, light, by decide, ?_⟩
    simp only [draw, List.mem_append]
    left; left; left; left; left
    decide
  unfold buttons at hb
  rw [List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact first
  · by_cases ht : t ≤ messageStart
    · simp [ht] at hb
    · have up : ∀ q, q ∈ messageShapes s t → q ∈ draw s t := by
        intro q hq; simp only [draw, List.mem_append]; left; right; exact hq
      simp only [ht, ite_false] at hb
      by_cases h1 : s.over = true
      · simp only [h1, ite_true, List.mem_singleton] at hb
        subst hb
        refine ⟨tryAgainAlone.y + 2075, blend light
          (blend overColor cellColor (ease (progress t messageStart 800) / 2))
          (ease (progress t messageStart 800)), by decide, up _ ?_⟩
        simp [messageShapes, ht, h1, Button.shapes]
      · by_cases h2 : s.won = true
        · simp only [h1, h2, ite_true] at hb
          simp at hb
          rcases hb with rfl | rfl
          · refine ⟨keepGoingButton.y + 2075, blend light
              (blend wonColor cellColor (ease (progress t messageStart 800) / 2))
              (ease (progress t messageStart 800)), by decide, up _ ?_⟩
            simp [messageShapes, ht, h1, h2, Button.shapes]
          · refine ⟨tryAgainButton.y + 2075, blend light
              (blend wonColor cellColor (ease (progress t messageStart 800) / 2))
              (ease (progress t messageStart 800)), by decide, up _ ?_⟩
            simp [messageShapes, ht, h1, h2, Button.shapes]
        · simp [h1, h2] at hb

/-! ### Saving and opening -/

theorem words_append (w : List Char) (hw : ∀ c ∈ w, c ≠ ' ') (rest : List Char) :
    words (w ++ ' ' :: rest) = w :: words rest := by
  induction w with
  | nil => simp [words]
  | cons c w ih =>
    have h1 := hw c (by simp)
    rw [List.cons_append, words, ih fun c hc => hw c (by simp [hc])]
    simp [h1]

theorem words_one (w : List Char) (hw : ∀ c ∈ w, c ≠ ' ') : words w = [w] := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have h1 := hw c (by simp)
    rw [words, ih fun c hc => hw c (by simp [hc])]
    simp [h1]

theorem digits_no_space (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c ≠ ' ' := by
  intro c hc e
  have := Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc
  rw [e] at this; exact absurd this (by decide)

theorem readNumber_digits (n : Nat) : readNumber (Nat.toDigits 10 n) = some n := by
  have h : Nat.toDigits 10 n ≠ [] ∧ (Nat.toDigits 10 n).all Char.isDigit = true :=
    ⟨Nat.toDigits_ne_nil, List.all_eq_true.mpr fun c hc =>
      Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc⟩
  rw [readNumber, ite_eq_left h, Nat.ofDigitChars_ten_toDigits]

theorem readNumbers_write (ns : List Nat) (h : ns ≠ []) : readNumbers (writeNumbers ns) = some ns := by
  induction ns with
  | nil => exact absurd rfl h
  | cons n rest ih =>
    cases rest with
    | nil =>
      rw [writeNumbers, readNumbers, words_one _ (digits_no_space n)]
      simp [readNumber_digits]
    | cons m rest =>
      rw [writeNumbers, readNumbers, words_append _ (digits_no_space n)]
      · have := ih (by simp)
        rw [readNumbers] at this
        rw [List.mapM_cons, readNumber_digits, this]; rfl
      · simp

/-- The text that the app saves holds the whole game: opening it gives back the same tiles, the same
score, the same best score, and whether "Keep going" was pressed. -/
theorem saved_game_comes_back {s : State} (h : Reachable s) (r : Rolls) :
    (start (save s) r).board = s.board ∧ (start (save s) r).score = s.score ∧
    (start (save s) r).best = s.best ∧ (start (save s) r).keep = s.keep := by
  have g := h.good
  have read : readNumbers (save s).toList = some (saveNumbers s) := by
    rw [save, String.toList_ofList]; exact readNumbers_write _ (by simp [saveNumbers])
  have hopen : ∃ e, openNumbers (saveNumbers s) =
      some { board := s.board, score := s.score, best := s.best, keep := s.keep, effects := e } := by
    obtain ⟨board, score, best, keep, effects⟩ := s
    obtain ⟨hf, hcells, hsome, hbest, hkeep⟩ := g
    simp only at hf hcells hsome hbest hkeep
    have hall := (mem_row_iff hf fun v => v = 0 ∨ IsPowerOfTwo v).mpr hcells
    have hne : ∃ v ∈ board.flatten, IsPowerOfTwo v := by
      apply Classical.byContradiction
      intro hno
      obtain ⟨cell, hc, hv⟩ := hsome
      refine hv ((mem_row_iff hf fun v => v = 0).mp (fun row hr v hv => ?_) cell hc)
      exact (hall row hr v hv).resolve_right fun hp =>
        hno ⟨v, List.mem_flatten_of_mem hr hv, hp⟩
    have hall' : ∀ v ∈ board.flatten, v = 0 ∨ IsPowerOfTwo v := by
      intro v hv
      obtain ⟨row, hr, hv⟩ := List.mem_flatten.mp hv
      exact hall row hr v hv
    obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := hf.cells
    refine ⟨⟨[], allCells.filter fun cell =>
      cellAt [[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]] cell != 0, 0⟩, ?_⟩
    have cond : ([[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]] : Board).flatten.length = 16 ∧
        (([[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]] : Board).flatten.all
          fun v => v == 0 || isTile v) ∧
        ([[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]] : Board).flatten.any isTile ∧
        score ≤ best ∧ (if keep then 1 else 0) ≤ 1 ∧ ((if keep then 1 else 0) = 1 →
          has2048 [[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]]) := by
      refine ⟨rfl, ?_, ?_, hbest, by split <;> omega, ?_⟩
      · rw [List.all_eq_true]; intro v hv
        simpa [isTile_iff] using hall' v hv
      · rw [List.any_eq_true]
        obtain ⟨v, hv, hp⟩ := hne
        exact ⟨v, hv, (isTile_iff v).mpr hp⟩
      · intro hk; apply hkeep; cases keep <;> simp_all
    have kb : ((if keep = true then 1 else 0) == 1) = keep := by cases keep <;> rfl
    exact (ite_eq_left cond).trans (by rw [kb]; rfl)
  obtain ⟨e, he⟩ := hopen
  have : start (save s) r = { board := s.board, score := s.score, best := s.best, keep := s.keep, effects := e } := by
    unfold start
    simp only [read, Option.bind_some, he]
  rw [this]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Lean2048
