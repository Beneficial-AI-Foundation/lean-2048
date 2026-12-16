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

/-! ### The screen and the clock -/

/-- The screen always follows the game. When the board changes or a new game begins, the screen is from that
moment on the picture of the new board, with its animation from the beginning. Any other key or click leaves
the animation and the messages running as they were. -/
theorem screen_follows_the_game (a : App) (i : Input) (now later : Nat) (r : Rolls) :
    ((a.handle i now r).game.board ≠ a.game.board ∨ a.actionOf i now = some .newGame →
      (a.handle i now r).screen later = draw (a.handle i now r).game (later - now)) ∧
    ((a.handle i now r).game.board = a.game.board ∧ a.actionOf i now ≠ some .newGame →
      (a.handle i now r).screen later = draw (a.handle i now r).game (later - a.since)) := by
  unfold App.handle App.screen
  cases e : a.actionOf i now with
  | none => exact ⟨fun h => by simp at h, fun _ => rfl⟩
  | some action =>
    simp only [Option.some.injEq]
    exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right (by rintro (q | q); exact q h.1; exact h.2 (by rw [q]))]⟩

/-- The app asks for new pictures until two seconds after the last change, and then rightly stops: as long as
the player does nothing more, the picture stays the same. -/
theorem picture_comes_to_rest (a : App) (now : Nat) :
    (a.moving now = true ↔ now - a.since < 2000) ∧
    (a.moving now = false → ∀ later, now ≤ later → a.screen later = a.screen now) := by
  refine ⟨by unfold App.moving finished; exact decide_eq_true_iff, fun h later hl => ?_⟩
  have h1 : finished ≤ now - a.since := by simpa [App.moving] using h
  have h2 : finished ≤ later - a.since := by omega
  rw [App.screen, App.screen, picture_is_final _ h1, picture_is_final _ h2]

/-! ### Keys and buttons -/

/-- Which keys count as held down, in Tk's numbers. On a Mac: Shift 1, Control 4, Command 8 and Option 16, but
not Caps Lock 2, and not 96, which a Mac adds for every arrow key. On Windows: Shift 1, Control 4 and Alt 131072, but not Caps Lock 2 and Num Lock 8. On Linux:
Shift 1, Control 4, Alt 8 and the Windows key 64, but not Caps Lock 2 and Num Lock 16. -/
theorem held_keys_are_recognised :
    (∀ locks ∈ [0, 2, 96, 2 + 96], held .mac locks = false ∧
      ∀ key ∈ [1, 4, 8, 16], held .mac (locks + key) = true) ∧
    (∀ locks ∈ [0, 2, 8, 2 + 8], held .windows locks = false ∧
      ∀ key ∈ [1, 4, 131072], held .windows (locks + key) = true) ∧
    (∀ locks ∈ [0, 2, 16, 2 + 16], held .linux locks = false ∧
      ∀ key ∈ [1, 4, 8, 64], held .linux (locks + key) = true) := by decide

/-- The keys do what they did in the original: the arrow keys, W, A, S, D and H, J, K, L make the move in their
direction, and R begins a new game. Capital letters, as typed with Caps Lock on, do the same. This is for a key
pressed without Shift, Control, Alt or Command. -/
theorem keys_do_what_they_should (a : App) (now : Nat) (r : Rolls) {system : Desktop} {state : Nat}
    (h : held system state = false) :
    (∀ key ∈ ["Up", "w", "W", "k", "K"],
      (a.handle (.key key system state) now r).game = step a.game (.move .up) r) ∧
    (∀ key ∈ ["Left", "a", "A", "h", "H"],
      (a.handle (.key key system state) now r).game = step a.game (.move .left) r) ∧
    (∀ key ∈ ["Down", "s", "S", "j", "J"],
      (a.handle (.key key system state) now r).game = step a.game (.move .down) r) ∧
    (∀ key ∈ ["Right", "d", "D", "l", "L"],
      (a.handle (.key key system state) now r).game = step a.game (.move .right) r) ∧
    (∀ key ∈ ["r", "R"], (a.handle (.key key system state) now r).game = step a.game .newGame r) := by
  have k : ∀ (action : Action) (keys : List String), (∀ key ∈ keys, keyAction key = some action) →
      ∀ key ∈ keys, (a.handle (.key key system state) now r).game = step a.game action r := by
    intro action keys e key hk
    simp [App.handle, App.actionOf, h, e key hk]
  exact ⟨k _ _ (by decide), k _ _ (by decide), k _ _ (by decide), k _ _ (by decide), k _ _ (by decide)⟩

/-- Nothing else changes anything: not time passing, not a key pressed together with Shift, Control, Alt or
Command, not any other key, and not a click beside the buttons. -/
theorem everything_else_does_nothing (a : App) (now : Nat) (r : Rolls) :
    a.handle .tick now r = a ∧
    (∀ key system state, (held system state = true ∨ key ∉ ["Up", "Down", "Left", "Right",
        "w", "a", "s", "d", "h", "j", "k", "l", "r", "W", "A", "S", "D", "H", "J", "K", "L", "R"]) →
      a.handle (.key key system state) now r = a) ∧
    (∀ x y, (∀ b ∈ buttons a.game (now - a.since), b.covers x y = false) →
      a.handle (.click x y) now r = a) := by
  refine ⟨rfl, fun key system state h => ?_, fun x y hc => ?_⟩
  · rcases h with h | h
    · simp [App.handle, App.actionOf, h]
    · have e : keyAction key = none := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        simp [keyAction, h]
      cases q : held system state <;> simp [App.handle, App.actionOf, e, q]
  · have find : (buttons a.game (now - a.since)).find? (·.covers x y) = none := by
      rw [List.find?_eq_none]; intro b hb; simp [hc b hb]
    simp [App.handle, App.actionOf, find]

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

/-- The player is never left without a button. At every moment "New Game" can be clicked, "Keep going" can be
clicked exactly while the text "You win!" is in the picture, and "Try again" exactly while "You win!" or "Game
over!" is in the picture. -/
theorem buttons_are_there_when_needed (s : State) (t : Nat) :
    (∃ b ∈ buttons s t, b.label = "New Game") ∧
    ((∃ b ∈ buttons s t, b.label = "Keep going") ↔ "You win!" ∈ textsOf .message (draw s t)) ∧
    ((∃ b ∈ buttons s t, b.label = "Try again") ↔
      "You win!" ∈ textsOf .message (draw s t) ∨ "Game over!" ∈ textsOf .message (draw s t)) := by
  refine ⟨⟨newGameButton, by simp [buttons], rfl⟩, ?_⟩
  unfold buttons
  by_cases ht : t ≤ messageStart
  · rw [messages_before s ht]; simp [ht, newGameButton]
  · rw [messages_shown s (by omega)]
    cases ho : s.over <;> cases hw : s.won <;>
      simp [ht, newGameButton, keepGoingButton, tryAgainButton, tryAgainAlone]

theorem button_texts (s : State) (t : Nat) :
    textsOf .button (draw s t) = (buttons s t).map (·.label) := by
  rw [textsOf_draw]
  have a : textsOf .button pageShapes = ["New Game"] := by decide
  have b1 : textsOf .button (scoreBox .score (scoreRight s) "SCORE" s.score) = [] := by
    simp [scoreBox, textsOf]
  have b2 : textsOf .button (scoreBox .best (left + 50000) "BEST" s.best) = [] := by
    simp [scoreBox, textsOf]
  have c : textsOf .button (tiles s t) = [] := tiles_texts (by decide) s t
  have d : textsOf .button (gainShapes s t) = [] :=
    textsOf_none fun q hq => by rw [gainShapes_layer s t q hq]; decide
  rw [a, b1, b2, c, d]
  by_cases h0 : t ≤ messageStart
  · simp [messageShapes, buttons, h0, textsOf, newGameButton]
  · by_cases h1 : s.over = true
    · simp [messageShapes, buttons, h0, h1, textsOf, Button.shapes, wholeText, newGameButton]
    · by_cases h2 : s.won = true
      · simp [messageShapes, buttons, h0, h1, h2, textsOf, Button.shapes, wholeText, newGameButton]
      · simp [messageShapes, buttons, h0, h1, h2, textsOf, newGameButton]

theorem button_drawn (s : State) (t : Nat) {b : Button} (hb : b ∈ buttons s t) :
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

/-- The buttons in the picture are exactly the ones that can be clicked, and each has its text in the middle of
the area that reacts to clicks. -/
theorem buttons_are_where_they_are_drawn (s : State) (t : Nat) :
    textsOf .button (draw s t) = (buttons s t).map (·.label) ∧
    ∀ b ∈ buttons s t, ∃ y color, b.covers (b.x + b.w / 2) y = true ∧
      .text .button (b.x + b.w / 2) y 1800 .middle color [(true, b.label)] ∈ draw s t :=
  ⟨button_texts s t, fun _ hb => button_drawn s t hb⟩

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

/-- The saved numbers of a good state describe it. -/
theorem openNumbers_save {s : State} (g : Good s) : ∃ e, openNumbers (saveNumbers s) =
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

end Lean2048
