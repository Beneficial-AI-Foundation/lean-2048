/- The claims about the picture: what `draw` shows is what the state says. -/
import PROOF.Rules

namespace Lean2048

/-! ### Reading a list of shapes -/

/-- The layer of a shape. -/
def Shape.layer : Shape → Layer
  | .box l .. => l
  | .text l .. => l
  | .glow l .. => l
  | .veil l .. => l

theorem textsOf_append (L : Layer) (a b : List Shape) :
    textsOf L (a ++ b) = textsOf L a ++ textsOf L b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [textsOf, ih] <;> split <;> simp

theorem textsOf_none {L : Layer} {l : List Shape} (h : ∀ x ∈ l, x.layer ≠ L) : textsOf L l = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    cases x <;> simp_all [textsOf, Shape.layer]

theorem numbersIn_append (c : Nat × Nat) (a b : List Shape) :
    numbersIn c (a ++ b) = numbersIn c a ++ numbersIn c b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x with
    | text l x y size align color pieces =>
      cases l <;> cases align <;> simp [numbersIn, ih] <;> split <;> simp
    | _ => simp [numbersIn, ih]

theorem numbersIn_none {c : Nat × Nat} {l : List Shape} (h : ∀ x ∈ l, x.layer ≠ .tile) :
    numbersIn c l = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    cases x with
    | text L x y size align color pieces =>
      cases L <;> cases align <;> simp_all [numbersIn, Shape.layer]
    | _ => simp_all [numbersIn]

theorem numbersIn_flatMap {α} (c : Nat × Nat) (l : List α) (f : α → List Shape) :
    numbersIn c (l.flatMap f) = l.flatMap fun a => numbersIn c (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, numbersIn_append, ih]

theorem textsOf_flatMap {α} (L : Layer) (l : List α) (f : α → List Shape) :
    textsOf L (l.flatMap f) = l.flatMap fun a => textsOf L (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, textsOf_append, ih]

/-- If only one element of a list without repetitions gives anything, the result is what it gives. -/
theorem flatMap_single {α β} {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l) (f : α → List β)
    (h : ∀ b ∈ l, b ≠ a → f b = []) : l.flatMap f = f a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons]
    by_cases hx : x = a
    · subst hx
      have : l.flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro b hb
        exact h b (by simp [hb]) fun e => hn.1 (e ▸ hb)
      simp [this]
    · have ha' : a ∈ l := by simpa [Ne.symm hx] using ha
      rw [h x (by simp) hx, ih hn.2 ha' fun b hb => h b (by simp [hb])]
      rfl

theorem flatMap_nothing {α β} {l : List α} (f : α → List β) (h : ∀ b ∈ l, f b = []) :
    l.flatMap f = [] := List.flatMap_eq_nil_iff.mpr h

/-! ### The layers of the parts -/

theorem tileShapes_layer (x y : Int) (scale solid v : Nat) :
    ∀ q ∈ tileShapes x y scale solid v, q.layer = .tile := by
  intro q hq
  unfold tileShapes at hq
  split at hq
  · simp at hq
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (hq | hq) | rfl | rfl
    · split at hq
      · simp at hq
      · simp at hq; subst hq; rfl
    · split at hq
      · simp at hq
      · simp at hq; subst hq; rfl
    · rfl
    · rfl

theorem movingTile_layer (e : Effects) (cell : Nat × Nat) (v t : Nat) :
    ∀ q ∈ movingTile e cell v t, q.layer = .tile := by
  intro q hq
  unfold movingTile at hq
  simp only at hq
  split at hq
  · exact tileShapes_layer _ _ _ _ _ q hq
  · split at hq
    · exact tileShapes_layer _ _ _ _ _ q hq
    · exact tileShapes_layer _ _ _ _ _ q hq
    · simp only [List.mem_append, List.mem_flatMap] at hq
      rcases hq with ⟨g, _, hq⟩ | hq
      · exact tileShapes_layer _ _ _ _ _ q hq
      · exact tileShapes_layer _ _ _ _ _ q hq

theorem tiles_layer (s : State) (t : Nat) : ∀ q ∈ tiles s t, q.layer = .tile := by
  intro q hq
  simp only [tiles, List.mem_flatMap] at hq
  obtain ⟨cell, _, hq⟩ := hq
  split at hq
  · simp at hq
  · split at hq
    · exact tileShapes_layer _ _ _ _ _ q hq
    · exact movingTile_layer _ _ _ _ q hq

theorem pageShapes_layer : ∀ q ∈ pageShapes, q.layer = .page ∨ q.layer = .button ∨ q.layer = .grid := by
  decide

theorem messageShapes_layer (s : State) (t : Nat) :
    ∀ q ∈ messageShapes s t, q.layer = .message ∨ q.layer = .button := by
  intro q hq
  unfold messageShapes at hq
  split at hq
  · simp at hq
  · simp only [Button.shapes] at hq
    split at hq
    · simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> simp [Shape.layer]
    · split at hq
      · simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Shape.layer]
      · simp at hq

theorem gainShapes_layer (s : State) (t : Nat) : ∀ q ∈ gainShapes s t, q.layer = .gain := by
  intro q hq
  unfold gainShapes at hq
  split at hq
  · simp at hq
  · simp at hq; subst hq; rfl

/-- What a layer shows, part by part. -/
theorem textsOf_draw (L : Layer) (s : State) (t : Nat) : textsOf L (draw s t) =
    textsOf L pageShapes ++ textsOf L (scoreBox .score (scoreRight s) "SCORE" s.score) ++
    textsOf L (scoreBox .best (left + 50000) "BEST" s.best) ++ textsOf L (tiles s t) ++
    textsOf L (messageShapes s t) ++ textsOf L (gainShapes s t) := by
  simp only [draw, textsOf_append]

theorem numbersIn_draw (c : Nat × Nat) (s : State) (t : Nat) :
    numbersIn c (draw s t) = numbersIn c (tiles s t) := by
  have h1 : numbersIn c pageShapes = [] :=
    numbersIn_none fun q hq => by rcases pageShapes_layer q hq with h | h | h <;> simp [h]
  have h2 : numbersIn c (messageShapes s t) = [] :=
    numbersIn_none fun q hq => by rcases messageShapes_layer s t q hq with h | h <;> simp [h]
  have h3 : numbersIn c (gainShapes s t) = [] :=
    numbersIn_none fun q hq => by simp [gainShapes_layer s t q hq]
  simp only [draw, numbersIn_append, h1, h2, h3]
  simp [scoreBox, numbersIn]

theorem tiles_texts {L : Layer} (h : L ≠ .tile) (s : State) (t : Nat) : textsOf L (tiles s t) = [] :=
  textsOf_none fun q hq => by rw [tiles_layer s t q hq]; exact Ne.symm h

/-! ### Scores and messages -/

theorem scores_shown (s : State) (t : Nat) :
    textsOf .score (draw s t) = [toString s.score] ∧ textsOf .best (draw s t) = [toString s.best] := by
  have m : ∀ L, L ≠ .message → L ≠ .button → textsOf L (messageShapes s t) = [] := fun L h1 h2 =>
    textsOf_none fun q hq => by
      rcases messageShapes_layer s t q hq with h | h <;> rw [h] <;> first | exact Ne.symm h1 | exact Ne.symm h2
  have g : ∀ L, L ≠ .gain → textsOf L (gainShapes s t) = [] := fun L h =>
    textsOf_none fun q hq => by rw [gainShapes_layer s t q hq]; exact Ne.symm h
  have p : ∀ L, L ≠ .page → L ≠ .button → L ≠ .grid → textsOf L pageShapes = [] := fun L h1 h2 h3 =>
    textsOf_none fun q hq => by
      rcases pageShapes_layer q hq with h | h | h <;> rw [h] <;>
        first | exact Ne.symm h1 | exact Ne.symm h2 | exact Ne.symm h3
  constructor <;>
    rw [textsOf_draw, m _ (by decide) (by decide), g _ (by decide), p _ (by decide) (by decide) (by decide),
      tiles_texts (by decide)] <;>
    simp [scoreBox, textsOf, wholeText]

/-- At every moment the picture shows the score and the best score, each once, and each straight below its
own label: the score below "SCORE", the best score below "BEST". -/
theorem scores_are_shown (s : State) (t : Nat) :
    textsOf .score (draw s t) = [toString s.score] ∧ textsOf .best (draw s t) = [toString s.best] ∧
    (∃ x, .text .page x 3250 1300 .middle labelColor [(true, "SCORE")] ∈ draw s t ∧
      .text .score x 5450 2500 .middle white [(true, toString s.score)] ∈ draw s t) ∧
    (∃ x, .text .page x 3250 1300 .middle labelColor [(true, "BEST")] ∈ draw s t ∧
      .text .best x 5450 2500 .middle white [(true, toString s.best)] ∈ draw s t) := by
  refine ⟨(scores_shown s t).1, (scores_shown s t).2,
    ⟨scoreRight s - (scoreWidth s.score + 5000) / 2, ?_, ?_⟩,
    ⟨left + 50000 - (scoreWidth s.best + 5000) / 2, ?_, ?_⟩⟩ <;> simp [draw, scoreBox]

theorem messages_shown (s : State) {t : Nat} (ht : messageStart < t) :
    textsOf .message (draw s t) =
      if s.over then ["Game over!"] else if s.won then ["You win!"] else [] := by
  have g : textsOf .message (gainShapes s t) = [] :=
    textsOf_none fun q hq => by rw [gainShapes_layer s t q hq]; decide
  have p : textsOf .message pageShapes = [] :=
    textsOf_none fun q hq => by rcases pageShapes_layer q hq with h | h | h <;> rw [h] <;> decide
  rw [textsOf_draw, g, p, tiles_texts (by decide)]
  have hn : ¬ t ≤ messageStart := by omega
  simp only [messageShapes, hn, ite_false, Button.shapes]
  by_cases h1 : s.over = true
  · simp [h1, scoreBox, textsOf, wholeText]
  · by_cases h2 : s.won = true
    · simp [h1, h2, scoreBox, textsOf, wholeText]
    · simp [h1, h2, scoreBox, textsOf]

/-- The picture has the text "Game over!" exactly when no direction would change the board. The
message fades in, so this is about the picture from two seconds after the last action on. -/
theorem game_over_is_shown_exactly_when_no_move_is_left {s : State} (h : Reachable s) {t : Nat}
    (ht : finished ≤ t) :
    "Game over!" ∈ textsOf .message (draw s t) ↔ ∀ d, ¬ CanMove s.board d := by
  rw [messages_shown s (by unfold finished at ht; unfold messageStart; omega), ← over_iff h.good]
  by_cases h1 : s.over = true
  · simp [h1]
  · by_cases h2 : s.won = true <;> simp [h1, h2]

/-- After a move that changed the board, the picture has the text "You win!" exactly when this move
made a 2048 tile, no tile was 2048 or higher before, and another move is still possible. This is
about the picture from two seconds after the move on. -/
theorem win_is_shown_exactly_when_2048_is_first_made {s : State} (h : Reachable s) (d : Dir)
    (r : Rolls) (hp : Playing s) (hm : CanMove s.board d) {t : Nat} (ht : finished ≤ t) :
    "You win!" ∈ textsOf .message (draw (step s (.move d) r) t) ↔
      (∀ cell, OnBoard cell → cellAt s.board cell < 2048) ∧ 2048 ∈ mergedOnBoard d s.board ∧
      ∃ d', CanMove (step s (.move d) r).board d' := by
  rw [messages_shown _ (by unfold finished at ht; unfold messageStart; omega), ← won_after h.good hp hm r]
  generalize step s (.move d) r = s'
  by_cases h1 : s'.over = true
  · simp [h1, State.won]
  · by_cases h2 : s'.won = true <;> simp [h1, h2]

theorem messages_before (s : State) {t : Nat} (ht : t ≤ messageStart) :
    textsOf .message (draw s t) = [] := by
  have g : textsOf .message (gainShapes s t) = [] :=
    textsOf_none fun q hq => by rw [gainShapes_layer s t q hq]; decide
  have p : textsOf .message pageShapes = [] :=
    textsOf_none fun q hq => by rcases pageShapes_layer q hq with h | h | h <;> rw [h] <;> decide
  rw [textsOf_draw, g, p, tiles_texts (by decide)]
  simp [messageShapes, ht, scoreBox, textsOf]

/-- The messages are true at every moment, also while they fade in: if the picture has the text "Game
over!", no direction would change the board; if it has the text "You win!", there is a tile of 2048 or
more and "Keep going" was not chosen in this game. It never has both. -/
theorem messages_are_always_true {s : State} (h : Reachable s) (t : Nat) :
    ("Game over!" ∈ textsOf .message (draw s t) → ∀ d, ¬ CanMove s.board d) ∧
    ("You win!" ∈ textsOf .message (draw s t) →
      (∃ cell, OnBoard cell ∧ 2048 ≤ cellAt s.board cell) ∧ s.keep = false) ∧
    ¬ ("Game over!" ∈ textsOf .message (draw s t) ∧ "You win!" ∈ textsOf .message (draw s t)) := by
  by_cases ht : t ≤ messageStart
  · rw [messages_before s ht]; simp
  · rw [messages_shown s (by omega)]
    by_cases h1 : s.over = true
    · simp only [h1, ite_true]
      exact ⟨fun _ => (over_iff h.good).mp h1, by simp, by simp⟩
    · by_cases h2 : s.won = true
      · have := (won_iff h.good).mp h2
        simp only [h1, h2, ite_true]
        exact ⟨by simp, fun _ => ⟨this.1, this.2.1⟩, by simp⟩
      · simp [h1, h2]

/-- For every position, also one that was just opened from the disk: from two seconds after the last
action on, the picture has the text "You win!" exactly when there is a tile of 2048 or more, "Keep going"
was not chosen in this game, and a move is still possible. -/
theorem win_is_shown_in_every_position {s : State} (h : Reachable s) {t : Nat} (ht : finished ≤ t) :
    "You win!" ∈ textsOf .message (draw s t) ↔
      (∃ cell, OnBoard cell ∧ 2048 ≤ cellAt s.board cell) ∧ s.keep = false ∧
      ∃ d, CanMove s.board d := by
  rw [messages_shown s (by unfold finished at ht; unfold messageStart; omega), ← won_iff h.good]
  by_cases h1 : s.over = true
  · simp [h1, State.won]
  · by_cases h2 : s.won = true <;> simp [h1, h2]

theorem gain_shown (s : State) (t : Nat) : textsOf .gain (draw s t) =
    if s.effects.points = 0 ∨ 600 ≤ t then [] else ["+" ++ toString s.effects.points] := by
  have m : textsOf .gain (messageShapes s t) = [] := textsOf_none fun q hq => by
      rcases messageShapes_layer s t q hq with h | h <;> rw [h] <;> decide
  have p : textsOf .gain pageShapes = [] :=
    textsOf_none fun q hq => by rcases pageShapes_layer q hq with h | h | h <;> rw [h] <;> decide
  rw [textsOf_draw, m, p, tiles_texts (by decide)]
  simp only [gainShapes]
  split <;> simp [scoreBox, textsOf, wholeText]

/-- For 0.6 seconds after a move that merged tiles, and no longer, the picture has a plus sign and the
points of this move: the sum of the tiles it made by merging. After a move without merging it has no such
number. -/
theorem points_float_up {s : State} (h : Reachable s) (d : Dir) (r : Rolls) (hp : Playing s)
    (hm : CanMove s.board d) (t : Nat) :
    textsOf .gain (draw (step s (.move d) r) t) =
      if (mergedOnBoard d s.board).sum = 0 ∨ 600 ≤ t then []
      else ["+" ++ toString (mergedOnBoard d s.board).sum] := by
  have e : (step s (.move d) r).effects.points = (mergedOnBoard d s.board).sum := by
    simp only [step, move_eq h.good hp hm, gained_eq h.good.four]
  rw [gain_shown, e]

/-- No points float up when a new game begins or when the app is opened. -/
theorem no_points_without_a_move (s : State) (saved : String) (r : Rolls) (t : Nat) :
    textsOf .gain (draw (step s .newGame r) t) = [] ∧ textsOf .gain (draw (start saved r) t) = [] := by
  refine ⟨by rw [gain_shown]; simp [step, newGame], ?_⟩
  have e : (start saved r).effects.points = 0 := by
    unfold start
    split
    · rename_i s' h
      obtain ⟨ns, _, hs⟩ := Option.bind_eq_some_iff.mp h
      split
      · rfl
      · unfold openNumbers at hs
        split at hs
        · simp only at hs
          split at hs
          · rw [← Option.some.inj hs]
          · simp at hs
        · simp at hs
    · rfl
  rw [gain_shown, e]; simp

/-! ### When the picture comes to rest -/

theorem picture_is_final (s : State) {t : Nat} (ht : finished ≤ t) : draw s t = draw s finished := by
  unfold finished at ht
  have p : progress t messageStart 800 = 1000 := by
    unfold progress messageStart
    apply Nat.min_eq_left
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have p' : progress finished messageStart 800 = 1000 := by decide
  have h1 : settled ≤ t := by unfold settled; omega
  have h2 : ¬ t ≤ messageStart := by unfold messageStart; omega
  have h3 : 600 ≤ t := by omega
  have e : messageShapes s t = messageShapes s finished := by
    simp [messageShapes, h2, p, p', show ¬ finished ≤ messageStart from by decide]
  have e2 : tiles s t = tiles s finished := by
    simp [tiles, h1, show settled ≤ finished from by decide]
  have e3 : gainShapes s t = gainShapes s finished := by
    simp [gainShapes, h3, show (600 : Nat) ≤ finished from by decide]
  simp only [draw, e, e2, e3]

/-! ### Tiles at rest -/

theorem numbersIn_tileShapes (c : Nat × Nat) (x y : Int) (scale solid v : Nat) :
    numbersIn c (tileShapes x y scale solid v) =
      if scale = 0 then [] else
      if InCell c (x + tileSide / 2) (y + tileSide / 2) then [toString v] else [] := by
  unfold tileShapes
  by_cases h : scale = 0
  · simp [h, numbersIn]
  · simp only [h, ite_false, numbersIn_append]
    have e1 : ∀ P : Prop, ∀ _ : Decidable P, ∀ a b k, numbersIn c (if P then [] else [Shape.glow .tile a b k]) = [] := by
      intro P _ a b k; split <;> rfl
    have e2 : ∀ P : Prop, ∀ _ : Decidable P, ∀ a b w h' rr f,
        numbersIn c (if P then [] else [Shape.box .tile a b w h' rr f]) = [] := by
      intro P _ a b w h' rr f; split <;> rfl
    rw [e1, e2]
    simp [numbersIn, wholeText]

theorem inCell_self {c c' : Nat × Nat} (h : OnBoard c) (h' : OnBoard c') :
    InCell c (columnLeft c'.2 + tileSide / 2) (rowTop c'.1 + tileSide / 2) = decide (c' = c) := by
  obtain ⟨r, k⟩ := c
  obtain ⟨r', k'⟩ := c'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  simp only at h1 h2 h3 h4
  unfold InCell
  rw [decide_eq_decide]
  simp only [columnLeft, rowTop, tileSide, left, boardTop, Prod.mk.injEq]
  omega

theorem numbersIn_resting {c c' : Nat × Nat} (h : OnBoard c) (h' : OnBoard c') (v : Nat) :
    numbersIn c (restingTile c' v) = if c' = c then [toString v] else [] := by
  rw [restingTile, numbersIn_tileShapes, inCell_self h h']
  simp

theorem allCells_nodup : allCells.Nodup := by decide

/-- From 0.3 seconds after the last action on, the picture shows exactly the board: a cell with a
tile shows its number once, an empty cell shows no number, and there is no tile anywhere else. -/
theorem picture_shows_the_board (s : State) {t : Nat} (ht : settled ≤ t) :
    (∀ cell, OnBoard cell → numbersIn cell (draw s t) =
      if cellAt s.board cell = 0 then [] else [toString (cellAt s.board cell)]) ∧
    (textsOf .tile (draw s t)).length =
      (allCells.filter fun cell => cellAt s.board cell != 0).length := by
  constructor
  · intro cell hc
    rw [numbersIn_draw, tiles, numbersIn_flatMap,
      flatMap_single allCells_nodup (mem_allCells.mpr hc)]
    · simp only [ht, ite_true]
      split
      · rfl
      · rw [numbersIn_resting hc hc]; simp
    · intro b hb hne
      simp only [ht, ite_true]
      split
      · rfl
      · rw [numbersIn_resting hc (mem_allCells.mp hb)]; simp [hne]
  · have g : textsOf .tile (gainShapes s t) = [] :=
      textsOf_none fun q hq => by rw [gainShapes_layer s t q hq]; decide
    have p : textsOf .tile pageShapes = [] :=
      textsOf_none fun q hq => by rcases pageShapes_layer q hq with h | h | h <;> rw [h] <;> decide
    have m : textsOf .tile (messageShapes s t) = [] :=
      textsOf_none fun q hq => by rcases messageShapes_layer s t q hq with h | h <;> rw [h] <;> decide
    rw [textsOf_draw, g, p, m]
    have one : ∀ x y v, (textsOf .tile (tileShapes x y 1000 1000 v)).length = 1 := by
      intro x y v
      unfold tileShapes
      simp only [show ¬ ((1000 : Nat) = 0) by decide, ite_false, textsOf_append]
      split <;> split <;> simp [textsOf]
    have all : ∀ l : List (Nat × Nat), (textsOf .tile (l.flatMap fun cell =>
        if cellAt s.board cell = 0 then [] else restingTile cell (cellAt s.board cell))).length =
        (l.filter fun cell => cellAt s.board cell != 0).length := by
      intro l
      induction l with
      | nil => rfl
      | cons c l ih =>
        rw [List.flatMap_cons, textsOf_append, List.length_append, ih]
        by_cases h0 : cellAt s.board c = 0
        · simp [h0, textsOf]
        · simp [h0, restingTile, one]; omega
    have e : tiles s t = allCells.flatMap fun cell =>
        if cellAt s.board cell = 0 then [] else restingTile cell (cellAt s.board cell) := by
      simp only [tiles, ht, ite_true]
    simp [e, all, scoreBox, textsOf]

end Lean2048
