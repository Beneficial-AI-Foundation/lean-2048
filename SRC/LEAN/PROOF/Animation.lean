/- The claims about the moving picture: every tile starts where it was and ends where it belongs. -/
import PROOF.Screen

namespace Lean2048

/-- The stops of line `i` as four numbers below 4. -/
theorem glides_line {b : Board} (h : IsFourByFour b) (d : Dir) {i : Nat} (hi : i < 4) :
    (turn d b).getD i [] = lineOf d b i := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    cases d <;> rfl

theorem lineOf_eq_place (d : Dir) (b : Board) (i : Nat) : lineOf d b i =
    [cellAt b (place d i 0), cellAt b (place d i 1), cellAt b (place d i 2), cellAt b (place d i 3)] := by
  cases d <;> rfl

theorem place_onBoard {d : Dir} {i k : Nat} (hi : i < 4) (hk : k < 4) : OnBoard (place d i k) := by
  cases d <;> simp only [place, OnBoard] <;> omega

theorem place_inj {d : Dir} {i k i' k' : Nat} (hk : k < 4) (hk' : k' < 4) :
    place d i k = place d i' k' ↔ i = i' ∧ k = k' := by
  cases d <;> simp only [place, Prod.mk.injEq] <;> omega

theorem place_surj (d : Dir) {cell : Nat × Nat} (h : OnBoard cell) :
    ∃ i k, i < 4 ∧ k < 4 ∧ place d i k = cell := by
  obtain ⟨r, c⟩ := cell
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  cases d
  · exact ⟨c, r, h2, h1, rfl⟩
  · exact ⟨r, 3 - c, h1, by omega, Prod.ext rfl (show 3 - (3 - c) = c by omega)⟩
  · exact ⟨c, 3 - r, h2, by omega, Prod.ext (show 3 - (3 - r) = r by omega) rfl⟩
  · exact ⟨r, c, h1, h2, rfl⟩

/-- The place where the tile in place `k` of line `i` stops. -/
def stopOf (d : Dir) (b : Board) (i k : Nat) : Nat :=
  (slide ((turn d b).getD i [])).stops.reverse.getD k 0

theorem stopOf_lt {b : Board} (h : IsFourByFour b) (d : Dir) {i k : Nat} (hi : i < 4) (hk : k < 4) :
    stopOf d b i k < 4 := by
  unfold stopOf
  rw [glides_line h d hi, lineOf_eq_place]
  obtain ⟨p, q, r, s, e, hp, hq, hr, hs⟩ := stops_form (cellAt b (place d i 0))
    (cellAt b (place d i 1)) (cellAt b (place d i 2)) (cellAt b (place d i 3))
  rw [e]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simpa

theorem four_iff {i : Nat} : i ∈ [0, 1, 2, 3] ↔ i < 4 := by simp; omega

theorem glides_eq (d : Dir) (b : Board) : glides d b = [0, 1, 2, 3].flatMap fun i =>
    [0, 1, 2, 3].filterMap fun k => if cellAt b (place d i k) = 0 then none else
      some ⟨cellAt b (place d i k), place d i k, place d i (stopOf d b i k)⟩ := rfl

theorem mem_glides {d : Dir} {b : Board} {g : Glide} : g ∈ glides d b ↔
    ∃ i k, i < 4 ∧ k < 4 ∧ cellAt b (place d i k) ≠ 0 ∧
      g = ⟨cellAt b (place d i k), place d i k, place d i (stopOf d b i k)⟩ := by
  simp only [glides_eq, List.mem_flatMap, List.mem_filterMap, four_iff]
  constructor
  · rintro ⟨i, hi, k, hk, e⟩
    split at e
    · simp at e
    · rename_i h0; exact ⟨i, k, hi, hk, h0, (Option.some.inj e).symm⟩
  · rintro ⟨i, k, hi, hk, h0, rfl⟩
    exact ⟨i, hi, k, hk, by simp [h0]⟩

/-- The tiles that stop in a cell add up to the number the cell gets. -/
theorem glides_sum {b : Board} (h : IsFourByFour b) (d : Dir) {cell : Nat × Nat} (hc : OnBoard cell) :
    (((glides d b).filter fun g => g.stop == cell).map (·.value)).sum =
      cellAt (slideBoard d b) cell := by
  obtain ⟨i, k, hi, hk, rfl⟩ := place_surj d hc
  -- Only line `i` sends tiles to this cell.
  have line : ∀ j, j < 4 → (([0, 1, 2, 3].filterMap fun m =>
      if cellAt b (place d j m) = 0 then none else
        some (⟨cellAt b (place d j m), place d j m, place d j (stopOf d b j m)⟩ : Glide)).filter
          fun g => g.stop == place d i k).map (·.value) =
      if j = i then [0, 1, 2, 3].filterMap fun m =>
        if cellAt b (place d i m) ≠ 0 ∧ stopOf d b i m = k then some (cellAt b (place d i m)) else none
      else [] := by
    intro j hj
    have s0 := stopOf_lt h d hj (show 0 < 4 by omega)
    have s1 := stopOf_lt h d hj (show 1 < 4 by omega)
    have s2 := stopOf_lt h d hj (show 2 < 4 by omega)
    have s3 := stopOf_lt h d hj (show 3 < 4 by omega)
    by_cases e : j = i
    · subst e
      simp only [ite_true, List.filterMap_cons, List.filterMap_nil]
      by_cases h0 : cellAt b (place d j 0) = 0 <;> by_cases h1 : cellAt b (place d j 1) = 0 <;>
        by_cases h2 : cellAt b (place d j 2) = 0 <;> by_cases h3 : cellAt b (place d j 3) = 0 <;>
        simp only [h0, h1, h2, h3, ite_true, ite_false, List.filter_cons, List.filter_nil, beq_iff_eq,
          place_inj s0 hk, place_inj s1 hk, place_inj s2 hk, place_inj s3 hk, true_and, ne_eq,
          not_true_eq_false, not_false_eq_true, false_and] <;>
        by_cases t0 : stopOf d b j 0 = k <;> by_cases t1 : stopOf d b j 1 = k <;>
        by_cases t2 : stopOf d b j 2 = k <;> by_cases t3 : stopOf d b j 3 = k <;>
        simp [t0, t1, t2, t3]
    · simp only [e, ite_false, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_filterMap, four_iff]
      rintro g ⟨m, hm, hg⟩
      split at hg
      · simp at hg
      · rw [← Option.some.inj hg]
        simp only [beq_iff_eq, place_inj (stopOf_lt h d hj hm) hk]
        exact fun hx => e hx.1
  have all : (((glides d b).filter fun g => g.stop == place d i k).map (·.value)) =
      [0, 1, 2, 3].filterMap fun m =>
        if cellAt b (place d i m) ≠ 0 ∧ stopOf d b i m = k then some (cellAt b (place d i m)) else none := by
    rw [glides_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.filter_append, List.map_append, List.append_nil,
      line 0 (by omega), line 1 (by omega), line 2 (by omega), line 3 (by omega)]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp
  rw [all]
  -- The number in the cell, from the line after the move.
  have hl := (slideBoard_lines h d).2 i hi
  have e1 : cellAt (slideBoard d b) (place d i k) = (lineOf d (slideBoard d b) i).getD k 0 := by
    rw [lineOf_eq_place]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [e1, hl, lineOf_eq_place]
  obtain ⟨p, q, r, s, e, _⟩ := stops_form (cellAt b (place d i 0))
    (cellAt b (place d i 1)) (cellAt b (place d i 2)) (cellAt b (place d i 3))
  rw [stops_sum _ _ _ _ _ _ _ _ e]
  have t : ∀ m, stopOf d b i m = [p, q, r, s].getD m 0 := by
    intro m; unfold stopOf; rw [glides_line h d hi, lineOf_eq_place, e]
  have t0 := t 0; have t1 := t 1; have t2 := t 2; have t3 := t 3
  simp only [List.getD_cons_zero, List.getD_cons_succ] at t0 t1 t2 t3
  have kk : ([0, 1, 2, 3].map fun k => (if p = k then cellAt b (place d i 0) else 0) +
      (if q = k then cellAt b (place d i 1) else 0) + (if r = k then cellAt b (place d i 2) else 0) +
      (if s = k then cellAt b (place d i 3) else 0)).getD k 0 =
      (if p = k then cellAt b (place d i 0) else 0) +
      (if q = k then cellAt b (place d i 1) else 0) + (if r = k then cellAt b (place d i 2) else 0) +
      (if s = k then cellAt b (place d i 3) else 0) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [kk]
  simp only [List.filterMap_cons, List.filterMap_nil, t0, t1, t2, t3]
  generalize cellAt b (place d i 0) = v0
  generalize cellAt b (place d i 1) = v1
  generalize cellAt b (place d i 2) = v2
  generalize cellAt b (place d i 3) = v3
  by_cases h0 : p = k <;> by_cases h1 : q = k <;> by_cases h2 : r = k <;> by_cases h3 : s = k <;>
    by_cases z0 : v0 = 0 <;> by_cases z1 : v1 = 0 <;> by_cases z2 : v2 = 0 <;> by_cases z3 : v3 = 0 <;>
    simp [h0, h1, h2, h3, z0, z1, z2, z3] <;> omega

/-- When a move changes the board, the tiles glide to the right cells: the numbers of the tiles that
glide to a cell add up to the number this cell has after sliding and merging. -/
theorem tiles_glide_to_where_they_belong {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {slid : Board} (hs : Slid d s.board slid)
    {cell : Nat × Nat} (hc : OnBoard cell) :
    (((step s (.move d) r).effects.glides.filter fun g => g.stop == cell).map (·.value)).sum =
      cellAt slid cell := by
  rw [hs.eq h.good.four]
  simp only [step, move_eq h.good hp hm]
  exact glides_sum h.good.four d hc

theorem filter_single {α} {l : List α} (hn : l.Nodup) {p : α → Bool} {x : α} (hx : x ∈ l)
    (hp : p x = true) (only : ∀ y ∈ l, p y = true → y = x) : l.filter p = [x] := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    by_cases e : a = x
    · subst e
      rw [List.filter_cons_of_pos hp]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro y hy hpy
      exact ha (only y (by simp [hy]) hpy ▸ hy)
    · have hpa : ¬ p a = true := fun h => e (only a (by simp) h)
      rw [List.filter_cons_of_neg hpa]
      exact ih hn ((List.mem_cons.mp hx).resolve_left (Ne.symm e)) fun y hy => only y (by simp [hy])

/-! ### The first picture after a move -/

theorem numbersIn_glide_start {c : Nat × Nat} (hc : OnBoard c) {g : Glide} (hg : OnBoard g.start) :
    numbersIn c (glidingTile g 0) = if g.start = c then [toString g.value] else [] := by
  have e : easeInOut (progress 0 0 100) = 0 := by decide
  have b : ∀ x y : Int, between x y 0 = x := by intro x y; simp [between]
  unfold glidingTile
  simp only [e, b]
  exact numbersIn_resting hc hg g.value

/-- What the first picture shows in a cell, tile by tile of the new board. -/
theorem numbersIn_moving_start {c cell : Nat × Nat} (hc : OnBoard c) {e : Effects} (v : Nat)
    (hg : ∀ g ∈ e.glides, OnBoard g.start)
    (hb : e.born.contains cell = false → (e.glides.filter fun g => g.stop == cell) ≠ []) :
    numbersIn c (movingTile e cell v 0) = if e.born.contains cell then [] else
      (e.glides.filter fun g => g.stop == cell).flatMap fun g =>
        if g.start = c then [toString g.value] else [] := by
  have a0 : appearScale 0 = 0 := by decide
  have p0 : popScale 0 = 0 := by decide
  unfold movingTile
  simp only [a0, p0]
  by_cases hq : e.born.contains cell = true
  · simp only [hq, ite_true]; simp [numbersIn_tileShapes]
  · have hb := hb (by simpa using hq)
    simp only [hq]
    have hmem : ∀ g ∈ (e.glides.filter fun g => g.stop == cell), OnBoard g.start :=
      fun g h => hg g (List.mem_filter.mp h).1
    revert hb hmem
    generalize (e.glides.filter fun g => g.stop == cell) = l
    intro hb hmem
    match l with
    | [] => exact absurd rfl hb
    | [g] => simpa using numbersIn_glide_start hc (hmem g (by simp))
    | g :: g' :: l =>
      simp only [Bool.false_eq_true, ite_false, numbersIn_append, numbersIn_flatMap,
        numbersIn_tileShapes, ite_true, List.append_nil]
      have : ∀ l' : List Glide, (∀ g ∈ l', OnBoard g.start) →
          (l'.flatMap fun g => numbersIn c (glidingTile g 0)) =
          l'.flatMap fun g => if g.start = c then [toString g.value] else [] := by
        intro l' hl'
        induction l' with
        | nil => rfl
        | cons x l' ih =>
          rw [List.flatMap_cons, List.flatMap_cons, numbersIn_glide_start hc (hl' x (by simp)),
            ih fun g hg => hl' g (by simp [hg])]
      exact this _ hmem

theorem glides_nodup {b : Board} (d : Dir) : (glides d b).Nodup := by
  rw [glides_eq]
  have inner : ∀ i, ([0, 1, 2, 3].filterMap fun k => if cellAt b (place d i k) = 0 then none else
      some (⟨cellAt b (place d i k), place d i k, place d i (stopOf d b i k)⟩ : Glide)).Nodup := by
    intro i
    have n01 := (place_inj (d := d) (i := i) (i' := i) (show 0 < 4 by omega) (show 1 < 4 by omega))
    have n02 := (place_inj (d := d) (i := i) (i' := i) (show 0 < 4 by omega) (show 2 < 4 by omega))
    have n03 := (place_inj (d := d) (i := i) (i' := i) (show 0 < 4 by omega) (show 3 < 4 by omega))
    have n12 := (place_inj (d := d) (i := i) (i' := i) (show 1 < 4 by omega) (show 2 < 4 by omega))
    have n13 := (place_inj (d := d) (i := i) (i' := i) (show 1 < 4 by omega) (show 3 < 4 by omega))
    have n23 := (place_inj (d := d) (i := i) (i' := i) (show 2 < 4 by omega) (show 3 < 4 by omega))
    simp only [List.filterMap_cons, List.filterMap_nil]
    by_cases h0 : cellAt b (place d i 0) = 0 <;> by_cases h1 : cellAt b (place d i 1) = 0 <;>
      by_cases h2 : cellAt b (place d i 2) = 0 <;> by_cases h3 : cellAt b (place d i 3) = 0 <;>
      simp [h0, h1, h2, h3, n01, n02, n03, n12, n13, n23]
  have apart : ∀ i j, i ≠ j → ∀ g, (g ∈ [0, 1, 2, 3].filterMap fun k =>
      if cellAt b (place d i k) = 0 then none else
        some (⟨cellAt b (place d i k), place d i k, place d i (stopOf d b i k)⟩ : Glide)) →
      ∀ g', (g' ∈ [0, 1, 2, 3].filterMap fun k =>
      if cellAt b (place d j k) = 0 then none else
        some (⟨cellAt b (place d j k), place d j k, place d j (stopOf d b j k)⟩ : Glide)) → g ≠ g' := by
    intro i j hij g hg g' hg' e
    simp only [List.mem_filterMap, four_iff] at hg hg'
    obtain ⟨k, hk, ek⟩ := hg
    obtain ⟨k', hk', ek'⟩ := hg'
    split at ek
    · simp at ek
    · split at ek'
      · simp at ek'
      · have e1 := Option.some.inj ek
        have e2 := Option.some.inj ek'
        rw [← e1, ← e2] at e
        exact hij ((place_inj hk hk').mp (congrArg Glide.start e)).1
  rw [List.flatMap_def]
  refine List.pairwise_flatten.mpr ⟨?_, ?_⟩
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨i, _, rfl⟩ := hl
    exact inner i
  · rw [List.pairwise_map]
    have : [0, 1, 2, 3].Pairwise (fun a b : Nat => a ≠ b) := by decide
    exact this.imp fun {i j} hij => apart i j hij

/-- When a move changes the board, every tile glides exactly once, from its own cell and with its own
number; nothing glides from an empty cell. -/
theorem every_tile_glides_once {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    (∀ cell, OnBoard cell →
      ((step s (.move d) r).effects.glides.filter fun g => g.start == cell).map (·.value) =
        if cellAt s.board cell = 0 then [] else [cellAt s.board cell]) ∧
    ∀ g ∈ (step s (.move d) r).effects.glides, OnBoard g.start ∧ OnBoard g.stop := by
  simp only [step, move_eq h.good hp hm]
  constructor
  · intro cell hc
    obtain ⟨i, k, hi, hk, rfl⟩ := place_surj d hc
    have only : ∀ x ∈ glides d s.board, (x.start == place d i k) = true → cellAt s.board (place d i k) ≠ 0 ∧
        x = ⟨cellAt s.board (place d i k), place d i k, place d i (stopOf d s.board i k)⟩ := by
      intro x hx hs
      obtain ⟨i', k', _, hk', h0, rfl⟩ := mem_glides.mp hx
      obtain ⟨rfl, rfl⟩ := (place_inj hk' hk).mp (beq_iff_eq.mp hs)
      exact ⟨h0, rfl⟩
    by_cases h0 : cellAt s.board (place d i k) = 0
    · rw [List.filter_eq_nil_iff.mpr fun x hx hs => (only x hx hs).1 h0]; simp [h0]
    · rw [filter_single (glides_nodup d) (mem_glides.mpr ⟨i, k, hi, hk, h0, rfl⟩) (by simp)
        fun y hy hs => (only y hy hs).2]
      simp [h0]
  · intro g hg
    obtain ⟨i, k, hi, hk, _, rfl⟩ := mem_glides.mp hg
    exact ⟨place_onBoard hi hk, place_onBoard hi (stopOf_lt h.good.four d hi hk)⟩

theorem le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- A tile stops on the board, where the board after sliding has a tile. -/
theorem glide_stop {b : Board} (h : IsFourByFour b) (d : Dir) {x : Glide} (hx : x ∈ glides d b) :
    OnBoard x.stop ∧ cellAt (slideBoard d b) x.stop ≠ 0 := by
  obtain ⟨i, k, hi, hk, h0, e⟩ := mem_glides.mp hx
  have ho : OnBoard x.stop := by rw [e]; exact place_onBoard hi (stopOf_lt h d hi hk)
  refine ⟨ho, ?_⟩
  rw [← glides_sum h d ho]
  intro hz
  have := le_sum (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, beq_self_eq_true x.stop⟩, rfl⟩ :
    x.value ∈ ((glides d b).filter fun g => g.stop == x.stop).map (·.value))
  rw [hz] at this
  have hv : x.value = cellAt b (place d i k) := by rw [e]
  omega

/-- The first picture after a move shows in every cell the number that was there before the move. -/
theorem first_picture {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {cell : Nat × Nat} (hc : OnBoard cell) :
    numbersIn cell (draw (step s (.move d) r) 0) =
      if cellAt s.board cell = 0 then [] else [toString (cellAt s.board cell)] := by
  have g := h.good
  have hf := (slideBoard_slid g.four d).1
  obtain ⟨new, _, hn, hn0, ea⟩ := addTile_some r.first (empty_after_slide g.four hm)
  have estep : step s (.move d) r = move s d r.first := rfl
  rw [estep, move_eq g hp hm, numbersIn_draw, tiles, numbersIn_flatMap, ea]
  simp only [show ¬ settled ≤ 0 by decide, ite_false]
  have start_on : ∀ x ∈ glides d s.board, OnBoard x.start := by
    intro x hx
    obtain ⟨i, k, hi, hk, _, rfl⟩ := mem_glides.mp hx
    exact place_onBoard hi hk
  have stop_pos := fun x hx => glide_stop g.four d (x := x) hx
  have other : ∀ c, OnBoard c → c ≠ new → cellAt (setCell (slideBoard d s.board) new (newTile r.first.kind)) c =
      cellAt (slideBoard d s.board) c := by
    intro c hc' hne; rw [cellAt_setCell hf _ hn hc']; simp [hne]
  -- What each cell of the new board contributes to the old cell.
  have part : ∀ c ∈ allCells, numbersIn cell
      (if cellAt (setCell (slideBoard d s.board) new (newTile r.first.kind)) c = 0 then [] else
        movingTile { glides := glides d s.board, born := [new], points := gained d s.board } c
          (cellAt (setCell (slideBoard d s.board) new (newTile r.first.kind)) c) 0) =
      ((glides d s.board).filter fun x => x.stop == c).flatMap fun x =>
        if x.start = cell then [toString x.value] else [] := by
    intro c hmem
    have hc' := mem_allCells.mp hmem
    by_cases hcn : c = new
    · have hnone : ((glides d s.board).filter fun x => x.stop == c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hstop
        have := (stop_pos x hx).2
        rw [beq_iff_eq.mp hstop, hcn] at this
        exact this hn0
      rw [hnone]
      split
      · rfl
      · rw [numbersIn_moving_start hc _ start_on (by simp [hcn])]; simp [hcn]
    · rw [other c hc' hcn]
      by_cases hz : cellAt (slideBoard d s.board) c = 0
      · have hnone : ((glides d s.board).filter fun x => x.stop == c) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hstop
          have := (stop_pos x hx).2
          rw [beq_iff_eq.mp hstop] at this
          exact this hz
        simp [hz, hnone, numbersIn]
      · simp only [hz, ite_false]
        rw [numbersIn_moving_start hc _ start_on]
        · simp [hcn]
        · intro _ hnil
          apply hz
          rw [← glides_sum g.four d hc', hnil]; rfl
  have whole : (allCells.flatMap fun c => numbersIn cell
      (if cellAt (setCell (slideBoard d s.board) new (newTile r.first.kind)) c = 0 then [] else
        movingTile { glides := glides d s.board, born := [new], points := gained d s.board } c
          (cellAt (setCell (slideBoard d s.board) new (newTile r.first.kind)) c) 0)) =
      allCells.flatMap fun c => ((glides d s.board).filter fun x => x.stop == c).flatMap fun x =>
        if x.start = cell then [toString x.value] else [] := by
    rw [List.flatMap_def, List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left part)
  rw [whole]
  by_cases h0 : cellAt s.board cell = 0
  · simp only [h0, ite_true]
    apply flatMap_nothing
    intro c _
    apply flatMap_nothing
    intro x hx
    obtain ⟨i, k, _, _, hv, rfl⟩ := mem_glides.mp (List.mem_filter.mp hx).1
    by_cases e : place d i k = cell
    · rw [e] at hv; exact absurd h0 hv
    · simp [e]
  · simp only [h0, ite_false]
    obtain ⟨i, k, hi, hk, rfl⟩ := place_surj d hc
    have hx : (⟨cellAt s.board (place d i k), place d i k, place d i (stopOf d s.board i k)⟩ : Glide) ∈
        glides d s.board := mem_glides.mpr ⟨i, k, hi, hk, h0, rfl⟩
    have only : ∀ x ∈ glides d s.board, x.start = place d i k →
        x = ⟨cellAt s.board (place d i k), place d i k, place d i (stopOf d s.board i k)⟩ := by
      intro x hx hs
      obtain ⟨i', k', _, hk', _, rfl⟩ := mem_glides.mp hx
      obtain ⟨rfl, rfl⟩ := (place_inj hk' hk).mp hs
      rfl
    have hstop := (stop_pos _ hx).1
    rw [flatMap_single allCells_nodup (mem_allCells.mpr hstop)]
    · rw [flatMap_single (List.Pairwise.filter _ (glides_nodup d)) (List.mem_filter.mpr ⟨hx, by simp⟩)]
      · simp
      · intro x hx' hne
        have := only x (List.mem_filter.mp hx').1
        by_cases e : x.start = place d i k
        · exact absurd (this e) hne
        · simp [e]
    · intro c _ hne
      apply flatMap_nothing
      intro x hx'
      obtain ⟨hxm, hxs⟩ := List.mem_filter.mp hx'
      by_cases e : x.start = place d i k
      · rw [only x hxm e] at hxs
        exact absurd (beq_iff_eq.mp hxs).symm hne
      · simp [e]

/-- The first picture after a move that changed the board shows in every cell the number that was there before the
move, and no number in a cell that was empty. So if the tiles had stopped before the move (0.3 seconds after the
action before it), every cell shows the same number just before and just after the move. (If they were still moving,
the picture can jump.) -/
theorem animation_begins_with_the_old_picture {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {cell : Nat × Nat} (hc : OnBoard cell) :
    numbersIn cell (draw (step s (.move d) r) 0) =
      (if cellAt s.board cell = 0 then [] else [toString (cellAt s.board cell)]) ∧
    ∀ t, settled ≤ t → numbersIn cell (draw (step s (.move d) r) 0) = numbersIn cell (draw s t) := by
  have first := first_picture h d r hp hm hc
  exact ⟨first, fun t ht => first.trans ((picture_shows_the_board s ht).1 cell hc).symm⟩

/-! ### The pictures in between -/

theorem curveFind_le (a b x : Nat) : ∀ n low high, low ≤ 1000 → high ≤ 1000 →
    curveFind a b x n low high ≤ 1000 := by
  intro n
  induction n with
  | zero => intro low high hl _; exact hl
  | succ n ih =>
    intro low high hl hh
    simp only [curveFind]
    split
    · exact ih _ _ (by omega) hh
    · exact ih _ _ hl (by omega)

theorem curveAt_le {a b s : Nat} (ha : a ≤ 1000) (hb : b ≤ 1000) (hs : s ≤ 1000) :
    curveAt a b s ≤ 1000 := by
  unfold curveAt
  obtain ⟨u, hu⟩ : ∃ u, u + s = 1000 := ⟨1000 - s, by omega⟩
  have e : 1000 - s = u := by omega
  simp only [e]
  apply Nat.div_le_of_le_mul
  have h1 := Nat.mul_le_mul_left (3 * u * u * s) ha
  have h2 := Nat.mul_le_mul_left (3 * u * s * s) hb
  have h3 : (u + s) * (u + s) * (u + s) = u * u * u + 3 * u * u * s + 3 * u * s * s + s * s * s := by
    grind
  rw [hu] at h3
  omega

theorem easeInOut_le (x : Nat) : easeInOut x ≤ 1000 := by
  unfold easeInOut curve
  split
  · omega
  · split
    · omega
    · exact curveAt_le (by omega) (by omega) (curveFind_le _ _ _ _ _ _ (by omega) (by omega))

theorem between_le {a b : Int} {part : Nat} (h : part ≤ 1000) :
    min a b ≤ between a b part ∧ between a b part ≤ max a b := by
  unfold between
  have hp : (0 : Int) ≤ part := Int.natCast_nonneg _
  have hq : (part : Int) ≤ 1000 := by omega
  rcases Int.le_total a b with hab | hab
  · have h1 := Int.mul_nonneg (show 0 ≤ b - a by omega) hp
    have h2 := Int.mul_le_mul_of_nonneg_left hq (show 0 ≤ b - a by omega)
    omega
  · have h1 := Int.mul_nonneg (show 0 ≤ a - b by omega) hp
    have h2 := Int.mul_le_mul_of_nonneg_left hq (show 0 ≤ a - b by omega)
    have h3 : (b - a) * (part : Int) = -((a - b) * part) := by rw [← Int.neg_mul]; congr 1; omega
    omega

/-- The number on a tile is in the middle of the tile. -/
theorem text_in_tile {x y x' y' : Int} {scale solid v size : Nat} {align : Align} {color : Color}
    {pieces : List (Bool × String)}
    (h : .text .tile x' y' size align color pieces ∈ tileShapes x y scale solid v) :
    x' = x + 5350 ∧ y' = y + 5350 ∧ wholeText pieces = toString v := by
  unfold tileShapes at h
  split at h
  · simp at h
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h | h
    · split at h <;> simp at h
    · split at h <;> simp at h
    · simp at h
    · simp only [Shape.text.injEq, true_and] at h
      obtain ⟨rfl, rfl, _, _, _, rfl⟩ := h
      exact ⟨rfl, rfl, by simp [wholeText]⟩

theorem glide_on_the_way (g : Glide) (t : Nat) :
    OnTheWay g.start g.stop
      (between (columnLeft g.start.2) (columnLeft g.stop.2) (easeInOut (progress t 0 100)) + 5350)
      (between (rowTop g.start.1) (rowTop g.stop.1) (easeInOut (progress t 0 100)) + 5350) := by
  have h1 := between_le (a := columnLeft g.start.2) (b := columnLeft g.stop.2)
    (easeInOut_le (progress t 0 100))
  have h2 := between_le (a := rowTop g.start.1) (b := rowTop g.stop.1) (easeInOut_le (progress t 0 100))
  generalize between (columnLeft g.start.2) (columnLeft g.stop.2) _ = p at *
  generalize between (rowTop g.start.1) (rowTop g.stop.1) _ = q at *
  simp only [OnTheWay, middleOf, columnLeft, rowTop, left, boardTop] at *
  omega

/-- In between, nothing flies about. At every moment after a move, each number on a tile in the picture is
either the number of a cell, in the middle of this cell, or the number of a gliding tile, on the way from the
cell where it was to the cell where it stops. And for the first 0.3 seconds every gliding tile is in the
picture. -/
theorem tiles_stay_on_their_way {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) (t : Nat) :
    (∀ x y size align color pieces,
      .text .tile x y size align color pieces ∈ draw (step s (.move d) r) t →
      (∃ cell, OnBoard cell ∧ (x, y) = middleOf cell ∧
        wholeText pieces = toString (cellAt (step s (.move d) r).board cell)) ∨
      (∃ g ∈ (step s (.move d) r).effects.glides, OnTheWay g.start g.stop x y ∧
        wholeText pieces = toString g.value)) ∧
    (t < 300 → ∀ g ∈ (step s (.move d) r).effects.glides, ∃ x y size color,
      OnTheWay g.start g.stop x y ∧
      .text .tile x y size .middle color [(true, toString g.value)] ∈ draw (step s (.move d) r) t) := by
  constructor
  · generalize step s (.move d) r = s'
    intro x y size align color pieces hq
    have hq : .text .tile x y size align color pieces ∈ tiles s' t := by
      simp only [draw, List.mem_append] at hq
      rcases hq with ((((hq | hq) | hq) | hq) | hq) | hq
      · have := pageShapes_layer _ hq; simp [Shape.layer] at this
      · simp [scoreBox] at hq
      · simp [scoreBox] at hq
      · exact hq
      · have := messageShapes_layer _ _ _ hq; simp [Shape.layer] at this
      · have := gainShapes_layer _ _ _ hq; simp [Shape.layer] at this
    simp only [tiles, List.mem_flatMap] at hq
    obtain ⟨cell, hc, hq⟩ := hq
    have hc := mem_allCells.mp hc
    have stand : ∀ scale solid, .text .tile x y size align color pieces ∈
        tileShapes (columnLeft cell.2) (rowTop cell.1) scale solid (cellAt s'.board cell) →
        ∃ cell, OnBoard cell ∧ (x, y) = middleOf cell ∧
          wholeText pieces = toString (cellAt s'.board cell) := by
      intro scale solid hq
      obtain ⟨rfl, rfl, e⟩ := text_in_tile hq
      exact ⟨cell, hc, rfl, e⟩
    have glide : ∀ g ∈ s'.effects.glides, .text .tile x y size align color pieces ∈ glidingTile g t →
        ∃ g ∈ s'.effects.glides, OnTheWay g.start g.stop x y ∧ wholeText pieces = toString g.value := by
      intro g hg hq
      obtain ⟨rfl, rfl, e⟩ := text_in_tile hq
      exact ⟨g, hg, glide_on_the_way g t, e⟩
    split at hq
    · simp at hq
    · split at hq
      · exact .inl (stand _ _ hq)
      · unfold movingTile at hq
        simp only at hq
        split at hq
        · exact .inl (stand _ _ hq)
        · split at hq
          · exact .inl (stand _ _ hq)
          · rename_i g e
            exact .inr (glide g (List.mem_filter.mp (e ▸ List.mem_singleton_self g)).1 hq)
          · rcases List.mem_append.mp hq with hq | hq
            · obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq
              exact .inr (glide g (List.mem_filter.mp hg).1 hq)
            · exact .inl (stand _ _ hq)
  · intro ht
    have g := h.good
    have hf := (slideBoard_slid g.four d).1
    obtain ⟨new, _, hn, hn0, ea⟩ := addTile_some r.first (empty_after_slide g.four hm)
    have estep : step s (.move d) r = move s d r.first := rfl
    rw [estep, move_eq g hp hm, ea]
    intro x hx
    obtain ⟨ho, hpos⟩ := glide_stop g.four d hx
    have hne : x.stop ≠ new := by intro e; rw [e] at hpos; exact hpos hn0
    refine ⟨_, _, numberSize x.value * 1000 / 1000,
      blend (numberColor x.value) (blend (tileColor x.value) cellColor 1000) 1000,
      glide_on_the_way x t, ?_⟩
    simp only [draw, List.mem_append]
    left; left; right
    simp only [tiles, List.mem_flatMap]
    refine ⟨x.stop, mem_allCells.mpr ho, ?_⟩
    have hv : cellAt (setCell (slideBoard d s.board) new (newTile r.first.kind)) x.stop ≠ 0 := by
      rw [cellAt_setCell hf _ hn ho]; simpa [hne] using hpos
    have h300 : ¬ settled ≤ t := by unfold settled; omega
    simp only [hv, h300, ite_false]
    have hmem : x ∈ (glides d s.board).filter fun g => g.stop == x.stop :=
      List.mem_filter.mpr ⟨hx, by simp⟩
    have shape : Shape.text .tile
        (between (columnLeft x.start.2) (columnLeft x.stop.2) (easeInOut (progress t 0 100)) + 5350)
        (between (rowTop x.start.1) (rowTop x.stop.1) (easeInOut (progress t 0 100)) + 5350)
        (numberSize x.value * 1000 / 1000) .middle
        (blend (numberColor x.value) (blend (tileColor x.value) cellColor 1000) 1000)
        [(true, toString x.value)] ∈ glidingTile x t := by
      simp [glidingTile, tileShapes, tileSide]
    unfold movingTile
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq, hne, ite_false]
    revert hmem
    generalize (glides d s.board).filter (fun g => g.stop == x.stop) = l
    intro hmem
    match l with
    | [] => simp at hmem
    | [g] => obtain rfl := List.mem_singleton.mp hmem; exact shape
    | g :: g' :: l => exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hmem, shape⟩)

end Lean2048
