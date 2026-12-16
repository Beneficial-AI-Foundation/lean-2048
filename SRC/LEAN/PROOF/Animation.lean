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

/-- During a move the tiles glide to the right places: the numbers of the tiles that arrive in a cell
add up to the number this cell has after sliding and merging. -/
theorem tiles_glide_to_where_they_belong {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {slid : Board} (hs : Slid d s.board slid)
    {cell : Nat × Nat} (hc : OnBoard cell) :
    (((step s (.move d) r).effects.glides.filter fun g => g.stop == cell).map (·.value)).sum =
      cellAt slid cell := by
  rw [hs.eq h.good.four]
  simp only [step, move_eq h.good hp hm]
  exact glides_sum h.good.four d hc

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

theorem le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- The animation of a move begins with the old picture: at the moment of the move every cell still
shows the number it had before, and no tile has jumped. -/
theorem animation_begins_with_the_old_picture {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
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
  -- The number in a cell of the new board is not zero where a tile stops.
  have stop_pos : ∀ x ∈ glides d s.board, OnBoard x.stop ∧ cellAt (slideBoard d s.board) x.stop ≠ 0 := by
    intro x hx
    obtain ⟨i, k, hi, hk, h0, e⟩ := mem_glides.mp hx
    have ho : OnBoard x.stop := by rw [e]; exact place_onBoard hi (stopOf_lt g.four d hi hk)
    refine ⟨ho, ?_⟩
    rw [← glides_sum g.four d ho]
    intro hz
    have := le_sum (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, beq_self_eq_true x.stop⟩, rfl⟩ :
      x.value ∈ ((glides d s.board).filter fun g => g.stop == x.stop).map (·.value))
    rw [hz] at this
    have hv : x.value = cellAt s.board (place d i k) := by rw [e]
    omega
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

end Lean2048
