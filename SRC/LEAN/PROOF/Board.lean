/- Facts about boards: every 4x4 board is sixteen numbers, and what the board functions do with them. -/
import PROOF.Line

namespace Lean2048

theorem length_four {α} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- A 4x4 board is sixteen numbers. -/
theorem IsFourByFour.cells {b : Board} (h : IsFourByFour b) :
    ∃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃,
      b = [[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]] := by
  obtain ⟨hl, hr⟩ := h
  obtain ⟨w, x, y, z, rfl⟩ := length_four hl
  obtain ⟨_, _, _, _, rfl⟩ := length_four (hr w (by simp))
  obtain ⟨_, _, _, _, rfl⟩ := length_four (hr x (by simp))
  obtain ⟨_, _, _, _, rfl⟩ := length_four (hr y (by simp))
  obtain ⟨_, _, _, _, rfl⟩ := length_four (hr z (by simp))
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem onBoard_cases {cell : Nat × Nat} (h : OnBoard cell) :
    (cell.1 = 0 ∨ cell.1 = 1 ∨ cell.1 = 2 ∨ cell.1 = 3) ∧
    (cell.2 = 0 ∨ cell.2 = 1 ∨ cell.2 = 2 ∨ cell.2 = 3) := by
  unfold OnBoard at h; omega

theorem mem_allCells {cell : Nat × Nat} : cell ∈ allCells ↔ OnBoard cell := by
  obtain ⟨r, c⟩ := cell
  simp only [allCells, OnBoard, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc, r', hr, rfl, rfl⟩; omega
  · rintro ⟨hr, hc⟩; exact ⟨c, by omega, r, by omega, rfl, rfl⟩

/-- Two 4x4 boards with the same cells are the same. -/
theorem board_ext {b b' : Board} (h : IsFourByFour b) (h' : IsFourByFour b')
    (e : ∀ cell, OnBoard cell → cellAt b cell = cellAt b' cell) : b = b' := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h'.cells
  have k := fun r c (hr : r < 4) (hc : c < 4) => e (r, c) ⟨hr, hc⟩
  have k00 := k 0 0 (by omega) (by omega)
  have k01 := k 0 1 (by omega) (by omega)
  have k02 := k 0 2 (by omega) (by omega)
  have k03 := k 0 3 (by omega) (by omega)
  have k10 := k 1 0 (by omega) (by omega)
  have k11 := k 1 1 (by omega) (by omega)
  have k12 := k 1 2 (by omega) (by omega)
  have k13 := k 1 3 (by omega) (by omega)
  have k20 := k 2 0 (by omega) (by omega)
  have k21 := k 2 1 (by omega) (by omega)
  have k22 := k 2 2 (by omega) (by omega)
  have k23 := k 2 3 (by omega) (by omega)
  have k30 := k 3 0 (by omega) (by omega)
  have k31 := k 3 1 (by omega) (by omega)
  have k32 := k 3 2 (by omega) (by omega)
  have k33 := k 3 3 (by omega) (by omega)
  simp only [cellAt, List.getD_cons_zero, List.getD_cons_succ] at *
  subst_vars; rfl

/-! ### Sliding the board -/

/-- Split a line into its four cells after sliding. -/
theorem slideBoard_lines {b : Board} (h : IsFourByFour b) (d : Dir) :
    IsFourByFour (slideBoard d b) ∧
    ∀ i, i < 4 → lineOf d (slideBoard d b) i = slideLine (lineOf d b i) := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  cases d
  case left =>
    obtain ⟨_, _, _, _, ha⟩ := slideLine_form a₀ a₁ a₂ a₃
    obtain ⟨_, _, _, _, hb⟩ := slideLine_form b₀ b₁ b₂ b₃
    obtain ⟨_, _, _, _, hc⟩ := slideLine_form c₀ c₁ c₂ c₃
    obtain ⟨_, _, _, _, hd⟩ := slideLine_form d₀ d₁ d₂ d₃
    refine ⟨by simp [IsFourByFour, slideBoard, turn, turnBack, ha, hb, hc, hd], ?_⟩
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [lineOf, cellAt, slideBoard, turn, turnBack, ha, hb, hc, hd]
  case right =>
    obtain ⟨_, _, _, _, ha⟩ := slideLine_form a₃ a₂ a₁ a₀
    obtain ⟨_, _, _, _, hb⟩ := slideLine_form b₃ b₂ b₁ b₀
    obtain ⟨_, _, _, _, hc⟩ := slideLine_form c₃ c₂ c₁ c₀
    obtain ⟨_, _, _, _, hd⟩ := slideLine_form d₃ d₂ d₁ d₀
    refine ⟨by simp [IsFourByFour, slideBoard, turn, turnBack, ha, hb, hc, hd], ?_⟩
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [lineOf, cellAt, slideBoard, turn, turnBack, ha, hb, hc, hd]
  case up =>
    obtain ⟨_, _, _, _, ha⟩ := slideLine_form a₀ b₀ c₀ d₀
    obtain ⟨_, _, _, _, hb⟩ := slideLine_form a₁ b₁ c₁ d₁
    obtain ⟨_, _, _, _, hc⟩ := slideLine_form a₂ b₂ c₂ d₂
    obtain ⟨_, _, _, _, hd⟩ := slideLine_form a₃ b₃ c₃ d₃
    refine ⟨by simp [IsFourByFour, slideBoard, turn, turnBack, transpose, ha, hb, hc, hd], ?_⟩
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [lineOf, cellAt, slideBoard, turn, turnBack, transpose, ha, hb, hc, hd]
  case down =>
    obtain ⟨_, _, _, _, ha⟩ := slideLine_form d₀ c₀ b₀ a₀
    obtain ⟨_, _, _, _, hb⟩ := slideLine_form d₁ c₁ b₁ a₁
    obtain ⟨_, _, _, _, hc⟩ := slideLine_form d₂ c₂ b₂ a₂
    obtain ⟨_, _, _, _, hd⟩ := slideLine_form d₃ c₃ b₃ a₃
    refine ⟨by simp [IsFourByFour, slideBoard, turn, turnBack, transpose, ha, hb, hc, hd], ?_⟩
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [lineOf, cellAt, slideBoard, turn, turnBack, transpose, ha, hb, hc, hd]

theorem slideLine_lineOf (d : Dir) (b : Board) (i : Nat) :
    slideLine (lineOf d b i) = lineRule (lineOf d b i) := by
  cases d <;> exact slideLine_eq_rule ..

/-- The code slides the board by the rule. -/
theorem slideBoard_slid {b : Board} (h : IsFourByFour b) (d : Dir) : Slid d b (slideBoard d b) :=
  ⟨(slideBoard_lines h d).1, fun i hi => by rw [(slideBoard_lines h d).2 i hi, slideLine_lineOf]⟩

/-- A board is given by its four lines in any direction. -/
theorem lines_ext {b b' : Board} (h : IsFourByFour b) (h' : IsFourByFour b') (d : Dir)
    (e : ∀ i, i < 4 → lineOf d b i = lineOf d b' i) : b = b' := by
  refine board_ext h h' ?_
  rintro ⟨r, c⟩ hcell
  obtain ⟨hr, hc⟩ := onBoard_cases hcell
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  have e3 := e 3 (by omega)
  simp only at hr hc
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
    cases d <;> simp_all [lineOf]

/-- The rule leaves no choice: there is only one board it can lead to. -/
theorem Slid.eq {d : Dir} {b x : Board} (hb : IsFourByFour b) (h : Slid d b x) :
    x = slideBoard d b :=
  lines_ext h.1 (slideBoard_slid hb d).1 d fun i hi => by
    rw [h.2 i hi, (slideBoard_slid hb d).2 i hi]

/-- The code's test for a changed board agrees with the rule. -/
theorem canMove_iff {b : Board} (h : IsFourByFour b) (d : Dir) :
    CanMove b d ↔ slideBoard d b ≠ b := by
  have hs := slideBoard_slid h d
  constructor
  · rintro ⟨i, hi, hne⟩ he
    apply hne
    rw [← hs.2 i hi, he]
  · intro hne
    apply Classical.byContradiction
    intro hno
    apply hne
    refine lines_ext hs.1 h d fun i hi => ?_
    rw [hs.2 i hi]
    exact Classical.byContradiction fun hx => hno ⟨i, hi, hx⟩

/-- A cell of the board is in one of the lines, and the other way round. -/
theorem mem_lineOf {b : Board} {d : Dir} {i v : Nat} (hi : i < 4) (h : v ∈ lineOf d b i) :
    ∃ cell, OnBoard cell ∧ cellAt b cell = v := by
  cases d <;> simp only [lineOf, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, ⟨by simp; try omega, by simp; try omega⟩, rfl⟩

theorem cell_in_lineOf {b : Board} {d : Dir} {cell : Nat × Nat} (h : OnBoard cell) :
    ∃ i, i < 4 ∧ cellAt b cell ∈ lineOf d b i := by
  obtain ⟨r, c⟩ := cell
  obtain ⟨hr, hc⟩ := h
  simp only at hr hc
  cases d
  case left | right =>
    refine ⟨r, hr, ?_⟩
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> simp [lineOf]
  case up | down =>
    refine ⟨c, hc, ?_⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> simp [lineOf]

theorem gained_eq {b : Board} (h : IsFourByFour b) (d : Dir) :
    gained d b = (mergedOnBoard d b).sum := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  cases d <;>
    simp only [gained, turn, transpose, mergedOnBoard, lineOf, cellAt, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, slide_gained, List.flatMap_cons, List.flatMap_nil, List.sum_append,
      List.sum_cons, List.sum_nil, List.append_nil, Nat.add_zero]

theorem tileSum_lines {b : Board} (h : IsFourByFour b) (d : Dir) :
    tileSum b = (lineOf d b 0).sum + (lineOf d b 1).sum + (lineOf d b 2).sum + (lineOf d b 3).sum := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  cases d <;> simp [tileSum, lineOf, cellAt] <;> omega

theorem lineOf_sum (d : Dir) (b : Board) (i : Nat) :
    (slideLine (lineOf d b i)).sum = (lineOf d b i).sum := by
  cases d <;> simp [lineOf, slideLine_sum] <;> omega

theorem slideBoard_sum {b : Board} (h : IsFourByFour b) (d : Dir) :
    tileSum (slideBoard d b) = tileSum b := by
  have hs := slideBoard_lines h d
  rw [tileSum_lines hs.1 d, tileSum_lines h d, hs.2 0 (by omega), hs.2 1 (by omega),
    hs.2 2 (by omega), hs.2 3 (by omega)]
  simp only [lineOf_sum]

/-! ### Setting one cell -/

theorem setCell_four {b : Board} (h : IsFourByFour b) {cell : Nat × Nat} (v : Nat)
    (hc : OnBoard cell) : IsFourByFour (setCell b cell v) := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  obtain ⟨r, c⟩ := cell
  obtain ⟨h1, h2⟩ := onBoard_cases hc
  simp only at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [setCell, IsFourByFour]

theorem cellAt_setCell {b : Board} (h : IsFourByFour b) {cell other : Nat × Nat} (v : Nat)
    (hc : OnBoard cell) (ho : OnBoard other) :
    cellAt (setCell b cell v) other = if other = cell then v else cellAt b other := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  obtain ⟨r, c⟩ := cell
  obtain ⟨r', c'⟩ := other
  obtain ⟨h1, h2⟩ := onBoard_cases hc
  obtain ⟨h3, h4⟩ := onBoard_cases ho
  simp only at h1 h2 h3 h4
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl | rfl <;>
    simp [setCell, cellAt]

theorem tileSum_setCell {b : Board} (h : IsFourByFour b) {cell : Nat × Nat} (v : Nat)
    (hc : OnBoard cell) (he : cellAt b cell = 0) : tileSum (setCell b cell v) = tileSum b + v := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  obtain ⟨r, c⟩ := cell
  obtain ⟨h1, h2⟩ := onBoard_cases hc
  simp only at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [setCell, cellAt, tileSum] at he ⊢ <;> omega

end Lean2048
