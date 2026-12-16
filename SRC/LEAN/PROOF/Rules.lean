/- The claims about the rules: moves, new tiles, score, winning and losing. -/
import PROOF.Invariant

namespace Lean2048

/-! ### The board -/

/-- The board always has four rows of four cells. -/
theorem board_is_four_by_four {s : State} (h : Reachable s) : IsFourByFour s.board := h.good.four

/-- Every cell is always empty or holds a power of two: 2, 4, 8, 16 and so on. -/
theorem every_tile_is_a_power_of_two {s : State} (h : Reachable s) :
    ∀ row ∈ s.board, ∀ v ∈ row, v = 0 ∨ IsPowerOfTwo v :=
  (mem_row_iff h.good.four fun v => v = 0 ∨ IsPowerOfTwo v).mpr h.good.cells

/-! ### What a move does, in terms of the code -/

/-- The state after a move that changes the board. -/
theorem move_eq {s : State} {d : Dir} (g : Good s) (hp : Playing s) (hm : CanMove s.board d)
    (r : Roll) : move s d r =
      { board := (addTile (slideBoard d s.board) r).1
        score := s.score + gained d s.board
        best := max s.best (s.score + gained d s.board)
        keep := s.keep
        effects := { glides := glides d s.board, born := (addTile (slideBoard d s.board) r).2,
                     points := gained d s.board } } := by
  have hc := (canMove_iff g.four d).mp hm
  obtain ⟨h1, h2⟩ := hp
  simp [move, h1, h2, hc]

/-- A board that is not full after the rule: a move that changes the board leaves an empty cell. -/
theorem empty_after_slide {b : Board} (h : IsFourByFour b) {d : Dir} (hm : CanMove b d) :
    ∃ cell, OnBoard cell ∧ cellAt (slideBoard d b) cell = 0 := by
  obtain ⟨i, hi, hne⟩ := hm
  have hl := (slideBoard_slid h d).2 i hi
  have key : 0 ∈ lineRule (lineOf d b i) := by
    cases d <;> exact lineRule_zero _ _ _ _ hne
  rw [← hl] at key
  exact mem_lineOf hi key

/-! ### The claims -/

/-- When a move changes the board, every row (or every column, for a move up or down) becomes what
the rule of 2048 says: the tiles slide to the side of the move, equal neighbours merge starting at
that side, and no tile merges twice. Then exactly one new tile appears in a cell that was empty, and
no other cell changes. -/
theorem move_follows_the_rule {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    ∃ slid, Slid d s.board slid ∧
      OneNewTile slid (step s (.move d) r).board (newTile r.first.kind) := by
  have g := h.good
  have hs := slideBoard_slid g.four d
  refine ⟨slideBoard d s.board, hs, ?_⟩
  obtain ⟨cell, _, hc, h0, e⟩ := addTile_some r.first (empty_after_slide g.four hm)
  have eb : (step s (.move d) r).board = setCell (slideBoard d s.board) cell (newTile r.first.kind) := by
    simp only [step, move_eq g hp hm, e]
  refine ⟨cell, hc, h0, ?_, ?_⟩
  · rw [eb, cellAt_setCell hs.1 _ hc hc]; simp
  · intro other ho hne
    rw [eb, cellAt_setCell hs.1 _ hc ho]; simp [hne]

/-- A move that would not change the board leaves the whole game exactly as it was: no new tile, no
points. The same holds for every move while "Game over!" or "You win!" waits for an answer. -/
theorem useless_move_changes_nothing {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hn : ¬ (Playing s ∧ CanMove s.board d)) : step s (.move d) r = s := by
  simp only [step, move]
  split
  · rfl
  · rename_i hp
    have hp : Playing s := by simpa [Playing] using hp
    have hc : ¬ CanMove s.board d := fun hm => hn ⟨hp, hm⟩
    rw [canMove_iff h.good.four d] at hc
    have hc : slideBoard d s.board = s.board := Classical.byContradiction hc
    simp [hc]

/-- Of any ten consecutive values of the random number that chooses the new tile, nine give a 2 and
one gives a 4. -/
theorem nine_of_ten_new_tiles_are_twos (n : Nat) :
    ((List.range 10).map fun i => newTile (n + i)).count 2 = 9 ∧
    ((List.range 10).map fun i => newTile (n + i)).count 4 = 1 := by
  have hm : ∀ i, newTile (n + i) = newTile (n % 10 + i) := by
    intro i; simp only [newTile]; congr 1; simp [Nat.add_mod]
  have hlt : n % 10 < 10 := Nat.mod_lt _ (by omega)
  simp only [hm]
  generalize n % 10 = m at hlt
  have all : ∀ m, m < 10 → ((List.range 10).map fun i => newTile (m + i)).count 2 = 9 ∧
      ((List.range 10).map fun i => newTile (m + i)).count 4 = 1 := by decide
  exact all m hlt

/-- When a move changes the board, every cell that is empty after the tiles have moved can get the
new tile, and none is preferred: with n empty cells, each belongs to exactly one of the n remainders
the random number can have when it is divided by n. -/
theorem every_empty_cell_has_an_equal_chance {s : State} (h : Reachable s) (d : Dir)
    (hp : Playing s) (hm : CanMove s.board d) {slid : Board} (hs : Slid d s.board slid)
    {cell : Nat × Nat} (hc : OnBoard cell) (h0 : cellAt slid cell = 0) :
    ∃ k, k < emptyCount slid ∧ ∀ r : Rolls,
      cellAt (step s (.move d) r).board cell ≠ 0 ↔ r.first.cell % emptyCount slid = k := by
  have g := h.good
  have e := hs.eq g.four
  subst e
  have hmem := mem_emptyCells.mpr ⟨hc, h0⟩
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem hmem
  refine ⟨k, hk, fun r => ?_⟩
  obtain ⟨c, hg, hc', h0', ea⟩ := addTile_some r.first ⟨cell, hc, h0⟩
  have eb : (step s (.move d) r).board = setCell (slideBoard d s.board) c (newTile r.first.kind) := by
    simp only [step, move_eq g hp hm, ea]
  rw [eb, cellAt_setCell hs.1 _ hc' hc]
  have hn := (newTile_power r.first.kind).ne_zero
  have hpos : 0 < (emptyCells (slideBoard d s.board)).length := by omega
  have hlt := Nat.mod_lt r.first.cell hpos
  have hg' : (emptyCells (slideBoard d s.board))[r.first.cell % (emptyCells (slideBoard d s.board)).length] = c := by
    rw [List.getElem?_eq_getElem hlt] at hg; exact Option.some.inj hg
  change _ ↔ r.first.cell % (emptyCells (slideBoard d s.board)).length = k
  constructor
  · intro hx
    by_cases hq : cell = c
    · have : (emptyCells (slideBoard d s.board))[r.first.cell % (emptyCells (slideBoard d s.board)).length] =
          (emptyCells (slideBoard d s.board))[k] := by rw [hg', ek, hq]
      exact (List.Nodup.getElem_inj emptyCells_nodup).mp this
    · simp [hq, h0] at hx
  · intro hx
    have : cell = c := by rw [← hg', ← ek]; simp [hx]
    simp [this, hn]

/-- Sliding and merging keep the sum of all tiles: when a move changes the board, the sum grows by
exactly the number on the new tile. -/
theorem move_keeps_the_sum {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    tileSum (step s (.move d) r).board = tileSum s.board + newTile r.first.kind := by
  have g := h.good
  obtain ⟨cell, _, hc, h0, e⟩ := addTile_some r.first (empty_after_slide g.four hm)
  simp only [step, move_eq g hp hm, e]
  rw [tileSum_setCell (slideBoard_slid g.four d).1 _ hc h0, slideBoard_sum g.four]

/-- When a move changes the board, the score grows by exactly the sum of the tiles that this move
made by merging. -/
theorem score_grows_by_the_merged_tiles {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    (step s (.move d) r).score = s.score + (mergedOnBoard d s.board).sum := by
  simp only [step, move_eq h.good hp hm, gained_eq h.good.four]

/-- The best score is exact: whatever the player does, afterwards it is the larger of the best score before
and the score now. So it is never below the score and never falls, also when a new game begins. -/
theorem best_is_the_highest_score {s : State} (h : Reachable s) (a : Action) (r : Rolls) :
    (step s a r).best = max s.best (step s a r).score := by
  have hb := h.good.best
  have key : ∀ x y : Nat, y ≤ x → x = max x y := by intro x y h; omega
  cases a with
  | newGame => exact key _ _ (Nat.zero_le _)
  | keepGoing => simp only [step]; split <;> exact key _ _ hb
  | move d =>
    simp only [step, move]
    split
    · exact key _ _ hb
    · split
      · exact key _ _ hb
      · rfl

/-- A new game begins with score 0 and exactly two tiles, each a 2 or a 4 as the random numbers say,
on an otherwise empty board. The best score stays. -/
theorem new_game_has_two_tiles (s : State) (r : Rolls) :
    ∃ one two, OnBoard one ∧ OnBoard two ∧ one ≠ two ∧
      (step s .newGame r).score = 0 ∧ (step s .newGame r).best = s.best ∧
      IsFourByFour (step s .newGame r).board ∧ ∀ cell, OnBoard cell →
        cellAt (step s .newGame r).board cell =
          if cell = one then newTile r.first.kind
          else if cell = two then newTile r.second.kind else 0 := by
  have hz : ∀ c, OnBoard c → cellAt emptyBoard c = 0 := fun c h => cellAt_emptyBoard h
  have o0 : OnBoard (0, 0) := ⟨by simp, by simp⟩
  have o1 : OnBoard (0, 1) := ⟨by simp, by simp⟩
  obtain ⟨one, _, h1, _, e1⟩ := addTile_some (b := emptyBoard) r.first ⟨(0, 0), o0, hz _ o0⟩
  have hf := setCell_four emptyBoard_four (newTile r.first.kind) h1
  have hfree : ∃ cell, OnBoard cell ∧ cellAt (setCell emptyBoard one (newTile r.first.kind)) cell = 0 := by
    by_cases hq : one = (0, 0)
    · refine ⟨(0, 1), o1, ?_⟩
      rw [cellAt_setCell emptyBoard_four _ h1 o1, hz _ o1]; simp [hq]
    · refine ⟨(0, 0), o0, ?_⟩
      rw [cellAt_setCell emptyBoard_four _ h1 o0, hz _ o0]; simp [Ne.symm hq]
  obtain ⟨two, _, h2, h20, e2⟩ := addTile_some r.second hfree
  have hne : one ≠ two := by
    intro hq
    rw [← hq, cellAt_setCell emptyBoard_four _ h1 h1] at h20
    simp at h20
    exact (newTile_power _).ne_zero h20
  refine ⟨one, two, h1, h2, hne, rfl, rfl, addTile_four (addTile_four emptyBoard_four _) _, ?_⟩
  intro cell hc
  simp only [step, newGame, e1, e2]
  rw [cellAt_setCell hf _ h2 hc, cellAt_setCell emptyBoard_four _ h1 hc, hz _ hc]
  by_cases q1 : cell = one
  · subst q1; simp [hne]
  · simp [q1]

/-- What a new tile does to the board, by its random number: with the `n` empty cells in their order,
the remainder by `n` says which one is filled. -/
theorem addTile_at {b : Board} {cell : Nat × Nat} (hc : OnBoard cell) (h0 : cellAt b cell = 0) :
    ∃ k, k < (emptyCells b).length ∧ ∀ r : Roll, (r.cell % (emptyCells b).length = k →
      (addTile b r).1 = setCell b cell (newTile r.kind)) ∧
      (r.cell % (emptyCells b).length ≠ k → ∃ other, other ≠ cell ∧ OnBoard other ∧
        (addTile b r).1 = setCell b other (newTile r.kind)) := by
  have hmem := mem_emptyCells.mpr ⟨hc, h0⟩
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem hmem
  refine ⟨k, hk, fun r => ?_⟩
  obtain ⟨c, hg, hc', _, ea⟩ := addTile_some r ⟨cell, hc, h0⟩
  have hlt := Nat.mod_lt r.cell (show 0 < (emptyCells b).length by omega)
  have hg' : (emptyCells b)[r.cell % (emptyCells b).length] = c := by
    rw [List.getElem?_eq_getElem hlt] at hg; exact Option.some.inj hg
  constructor
  · intro e
    have : c = cell := by rw [← hg', ← ek]; simp [e]
    rw [ea, this]
  · intro e
    refine ⟨c, fun hq => e ?_, hc', by rw [ea]⟩
    apply (List.Nodup.getElem_inj (emptyCells_nodup (b := b))).mp
    rw [hg', ek, hq]

/-- In a new game no cell is preferred. Each of the 16 cells gets the first tile for exactly one of the
16 remainders that the first random number can have when it is divided by 16; after that, each of the
other 15 cells gets the second tile for exactly one of 15 remainders of the second random number. -/
theorem new_game_prefers_no_cell (s : State) {one : Nat × Nat} (h1 : OnBoard one) :
    ∃ k, k < 16 ∧ ∀ two, OnBoard two → two ≠ one → ∃ j, j < 15 ∧ ∀ r : Rolls, r.first.cell % 16 = k →
      cellAt (step s .newGame r).board one = newTile r.first.kind ∧
      (cellAt (step s .newGame r).board two ≠ 0 ↔ r.second.cell % 15 = j) := by
  obtain ⟨k, hk, e1⟩ := addTile_at h1 (cellAt_emptyBoard h1)
  have l16 : (emptyCells emptyBoard).length = 16 := by decide
  rw [l16] at hk e1
  refine ⟨k, hk, fun two h2 hne => ?_⟩
  -- The empty cells after the first tile do not depend on its number.
  have cells : ∀ v, v ≠ 0 → emptyCells (setCell emptyBoard one v) = allCells.filter fun c => c != one := by
    intro v hv
    unfold emptyCells
    apply List.filter_congr
    intro c hc
    have hc := mem_allCells.mp hc
    rw [cellAt_setCell emptyBoard_four v h1 hc, cellAt_emptyBoard hc]
    by_cases q : c = one <;> simp [q, hv]
  have l15 : ∀ c ∈ allCells, (allCells.filter fun c' => c' != c).length = 15 := by decide
  have l15 := l15 one (mem_allCells.mpr h1)
  have hmem : two ∈ allCells.filter fun c => c != one := by
    rw [List.mem_filter]; exact ⟨mem_allCells.mpr h2, by simpa using hne⟩
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hmem
  refine ⟨j, by omega, fun r hr => ?_⟩
  have hv := (newTile_power r.first.kind).ne_zero
  have b1 : (addTile emptyBoard r.first).1 = setCell emptyBoard one (newTile r.first.kind) := (e1 r.first).1 hr
  have hf := setCell_four emptyBoard_four (newTile r.first.kind) h1
  have z : ∀ c, OnBoard c → c ≠ one → cellAt (setCell emptyBoard one (newTile r.first.kind)) c = 0 := by
    intro c hc hn; rw [cellAt_setCell emptyBoard_four _ h1 hc, cellAt_emptyBoard hc]; simp [hn]
  obtain ⟨new, hg, hn, hn0, ea⟩ := addTile_some r.second ⟨two, h2, z two h2 hne⟩
  have hne1 : one ≠ new := by
    intro q; rw [← q, cellAt_setCell emptyBoard_four _ h1 h1] at hn0; simp at hn0; exact hv hn0
  have board : (step s .newGame r).board =
      setCell (setCell emptyBoard one (newTile r.first.kind)) new (newTile r.second.kind) := by
    simp only [step, newGame, b1, ea]
  rw [cells _ hv, l15] at hg
  have hlt : r.second.cell % 15 < (allCells.filter fun c => c != one).length := by omega
  have hg' : (allCells.filter fun c => c != one)[r.second.cell % 15] = new := by
    rw [List.getElem?_eq_getElem hlt] at hg; exact Option.some.inj hg
  rw [board, cellAt_setCell hf _ hn h1, cellAt_setCell hf _ hn h2, z two h2 hne]
  constructor
  · simp [hne1, cellAt_setCell emptyBoard_four _ h1 h1]
  · have hw := (newTile_power r.second.kind).ne_zero
    have inj := List.Nodup.getElem_inj (List.Pairwise.filter (fun c => c != one)
      (by decide : allCells.Nodup)) (hi := hlt) (hj := hj)
    rw [← inj, hg', ej]
    by_cases q : two = new
    · simp [q, hw]
    · simp [q, Ne.symm q]

/-! ### Game over -/

theorem movesLeft_iff {b : Board} (h : IsFourByFour b)
    (hs : ∃ cell, OnBoard cell ∧ cellAt b cell ≠ 0) :
    movesLeft b = false ↔ ∀ d, ¬ CanMove b d := by
  have hcan : (∀ d, ¬ CanMove b d) ↔ ∀ d, slideBoard d b = b := by
    simp only [canMove_iff h, ne_eq, Classical.not_not]
  rw [hcan]
  have hlines : ∀ d, slideBoard d b = b ↔ ∀ i, i < 4 → slideLine (lineOf d b i) = lineOf d b i := by
    intro d
    have hl := slideBoard_lines h d
    constructor
    · intro e i hi; rw [← hl.2 i hi, e]
    · intro e; exact lines_ext hl.1 h d fun i hi => by rw [hl.2 i hi, e i hi]
  have both : (∀ d, slideBoard d b = b) ↔
      (∀ i, i < 4 → (slideLine (lineOf .left b i) = lineOf .left b i ∧
        slideLine (lineOf .right b i) = lineOf .right b i)) ∧
      (∀ i, i < 4 → (slideLine (lineOf .up b i) = lineOf .up b i ∧
        slideLine (lineOf .down b i) = lineOf .down b i)) := by
    constructor
    · intro e
      exact ⟨fun i hi => ⟨(hlines _).mp (e _) i hi, (hlines _).mp (e _) i hi⟩,
        fun i hi => ⟨(hlines _).mp (e _) i hi, (hlines _).mp (e _) i hi⟩⟩
    · rintro ⟨e1, e2⟩ d
      cases d
      · exact (hlines _).mpr fun i hi => (e2 i hi).1
      · exact (hlines _).mpr fun i hi => (e1 i hi).2
      · exact (hlines _).mpr fun i hi => (e2 i hi).2
      · exact (hlines _).mpr fun i hi => (e1 i hi).1
  rw [both]
  simp only [lineOf, slideLine_stuck]
  obtain ⟨⟨r, c⟩, hc, hv⟩ := hs
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  have hsome : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0 ∨ b₀ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0 ∨ b₃ ≠ 0 ∨
      c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ d₀ ≠ 0 ∨ d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0 := by
    obtain ⟨h1, h2⟩ := onBoard_cases hc
    simp only at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp [cellAt] at hv <;> simp [hv]
  have k4 : ∀ P : Nat → Prop, (∀ i, i < 4 → P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    intro P
    constructor
    · intro h; exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩
    · rintro ⟨h0, h1, h2, h3⟩ i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption
  rw [k4, k4]
  simp only [cellAt, List.getD_cons_zero, List.getD_cons_succ, movesLeft, transpose, List.map_cons,
    List.map_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    List.contains_cons, List.contains_nil, beq_eq_false_iff_ne, ne_eq]
  generalize hasPair [a₀, a₁, a₂, a₃] = p1
  generalize hasPair [b₀, b₁, b₂, b₃] = p2
  generalize hasPair [c₀, c₁, c₂, c₃] = p3
  generalize hasPair [d₀, d₁, d₂, d₃] = p4
  generalize hasPair [a₀, b₀, c₀, d₀] = q1
  generalize hasPair [a₁, b₁, c₁, d₁] = q2
  generalize hasPair [a₂, b₂, c₂, d₂] = q3
  generalize hasPair [a₃, b₃, c₃, d₃] = q4
  constructor
  · rintro ⟨⟨⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩, ⟨hc0, hc1, hc2, hc3⟩, ⟨hd0, hd1, hd2, hd3⟩⟩,
      hp1, hp2, hp3, hp4⟩, hq1, hq2, hq3, hq4⟩
    refine ⟨⟨Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_⟩, ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_⟩⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, by assumption⟩ <;> omega
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    have full : a₀ ≠ 0 ∧ b₀ ≠ 0 ∧ c₀ ≠ 0 ∧ d₀ ≠ 0 ∧ a₁ ≠ 0 := by omega
    obtain ⟨f1, f2, f3, f4, f5⟩ := full
    have h1 := h1.resolve_left (fun h => f1 h.1)
    have h2 := h2.resolve_left (fun h => f2 h.1)
    have h3 := h3.resolve_left (fun h => f3 h.1)
    have h4 := h4.resolve_left (fun h => f4 h.1)
    have h5 := h5.resolve_left (fun h => f1 h.1)
    have h6 := h6.resolve_left (fun h => h1.2.1 h.1)
    have h7 := h7.resolve_left (fun h => h1.2.2.1 h.1)
    have h8 := h8.resolve_left (fun h => h1.2.2.2.1 h.1)
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2, h4.2.2.2.2⟩,
      h5.2.2.2.2, h6.2.2.2.2, h7.2.2.2.2, h8.2.2.2.2⟩ <;> omega

/-- The code's "over" means: no direction changes the board. -/
theorem over_iff {s : State} (g : Good s) : s.over = true ↔ ∀ d, ¬ CanMove s.board d := by
  rw [← movesLeft_iff g.four g.some]; simp [State.over]

theorem won_iff {s : State} (g : Good s) : s.won = true ↔
    (∃ cell, OnBoard cell ∧ 2048 ≤ cellAt s.board cell) ∧ s.keep = false ∧ ∃ d, CanMove s.board d := by
  have ho : s.over = false ↔ ∃ d, CanMove s.board d := by
    rw [← Bool.not_eq_true, over_iff g]; exact Classical.not_forall_not
  simp only [State.won, Bool.and_eq_true, Bool.not_eq_true', ho, has2048_iff g.four, and_assoc]

/-- In these claims a game is "over" and "You win!" waits for an answer exactly when the rules say so. Over:
no direction would change the board. "You win!": there is a tile of 2048 or more, "Keep going" was not
chosen in this game, and a move is still possible. -/
theorem over_and_won_are_exact {s : State} (h : Reachable s) :
    (s.over = true ↔ ∀ d, ¬ CanMove s.board d) ∧
    (s.won = true ↔ (∃ cell, OnBoard cell ∧ 2048 ≤ cellAt s.board cell) ∧ s.keep = false ∧
      ∃ d, CanMove s.board d) := ⟨over_iff h.good, won_iff h.good⟩

/-- No move makes the highest tile lower: wherever a tile was before the move, there is afterwards a
tile with the same or a higher number somewhere on the board. -/
theorem tiles_never_get_lost {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    {cell : Nat × Nat} (hc : OnBoard cell) :
    ∃ new, OnBoard new ∧ cellAt s.board cell ≤ cellAt (step s (.move d) r).board new := by
  by_cases hn : Playing s ∧ CanMove s.board d
  · by_cases hv : cellAt s.board cell = 0
    · exact ⟨cell, hc, by omega⟩
    · obtain ⟨new, ho, hle⟩ := slideBoard_keeps h.good.four d hc hv
      refine ⟨new, ho, ?_⟩
      simp only [step, move_eq h.good hn.1 hn.2]
      rw [addTile_keeps (slideBoard_slid h.good.four d).1 r.first ho (by omega)]
      exact hle
  · rw [useless_move_changes_nothing h d r hn]; exact ⟨cell, hc, Nat.le_refl _⟩

/-! ### Winning -/

theorem has2048_after {s : State} {d : Dir} (g : Good s) (hp : Playing s) (hm : CanMove s.board d)
    (r : Rolls) : has2048 (step s (.move d) r).board = true ↔
      has2048 s.board = true ∨ ∃ v ∈ mergedOnBoard d s.board, 2048 ≤ v := by
  have hf := (slideBoard_slid g.four d).1
  have hf' := addTile_four hf r.first
  simp only [step, move_eq g hp hm]
  rw [has2048_iff hf', has2048_iff g.four]
  constructor
  · rintro ⟨cell, hc, hv⟩
    rcases addTile_cell hf r.first hc with e | ⟨_, e⟩
    · rw [e] at hv
      rcases slideBoard_cell g.four d hc (by omega) with ⟨old, ho, eo⟩ | hin
      · left; exact ⟨old, ho, by omega⟩
      · right; exact ⟨_, hin, hv⟩
    · rw [e] at hv; rcases newTile_cases r.first.kind with q | q <;> omega
  · rintro (⟨cell, hc, hv⟩ | ⟨v, hv, hb⟩)
    · obtain ⟨new, hn, hle⟩ := slideBoard_keeps g.four d hc (by omega)
      exact ⟨new, hn, by rw [addTile_keeps hf r.first hn (by omega)]; omega⟩
    · obtain ⟨⟨cell, hc, e⟩, _⟩ := mergedOnBoard_mem g.four d hv
      exact ⟨cell, hc, by rw [addTile_keeps hf r.first hc (by omega)]; omega⟩

/-- A power of two below 2048 that doubles to 2048 or more doubles to exactly 2048. -/
theorem double_is_2048 {w : Nat} (hp : IsPowerOfTwo w) (h1 : w < 2048) (h2 : 2048 ≤ w + w) :
    w + w = 2048 := by
  obtain ⟨k, _, rfl⟩ := hp
  have hk : k < 11 := (Nat.pow_lt_pow_iff_right (by omega)).mp (show 2 ^ k < 2 ^ 11 from h1)
  have hk' : 10 ≤ k := by
    apply Classical.byContradiction
    intro hno
    have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have : k = 10 := by omega
  subst this; rfl

theorem won_after {s : State} {d : Dir} (g : Good s) (hp : Playing s) (hm : CanMove s.board d)
    (r : Rolls) : (step s (.move d) r).won = true ↔
      (∀ cell, OnBoard cell → cellAt s.board cell < 2048) ∧ 2048 ∈ mergedOnBoard d s.board ∧
      ∃ d', CanMove (step s (.move d) r).board d' := by
  have g' := step_good g (.move d) r
  have hk : (step s (.move d) r).keep = s.keep := by simp only [step, move_eq g hp hm]
  have hover : (step s (.move d) r).over = false ↔ ∃ d', CanMove (step s (.move d) r).board d' := by
    have := over_iff g'
    constructor
    · intro h0
      apply Classical.byContradiction
      intro hno
      rw [this.mpr fun d' hd => hno ⟨d', hd⟩] at h0; exact absurd h0 (by simp)
    · rintro ⟨d', hd⟩
      cases ho : (step s (.move d) r).over
      · rfl
      · exact absurd hd (this.mp ho d')
  have hkeep : s.keep = has2048 s.board := by
    cases hb : has2048 s.board
    · cases hq : s.keep
      · rfl
      · rw [g.keep hq] at hb; exact absurd hb (by simp)
    · have := hp.2
      simp only [State.won, hb, hp.1, Bool.true_and, Bool.not_false, Bool.and_true,
        Bool.not_eq_false'] at this
      exact this
  have hsmall : has2048 s.board = false ↔ ∀ cell, OnBoard cell → cellAt s.board cell < 2048 := by
    have := has2048_iff g.four
    constructor
    · intro hf cell hc
      apply Classical.byContradiction
      intro hno
      rw [this.mpr ⟨cell, hc, by omega⟩] at hf; exact absurd hf (by simp)
    · intro hall
      cases hb : has2048 s.board
      · rfl
      · obtain ⟨cell, hc, hv⟩ := this.mp hb; have := hall cell hc; omega
  simp only [State.won, Bool.and_eq_true, Bool.not_eq_true', hk, hover, hkeep, hsmall,
    has2048_after g hp hm r]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h2, ?_, h3⟩
    rcases h1 with h1 | ⟨v, hv, hb⟩
    · rw [hsmall.mpr h2] at h1; exact absurd h1 (by simp)
    · obtain ⟨_, old, ho, h0, e⟩ := mergedOnBoard_mem g.four d hv
      have hlt := h2 old ho
      have hp' := (g.cells old ho).resolve_left h0
      have := double_is_2048 hp' hlt (by omega)
      rw [← this, ← e]; exact hv
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨Or.inr ⟨2048, h2, Nat.le_refl _⟩, h1⟩, h3⟩

/-- The game remembers "Keep going" exactly: a new game begins without it, choosing it while "You win!"
waits sets it, and moves never change it. -/
theorem keep_going_is_remembered (s : State) (d : Dir) (r : Rolls) :
    (step s .newGame r).keep = false ∧ (step s .keepGoing r).keep = (s.keep || s.won) ∧
    (step s (.move d) r).keep = s.keep := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [step]; split <;> simp [*]
  · simp only [step, move]
    split
    · rfl
    · split <;> rfl

/-- When "You win!" is on the screen and the player chooses "Keep going", the game goes on with the same
tiles, score and best score, and moves count again. "You win!" does not come back in this game, whatever moves follow. -/
theorem keep_going_continues {s : State} (hw : s.won = true) (r : Rolls) :
    (step s .keepGoing r).board = s.board ∧ (step s .keepGoing r).score = s.score ∧
    (step s .keepGoing r).best = s.best ∧ Playing (step s .keepGoing r) ∧
    ∀ ms : List (Dir × Rolls), (moves (step s .keepGoing r) ms).won = false := by
  have e : step s .keepGoing r = { s with keep := true } := by simp [step, hw]
  have ho : s.over = false := by
    simp only [State.won, Bool.and_eq_true, Bool.not_eq_true'] at hw; exact hw.2
  have keeps : ∀ (ms : List (Dir × Rolls)) (t : State), t.keep = true → (moves t ms).keep = true := by
    intro ms
    induction ms with
    | nil => intro t ht; exact ht
    | cons m ms ih =>
      intro t ht
      apply ih
      simp only [step, move]
      split
      · exact ht
      · split <;> exact ht
  have nowin : ∀ t : State, t.keep = true → t.won = false := by
    intro t ht; simp [State.won, ht]
  rw [e]
  refine ⟨rfl, rfl, rfl, ⟨ho, nowin _ rfl⟩, fun ms => nowin _ (keeps ms _ rfl)⟩

end Lean2048
