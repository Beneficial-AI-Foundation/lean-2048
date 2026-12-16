/- What is true in every state a player can get to. -/
import PROOF.Board

namespace Lean2048

theorem isTile_iff (v : Nat) : isTile v = true ↔ IsPowerOfTwo v := by
  simp only [isTile, IsPowerOfTwo, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨Nat.log2 v, ?_, h.symm⟩
    apply Classical.byContradiction
    intro hk
    have : Nat.log2 v = 0 := by omega
    rw [this] at h; omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, by rw [Nat.log2_two_pow]⟩
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk

theorem IsPowerOfTwo.double {v : Nat} (h : IsPowerOfTwo v) : IsPowerOfTwo (v + v) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k + 1, by omega, by rw [Nat.pow_succ]; omega⟩

theorem IsPowerOfTwo.ne_zero {v : Nat} (h : IsPowerOfTwo v) : v ≠ 0 := by
  obtain ⟨k, _, rfl⟩ := h; exact Nat.ne_of_gt (Nat.two_pow_pos k)

theorem newTile_cases (k : Nat) : newTile k = 2 ∨ newTile k = 4 := by
  unfold newTile; split <;> simp

theorem newTile_power (k : Nat) : IsPowerOfTwo (newTile k) := by
  rcases newTile_cases k with h | h <;> rw [h]
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩

/-- Reading a board through its rows or through its cells. -/
theorem mem_row_iff {b : Board} (h : IsFourByFour b) (P : Nat → Prop) :
    (∀ row ∈ b, ∀ v ∈ row, P v) ↔ ∀ cell, OnBoard cell → P (cellAt b cell) := by
  obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ := h.cells
  constructor
  · rintro h ⟨r, c⟩ hc
    obtain ⟨h1, h2⟩ := onBoard_cases hc
    simp only at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp [cellAt] <;> simp_all
  · intro h
    have k := fun r c (hr : r < 4) (hc : c < 4) => h (r, c) ⟨hr, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨k 0 0 (by omega) (by omega), k 0 1 (by omega) (by omega), k 0 2 (by omega) (by omega),
        k 0 3 (by omega) (by omega)⟩,
      ⟨k 1 0 (by omega) (by omega), k 1 1 (by omega) (by omega), k 1 2 (by omega) (by omega),
        k 1 3 (by omega) (by omega)⟩,
      ⟨k 2 0 (by omega) (by omega), k 2 1 (by omega) (by omega), k 2 2 (by omega) (by omega),
        k 2 3 (by omega) (by omega)⟩,
      ⟨k 3 0 (by omega) (by omega), k 3 1 (by omega) (by omega), k 3 2 (by omega) (by omega),
        k 3 3 (by omega) (by omega)⟩⟩

theorem has2048_iff {b : Board} (h : IsFourByFour b) :
    has2048 b = true ↔ ∃ cell, OnBoard cell ∧ 2048 ≤ cellAt b cell := by
  have k := mem_row_iff h (fun v => ¬ 2048 ≤ v)
  simp only [has2048, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨row, hr, v, hv, hb⟩
    apply Classical.byContradiction
    intro hno
    exact (k.mpr fun cell hc hv => hno ⟨cell, hc, hv⟩) row hr v hv hb
  · rintro ⟨cell, hc, hv⟩
    apply Classical.byContradiction
    intro hno
    exact (k.mp fun row hr v hv hb => hno ⟨row, hr, v, hv, hb⟩) cell hc hv

/-! ### Adding a tile -/

theorem mem_emptyCells {b : Board} {cell : Nat × Nat} :
    cell ∈ emptyCells b ↔ OnBoard cell ∧ cellAt b cell = 0 := by
  simp [emptyCells, List.mem_filter, mem_allCells]

theorem emptyCells_nodup {b : Board} : (emptyCells b).Nodup := by
  exact List.Pairwise.filter _ (by decide : allCells.Nodup)

/-- What `addTile` does when there is an empty cell. -/
theorem addTile_some {b : Board} (r : Roll) (h : ∃ cell, OnBoard cell ∧ cellAt b cell = 0) :
    ∃ cell, (emptyCells b)[r.cell % (emptyCells b).length]? = some cell ∧ OnBoard cell ∧
      cellAt b cell = 0 ∧ addTile b r = (setCell b cell (newTile r.kind), [cell]) := by
  obtain ⟨c₀, h₀, e₀⟩ := h
  have hpos : 0 < (emptyCells b).length := List.length_pos_of_mem (mem_emptyCells.mpr ⟨h₀, e₀⟩)
  have hlt := Nat.mod_lt r.cell hpos
  have hg := List.getElem?_eq_getElem hlt
  have hm := mem_emptyCells.mp (List.getElem_mem hlt)
  refine ⟨_, hg, hm.1, hm.2, ?_⟩
  simp only [addTile, hg]

theorem addTile_none {b : Board} (r : Roll) (h : ¬ ∃ cell, OnBoard cell ∧ cellAt b cell = 0) :
    addTile b r = (b, []) := by
  have : emptyCells b = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc; exact h ⟨c, mem_emptyCells.mp hc⟩
  simp [addTile, this]

theorem addTile_four {b : Board} (h : IsFourByFour b) (r : Roll) : IsFourByFour (addTile b r).1 := by
  by_cases he : ∃ cell, OnBoard cell ∧ cellAt b cell = 0
  · obtain ⟨cell, _, hc, _, e⟩ := addTile_some r he
    rw [e]; exact setCell_four h _ hc
  · rw [addTile_none r he]; exact h

/-- Every cell of the board after adding a tile is as before, or it was empty and has the tile. -/
theorem addTile_cell {b : Board} (h : IsFourByFour b) (r : Roll) {cell : Nat × Nat}
    (hc : OnBoard cell) : cellAt (addTile b r).1 cell = cellAt b cell ∨
      (cellAt b cell = 0 ∧ cellAt (addTile b r).1 cell = newTile r.kind) := by
  by_cases he : ∃ cell, OnBoard cell ∧ cellAt b cell = 0
  · obtain ⟨c, _, hc', h0, e⟩ := addTile_some r he
    rw [e]; simp only [cellAt_setCell h _ hc' hc]
    by_cases hq : cell = c
    · subst hq; right; simp [h0]
    · left; simp [hq]
  · rw [addTile_none r he]; left; rfl

/-! ### The invariant -/

/-- True in every state a player can get to. -/
structure Good (s : State) : Prop where
  four : IsFourByFour s.board
  cells : ∀ cell, OnBoard cell → cellAt s.board cell = 0 ∨ IsPowerOfTwo (cellAt s.board cell)
  some : ∃ cell, OnBoard cell ∧ cellAt s.board cell ≠ 0
  best : s.score ≤ s.best
  keep : s.keep = true → has2048 s.board = true

theorem emptyBoard_four : IsFourByFour emptyBoard := by simp [IsFourByFour, emptyBoard]

theorem cellAt_emptyBoard {cell : Nat × Nat} (h : OnBoard cell) : cellAt emptyBoard cell = 0 := by
  obtain ⟨r, c⟩ := cell
  obtain ⟨h1, h2⟩ := onBoard_cases h
  simp only at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> rfl

theorem newGame_good (best : Nat) (r : Rolls) : Good (newGame best r) := by
  have h1 := addTile_four emptyBoard_four r.first
  refine ⟨addTile_four h1 r.second, ?_, ?_, Nat.zero_le _, by simp [newGame]⟩
  · intro cell hc
    have e0 := cellAt_emptyBoard hc
    simp only [newGame]
    rcases addTile_cell h1 r.second hc with e | ⟨_, e⟩
    · rw [e]
      rcases addTile_cell emptyBoard_four r.first hc with e' | ⟨_, e'⟩
      · left; rw [e', e0]
      · right; rw [e']; exact newTile_power _
    · right; rw [e]; exact newTile_power _
  · obtain ⟨c, _, hc, _, e⟩ :=
      addTile_some r.first ⟨(0, 0), ⟨by simp, by simp⟩, cellAt_emptyBoard ⟨by simp, by simp⟩⟩
    have hv : cellAt (addTile emptyBoard r.first).1 c = newTile r.first.kind := by
      rw [e]; simp [cellAt_setCell emptyBoard_four _ hc hc]
    have hn := (newTile_power r.first.kind).ne_zero
    refine ⟨c, hc, ?_⟩
    simp only [newGame]
    rcases addTile_cell h1 r.second hc with e' | ⟨e0, _⟩
    · rw [e', hv]; exact hn
    · rw [hv] at e0; exact absurd e0 hn

/-- A tile after sliding is a tile that was there or a merged one; and its cell is on a line. -/
theorem slideBoard_cell {b : Board} (h : IsFourByFour b) (d : Dir) {cell : Nat × Nat}
    (hc : OnBoard cell) (hv : cellAt (slideBoard d b) cell ≠ 0) :
    (∃ old, OnBoard old ∧ cellAt b old = cellAt (slideBoard d b) cell) ∨
    (cellAt (slideBoard d b) cell ∈ mergedOnBoard d b) := by
  obtain ⟨i, hi, hm⟩ := cell_in_lineOf (b := slideBoard d b) (d := d) hc
  rw [(slideBoard_lines h d).2 i hi] at hm
  have key : cellAt (slideBoard d b) cell ∈ lineOf d b i ∨
      ∃ w ∈ mergedTiles (tilesOf (lineOf d b i)), cellAt (slideBoard d b) cell = w := by
    cases d <;> exact slideLine_mem _ _ _ _ _ hm hv
  rcases key with k | ⟨w, hw, e⟩
  · left; exact mem_lineOf hi k
  · right; rw [e]
    simp only [mergedOnBoard, List.mem_flatMap]
    exact ⟨i, by simp; omega, hw⟩

/-- A merged tile is on the board after sliding and is twice a tile that was there. -/
theorem mergedOnBoard_mem {b : Board} (h : IsFourByFour b) (d : Dir) {v : Nat}
    (hv : v ∈ mergedOnBoard d b) : (∃ cell, OnBoard cell ∧ cellAt (slideBoard d b) cell = v) ∧
      ∃ old, OnBoard old ∧ cellAt b old ≠ 0 ∧ v = cellAt b old + cellAt b old := by
  simp only [mergedOnBoard, List.mem_flatMap] at hv
  obtain ⟨i, hi, hv⟩ := hv
  have hi : i < 4 := by simp at hi; omega
  have key : v ∈ slideLine (lineOf d b i) ∧ ∃ w ∈ lineOf d b i, w ≠ 0 ∧ v = w + w := by
    cases d <;> exact mergedTiles_mem _ _ _ _ _ hv
  obtain ⟨k1, w, hw, hw0, e⟩ := key
  rw [← (slideBoard_lines h d).2 i hi] at k1
  obtain ⟨old, ho, eo⟩ := mem_lineOf hi hw
  exact ⟨mem_lineOf hi k1, old, ho, by rw [eo]; exact hw0, by rw [eo]; exact e⟩

/-- A tile is still there after sliding, or a tile twice as high is. -/
theorem slideBoard_keeps {b : Board} (h : IsFourByFour b) (d : Dir) {cell : Nat × Nat}
    (hc : OnBoard cell) (hv : cellAt b cell ≠ 0) :
    ∃ new, OnBoard new ∧ cellAt b cell ≤ cellAt (slideBoard d b) new := by
  obtain ⟨i, hi, hm⟩ := cell_in_lineOf (b := b) (d := d) hc
  have key : cellAt b cell ∈ slideLine (lineOf d b i) ∨
      cellAt b cell + cellAt b cell ∈ slideLine (lineOf d b i) := by
    cases d <;> exact slideLine_keeps _ _ _ _ _ hm hv
  rw [← (slideBoard_lines h d).2 i hi] at key
  rcases key with k | k <;> obtain ⟨new, hn, e⟩ := mem_lineOf hi k <;> exact ⟨new, hn, by omega⟩

/-- A cell that has a tile keeps it when a new tile is added. -/
theorem addTile_keeps {b : Board} (h : IsFourByFour b) (r : Roll) {cell : Nat × Nat}
    (hc : OnBoard cell) (hv : cellAt b cell ≠ 0) : cellAt (addTile b r).1 cell = cellAt b cell := by
  rcases addTile_cell h r hc with e | ⟨e, _⟩
  · exact e
  · exact absurd e hv

theorem move_good {s : State} (g : Good s) (d : Dir) (r : Roll) : Good (move s d r) := by
  unfold move
  split
  · exact g
  · simp only
    split
    · exact g
    · have hf := (slideBoard_slid g.four d).1
      have hk : ∀ cell, OnBoard cell → cellAt s.board cell ≠ 0 → ∃ new, OnBoard new ∧
          cellAt s.board cell ≤ cellAt (addTile (slideBoard d s.board) r).1 new := by
        intro cell hc hv
        obtain ⟨new, hn, hle⟩ := slideBoard_keeps g.four d hc hv
        refine ⟨new, hn, ?_⟩
        rw [addTile_keeps hf r hn (by omega)]; exact hle
      refine ⟨addTile_four hf r, ?_, ?_, Nat.le_max_right .., ?_⟩
      · intro cell hc
        rcases addTile_cell hf r hc with e | ⟨_, e⟩
        · simp only [e]
          by_cases hv : cellAt (slideBoard d s.board) cell = 0
          · left; exact hv
          · right
            rcases slideBoard_cell g.four d hc hv with ⟨old, ho, eo⟩ | hm
            · rcases g.cells old ho with e0 | hp
              · rw [eo] at e0; exact absurd e0 hv
              · rw [← eo]; exact hp
            · obtain ⟨_, old, ho, h0, ev⟩ := mergedOnBoard_mem g.four d hm
              rcases g.cells old ho with e0 | hp
              · exact absurd e0 h0
              · rw [ev]; exact hp.double
        · right; simp only [e]; exact newTile_power _
      · obtain ⟨cell, hc, hv⟩ := g.some
        obtain ⟨new, hn, hle⟩ := hk cell hc hv
        exact ⟨new, hn, by simp only; omega⟩
      · intro hkeep
        obtain ⟨cell, hc, hv⟩ := (has2048_iff g.four).mp (g.keep hkeep)
        obtain ⟨new, hn, hle⟩ := hk cell hc (by omega)
        exact (has2048_iff (addTile_four hf r)).mpr ⟨new, hn, by omega⟩

theorem step_good {s : State} (g : Good s) (a : Action) (r : Rolls) : Good (step s a r) := by
  cases a with
  | move d => exact move_good g d r.first
  | newGame => exact newGame_good _ _
  | keepGoing =>
    simp only [step]
    split
    · rename_i hw
      refine ⟨g.four, g.cells, g.some, g.best, fun _ => ?_⟩
      simp only [State.won, Bool.and_eq_true] at hw
      exact hw.1.1
    · exact g

theorem length_sixteen {α} {l : List α} (h : l.length = 16) :
    ∃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃,
      l = [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃] := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem openNumbers_good {ns : List Nat} {s : State} (h : openNumbers ns = some s) : Good s := by
  unfold openNumbers at h
  split at h
  · rename_i best score keep cells
    simp only at h
    split at h
    · rename_i hc
      obtain ⟨hl, hall, hany, hb, hk, hk2⟩ := hc
      obtain ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, rfl⟩ :=
        length_sixteen hl
      simp only [Option.some.injEq] at h
      subst h
      have hf : IsFourByFour [[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]] := by
        simp [IsFourByFour]
      refine ⟨hf, ?_, ?_, hb, ?_⟩
      · apply (mem_row_iff hf fun v => v = 0 ∨ IsPowerOfTwo v).mp
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, isTile_iff] at hall
        intro row hr v hv
        exact hall v (List.mem_flatten_of_mem hr hv)
      · apply Classical.byContradiction
        intro hno
        have hz := (mem_row_iff hf fun v => v = 0).mpr fun cell hc =>
          Classical.byContradiction fun hx => hno ⟨cell, hc, hx⟩
        simp only [List.any_eq_true, isTile_iff] at hany
        obtain ⟨v, hv, hp⟩ := hany
        obtain ⟨row, hr, hv'⟩ := List.mem_flatten.mp (show v ∈ List.flatten
          [[a₀, a₁, a₂, a₃], [b₀, b₁, b₂, b₃], [c₀, c₁, c₂, c₃], [d₀, d₁, d₂, d₃]] from hv)
        exact hp.ne_zero (hz row hr v hv')
      · intro hkk
        apply hk2
        simpa using hkk
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem start_good (saved : String) (r : Rolls) : Good (start saved r) := by
  unfold start
  split
  · rename_i s h
    obtain ⟨ns, _, hs⟩ := Option.bind_eq_some_iff.mp h
    split
    · exact newGame_good _ _
    · exact openNumbers_good hs
  · exact newGame_good _ _

/-- Every state a player can get to is good. -/
theorem Reachable.good {s : State} (h : Reachable s) : Good s := by
  induction h with
  | start saved r => exact start_good saved r
  | step s a r _ ih => exact step_good ih a r

end Lean2048
