import Challenge.Definitions.Rules

namespace Lean2048

/-- Of any ten consecutive values of the random number that chooses the new tile, nine give a 2 and
one gives a 4. -/
theorem nine_of_ten_new_tiles_are_twos (n : Nat) :
    ((List.range 10).map fun i => newTile (n + i)).count 2 = 9 ∧
    ((List.range 10).map fun i => newTile (n + i)).count 4 = 1 := sorry

/-- When a move changes the board, every cell that is empty after the tiles have moved can get the
new tile, and none is preferred: with n empty cells, each belongs to exactly one of the n remainders
the random number can have when it is divided by n. -/
theorem every_empty_cell_has_an_equal_chance {s : State} (h : Reachable s) (d : Dir)
    (hp : Playing s) (hm : CanMove s.board d) {slid : Board} (hs : Slid d s.board slid)
    {cell : Nat × Nat} (hc : OnBoard cell) (h0 : cellAt slid cell = 0) :
    ∃ k, k < emptyCount slid ∧ ∀ r : Rolls,
      cellAt (step s (.move d) r).board cell ≠ 0 ↔ r.first.cell % emptyCount slid = k := sorry

end Lean2048
