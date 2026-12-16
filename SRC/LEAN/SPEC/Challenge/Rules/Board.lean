import Challenge.Definitions.Rules

namespace Lean2048

/-- The board always has four rows of four cells. -/
theorem board_is_four_by_four {s : State} (h : Reachable s) : IsFourByFour s.board := sorry

/-- Every cell is always empty or holds a power of two: 2, 4, 8, 16 and so on. -/
theorem every_tile_is_a_power_of_two {s : State} (h : Reachable s) :
    ∀ row ∈ s.board, ∀ v ∈ row, v = 0 ∨ IsPowerOfTwo v := sorry

/-- A new game begins with score 0 and exactly two tiles, each a 2 or a 4 as the random numbers say,
on an otherwise empty board. The best score stays. -/
theorem new_game_has_two_tiles (s : State) (r : Rolls) :
    ∃ one two, OnBoard one ∧ OnBoard two ∧ one ≠ two ∧
      (step s .newGame r).score = 0 ∧ (step s .newGame r).best = s.best ∧
      IsFourByFour (step s .newGame r).board ∧ ∀ cell, OnBoard cell →
        cellAt (step s .newGame r).board cell =
          if cell = one then newTile r.first.kind
          else if cell = two then newTile r.second.kind else 0 := sorry

/-- In a new game no cell is preferred. Each of the 16 cells gets the first tile for exactly one of the
16 remainders that the first random number can have when it is divided by 16; after that, each of the
other 15 cells gets the second tile for exactly one of 15 remainders of the second random number. -/
theorem new_game_prefers_no_cell (s : State) {one : Nat × Nat} (h1 : OnBoard one) :
    ∃ k, k < 16 ∧ ∀ two, OnBoard two → two ≠ one → ∃ j, j < 15 ∧ ∀ r : Rolls, r.first.cell % 16 = k →
      cellAt (step s .newGame r).board one = newTile r.first.kind ∧
      (cellAt (step s .newGame r).board two ≠ 0 ↔ r.second.cell % 15 = j) := sorry

end Lean2048
