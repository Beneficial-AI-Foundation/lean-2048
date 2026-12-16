import Challenge.Definitions.Rules

namespace Lean2048

/-- When a move changes the board, every row (or every column, for a move up or down) becomes what
the rule of 2048 says: the tiles slide to the side of the move, equal neighbours merge starting at
that side, and no tile merges twice. Then exactly one new tile appears in a cell that was empty, and
no other cell changes. -/
theorem move_follows_the_rule {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    ∃ slid, Slid d s.board slid ∧
      OneNewTile slid (step s (.move d) r).board (newTile r.first.kind) := sorry

/-- A move that would not change the board leaves the whole game exactly as it was: no new tile, no
points. The same holds for every move while "Game over!" or "You win!" waits for an answer. -/
theorem useless_move_changes_nothing {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hn : ¬ (Playing s ∧ CanMove s.board d)) : step s (.move d) r = s := sorry

/-- Sliding and merging keep the sum of all tiles: when a move changes the board, the sum grows by
exactly the number on the new tile. -/
theorem move_keeps_the_sum {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    tileSum (step s (.move d) r).board = tileSum s.board + newTile r.first.kind := sorry

/-- No move makes the highest tile lower: wherever a tile was before the move, there is afterwards a
tile with the same or a higher number somewhere on the board. -/
theorem tiles_never_get_lost {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    {cell : Nat × Nat} (hc : OnBoard cell) :
    ∃ new, OnBoard new ∧ cellAt s.board cell ≤ cellAt (step s (.move d) r).board new := sorry

end Lean2048
