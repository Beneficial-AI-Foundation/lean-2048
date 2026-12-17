import Challenge.Definitions.Rules

namespace Lean2048

/-- The first picture after a move that changed the board shows in every cell the number that was there before the
move, and no number in a cell that was empty. So if the tiles had stopped before the move (0.3 seconds after the
action before it), every cell shows the same number just before and just after the move. (If they were still moving,
the picture can jump.) -/
theorem animation_begins_with_the_old_picture {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {cell : Nat × Nat} (hc : OnBoard cell) :
    numbersIn cell (draw (step s (.move d) r) 0) =
      (if cellAt s.board cell = 0 then [] else [toString (cellAt s.board cell)]) ∧
    ∀ t, settled ≤ t → numbersIn cell (draw (step s (.move d) r) 0) = numbersIn cell (draw s t) := sorry

/-- When a move changes the board, every tile glides exactly once, from its own cell and with its own
number; nothing glides from an empty cell. -/
theorem every_tile_glides_once {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) :
    (∀ cell, OnBoard cell →
      ((step s (.move d) r).effects.glides.filter fun g => g.start == cell).map (·.value) =
        if cellAt s.board cell = 0 then [] else [cellAt s.board cell]) ∧
    ∀ g ∈ (step s (.move d) r).effects.glides, OnBoard g.start ∧ OnBoard g.stop := sorry

/-- When a move changes the board, the tiles glide to the right cells: the numbers of the tiles that
glide to a cell add up to the number this cell has after sliding and merging. -/
theorem tiles_glide_to_where_they_belong {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {slid : Board} (hs : Slid d s.board slid)
    {cell : Nat × Nat} (hc : OnBoard cell) :
    (((step s (.move d) r).effects.glides.filter fun g => g.stop == cell).map (·.value)).sum =
      cellAt slid cell := sorry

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
      .text .tile x y size .middle color [(true, toString g.value)] ∈ draw (step s (.move d) r) t) := sorry

end Lean2048
