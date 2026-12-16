import Challenge.Definitions.Rules

namespace Lean2048

/-- The first picture after a move that changed the board shows every cell as it was before the
move, so no tile jumps. -/
theorem animation_begins_with_the_old_picture {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {cell : Nat × Nat} (hc : OnBoard cell) :
    numbersIn cell (draw (step s (.move d) r) 0) =
      if cellAt s.board cell = 0 then [] else [toString (cellAt s.board cell)] := sorry

/-- When a move changes the board, the tiles glide to the right cells: the numbers of the tiles that
glide to a cell add up to the number this cell has after sliding and merging. -/
theorem tiles_glide_to_where_they_belong {s : State} (h : Reachable s) (d : Dir) (r : Rolls)
    (hp : Playing s) (hm : CanMove s.board d) {slid : Board} (hs : Slid d s.board slid)
    {cell : Nat × Nat} (hc : OnBoard cell) :
    (((step s (.move d) r).effects.glides.filter fun g => g.stop == cell).map (·.value)).sum =
      cellAt slid cell := sorry

end Lean2048
