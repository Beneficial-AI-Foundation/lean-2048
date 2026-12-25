/-
From shapes to pixels: every pixel of the window is painted, and a tile has the colour of its number.
-/
import Window.Rules
import Window.Proof.Cover

namespace Lean2048.Window

open LeanGtk

/-! ### Lists of shapes -/

theorem paint_append (look : Look) (zoom : Rat) (xs ys : List Shape) (p : Px) (c : Rgba) :
    colour (paint look zoom (xs ++ ys)) p c = colour (paint look zoom ys) p (colour (paint look zoom xs) p c) := by
  simp only [colour, paint, List.map_append, DisplayList.denote_append]

theorem paint_cons (look : Look) (zoom : Rat) (x : Shape) (xs : List Shape) (p : Px) (c : Rgba) :
    colour (paint look zoom (x :: xs)) p c = colour (paint look zoom xs) p (colour (paintShape look zoom x) p c) := by
  simp only [colour, paint, List.map_cons, DisplayList.denote_cons]

theorem paint_nil (look : Look) (zoom : Rat) (p : Px) (c : Rgba) : colour (paint look zoom []) p c = c := by
  simp [colour, paint]

theorem shape_outside (look : Look) (zoom : Rat) (x : Shape) (p : Px) (c : Rgba) (h : ¬ In (reach zoom x) p) :
    colour (paintShape look zoom x) p c = c := by
  rw [colour, paintShape, DisplayList.denote_clip_rect]
  exact ite_eq_right h

theorem shape_inside (look : Look) (zoom : Rat) (x : Shape) (p : Px) (c : Rgba) (h : In (reach zoom x) p) :
    colour (paintShape look zoom x) p c = colour (content look zoom x) p c := by
  rw [colour, paintShape, DisplayList.denote_clip_rect]
  exact ite_eq_left h

/-- Shapes that do not reach a pixel do not change it. -/
theorem paint_outside (look : Look) (zoom : Rat) (xs : List Shape) (p : Px) (c : Rgba)
    (h : ∀ x ∈ xs, ¬ In (reach zoom x) p) : colour (paint look zoom xs) p c = c := by
  induction xs generalizing c with
  | nil => exact paint_nil ..
  | cons x xs ih =>
    rw [paint_cons, shape_outside _ _ _ _ _ (h x (by simp)), ih _ fun y hy => h y (by simp [hy])]

/-! ### Boxes -/

/-- At normal size the box covers the block completely, and the block is within its reach. -/
def boxFills (block : IRect) (x y w h radius : Int) : Bool :=
  fills block (DisplayList.edges {} Aff.id (Path.ofRoundedRect (rect 1 x y w h) (len 1 radius))) &&
    !decide (rect 1 x y w h).IsEmpty &&
    (let r := pixels (rect 1 x y w h); r.x0 ≤ block.x0 && block.x1 ≤ r.x1 && r.y0 ≤ block.y0 && block.y1 ≤ r.y1)

theorem box_paints {block : IRect} {x y w h radius : Int} (cover : boxFills block x y w h radius = true)
    {p : Px} (hp : In block p) (look : Look) (layer : Layer) (fill : Color) (c : Rgba) :
    colour (paintShape look 1 (.box layer x y w h radius fill)) p c = rgba fill := by
  simp only [boxFills, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at cover
  obtain ⟨⟨cover, full⟩, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := cover
  rw [shape_inside]
  · exact box_colour (rgba_solid fill) full cover hp c
  · simp only [In, GRect.contains] at hp ⊢
    simp only [reach]
    omega

/-! ### Tiles at rest -/

/-- All places that a resting tile in a cell can reach. -/
def tileReaches (cell : Nat × Nat) : List IRect :=
  let x := columnLeft cell.2
  let y := rowTop cell.1
  [reach 1 (.glow .tile x y 0), reach 1 (.box .tile x y 10700 10700 300 ink),
    reach 1 (.box .tile (x + 100) (y + 100) 10500 10500 200 ink)] ++
  [5500, 4500, 3500, 3000].map fun size => reach 1 (.text .tile (x + 5350) (y + 5350) size .middle ink [])

/-- The two rectangles have no pixel in common. -/
def apart (a b : IRect) : Bool := a.x1 ≤ b.x0 || b.x1 ≤ a.x0 || a.y1 ≤ b.y0 || b.y1 ≤ a.y0

theorem not_in_of_apart {a b : IRect} (h : apart a b = true) {p : Px} (hp : In a p) : ¬ In b p := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [In, GRect.contains] at hp ⊢
  omega

/-- A computation about the sixteen cells: both boxes of a tile cover its strip, its number stays away from the strip,
and so does everything of the tiles that are painted later. -/
theorem strips_are_free :
    (∀ cell ∈ allCells, boxFills (strip cell) (columnLeft cell.2) (rowTop cell.1) 10700 10700 300 = true ∧
      boxFills (strip cell) (columnLeft cell.2 + 100) (rowTop cell.1 + 100) 10500 10500 200 = true ∧
      ∀ size ∈ [5500, 4500, 3500, 3000], apart (strip cell)
        (reach 1 (.text .tile (columnLeft cell.2 + 5350) (rowTop cell.1 + 5350) size .middle ink [])) = true) ∧
    allCells.Pairwise fun cell later => ∀ r ∈ tileReaches later, apart (strip cell) r = true := by
  decide +kernel

theorem blend_solid (v : Nat) : blend (tileColor v) cellColor 1000 = tileColor v := by
  simp only [blend, tileColor]
  split <;> decide

theorem size_cases (v : Nat) : numberSize v * 1000 / 1000 ∈ [5500, 4500, 3500, 3000] := by
  simp only [numberSize]
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- What a resting tile consists of. -/
theorem restingTile_eq (cell : Nat × Nat) (v : Nat) :
    ∃ under inner number, restingTile cell v = under ++ [inner, number] ∧
      (∀ x ∈ under, reach 1 x ∈ tileReaches cell) ∧ reach 1 inner ∈ tileReaches cell ∧
      (inner = .box .tile (columnLeft cell.2) (rowTop cell.1) 10700 10700 300 (tileColor v) ∨
        inner = .box .tile (columnLeft cell.2 + 100) (rowTop cell.1 + 100) 10500 10500 200 (tileColor v)) ∧
      ∃ size ∈ [5500, 4500, 3500, 3000], reach 1 number =
        reach 1 (.text .tile (columnLeft cell.2 + 5350) (rowTop cell.1 + 5350) size .middle ink []) := by
  refine ⟨_, _, _, rfl, ?_, ?_, ?_, numberSize v * 1000 / 1000, size_cases v, rfl⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · simp at hx
      · simp only [List.mem_singleton] at hx; subst hx; simp [tileReaches, reach]
    · split at hx
      · simp at hx
      · simp only [List.mem_singleton] at hx; subst hx
        simp [tileReaches, reach, tileSide]
  · by_cases h : edgePart v = 0 <;> simp [h, tileReaches, reach, tileSide]
  · by_cases h : edgePart v = 0 <;> simp [h, tileSide, blend_solid]

theorem restingTile_reach {cell : Nat × Nat} {v : Nat} {x : Shape} (h : x ∈ restingTile cell v) :
    reach 1 x ∈ tileReaches cell := by
  obtain ⟨under, inner, number, e, h₁, h₂, _, size, hs, h₄⟩ := restingTile_eq cell v
  rw [e] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl
  · exact h₁ x h
  · exact h₂
  · rw [h₄, tileReaches]
    exact List.mem_append_right _ (List.mem_map_of_mem hs)

theorem restingTile_paints {cell : Nat × Nat} (hc : cell ∈ allCells) (v : Nat) {p : Px} (hp : In (strip cell) p)
    (look : Look) (c : Rgba) : colour (paint look 1 (restingTile cell v)) p c = rgba (tileColor v) := by
  obtain ⟨under, inner, number, e, _, _, hi, size, hs, hn⟩ := restingTile_eq cell v
  obtain ⟨cover, coverRim, free⟩ := strips_are_free.1 cell hc
  rw [e, paint_append, paint_cons, paint_cons, paint_nil, shape_outside]
  · rcases hi with rfl | rfl
    · exact box_paints cover hp ..
    · exact box_paints coverRim hp ..
  · rw [hn]; exact not_in_of_apart (free size hs) hp

theorem mem_allCells {cell : Nat × Nat} (h : OnBoard cell) : cell ∈ allCells := by
  obtain ⟨r, c⟩ := cell
  obtain ⟨h₁, h₂⟩ := h
  simp only at h₁ h₂
  match r, c, h₁, h₂ with
  | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _ | 1, 3, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ | 2, 3, _, _ | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 3, _, _ =>
    decide

theorem tiles_paint (s : State) {t : Nat} (still : settled ≤ t) {cell : Nat × Nat} (on : OnBoard cell)
    (tile : cellAt s.board cell ≠ 0) {p : Px} (hp : In (strip cell) p) (look : Look) (c : Rgba) :
    colour (paint look 1 (tiles s t)) p c = rgba (tileColor (cellAt s.board cell)) := by
  have hc := mem_allCells on
  have order := strips_are_free.2
  obtain ⟨before, after, e⟩ := List.append_of_mem hc
  rw [e] at order
  have later := (List.pairwise_cons.1 (List.pairwise_append.1 order).2.1).1
  rw [tiles, e, List.flatMap_append, List.flatMap_cons, paint_append, paint_append]
  simp only [tile, still, ↓reduceIte]
  rw [restingTile_paints hc _ hp, paint_outside]
  intro x hx
  obtain ⟨other, ho, hx⟩ := List.mem_flatMap.1 hx
  split at hx
  · simp at hx
  · exact not_in_of_apart (later other ho _ (restingTile_reach hx)) hp

/-- The line about the saved game stays above all tiles. -/
theorem notice_is_apart : ∀ cell ∈ allCells, apart (strip cell)
    (reach 1 (.text .page 4000 18100 1300 .left ⟨0xa3, 0x3a, 0x2e⟩ [])) = true := by decide +kernel

/-- The colour of a tile, for the drawing commands. -/
theorem tile_colour (look : Look) (m : Model) (still : 600 ≤ m.now - m.app.since)
    (clear : m.now - m.app.since ≤ messageStart ∨ (m.app.game.over = false ∧ m.app.game.won = false))
    (closed : m.about = false) {cell : Nat × Nat} (on : OnBoard cell) (tile : cellAt m.app.game.board cell ≠ 0) {p : Px}
    (hp : In (strip cell) p) (before : Rgba) :
    colour (paint look 1 m.shapes) p before = rgba (tileColor (cellAt m.app.game.board cell)) := by
  have gain : gainShapes m.app.game (m.now - m.app.since) = [] := by simp [gainShapes, still]
  have message : messageShapes m.app.game (m.now - m.app.since) = [] := by
    rcases clear with h | ⟨h₁, h₂⟩
    · simp [messageShapes, h]
    · simp [messageShapes, h₁, h₂]
  rw [Model.shapes, closed, App.screen, draw, gain, message, List.append_nil, List.append_nil]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rw [paint_append, paint_append,
    tiles_paint _ (Nat.le_trans (by decide) still) on tile hp, paint_outside]
  intro x hx
  cases h : m.notice with
  | none => simp [h] at hx
  | some text =>
    simp only [h, Option.map_some, Option.toList_some, List.mem_singleton] at hx
    subst hx
    exact not_in_of_apart (notice_is_apart cell (mem_allCells on)) hp

/-! ### The whole window -/

theorem page_fills : boxFills wholeWindow 0 0 windowWidth windowHeight 0 = true := by decide +kernel

/-- The drawing commands cover the whole window. -/
theorem page_covers (look : Look) (m : Model) {p : Px} (hp : In wholeWindow p) (before other : Rgba) :
    colour (paint look 1 m.shapes) p before = colour (paint look 1 m.shapes) p other := by
  have e : ∃ rest, m.shapes = .box .page 0 0 windowWidth windowHeight 0 cream :: rest := ⟨_, rfl⟩
  obtain ⟨rest, e⟩ := e
  rw [e, paint_cons, paint_cons, box_paints page_fills hp, box_paints page_fills hp]

end Lean2048.Window
