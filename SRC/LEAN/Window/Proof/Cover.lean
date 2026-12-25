/-
A test for "this filled outline covers these pixels completely", with its proof. Used for the rounded boxes of the
tiles: a finite computation then settles all pixels of a block at once.
-/
import Window.Paint
import LeanGtk.Graphics.Bounds

namespace Lean2048.Window

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Coverage

/-- The edge does not meet the pixel rows of the block, or it goes straight down past all of them, left or right of the
block. -/
def clears (r : IRect) (e : Edge) : Bool :=
  e.y1 ≤ r.y0 * 256 || r.y1 * 256 ≤ e.y0 ||
    (e.y0 ≤ r.y0 * 256 && r.y1 * 256 ≤ e.y1 && e.x0 == e.x1 && (e.x0 ≤ r.x0 * 256 || r.x1 * 256 ≤ e.x0))

/-- The edge goes down past all rows of the block, on its left. -/
def onLeft (r : IRect) (e : Edge) : Bool :=
  e.y0 ≤ r.y0 * 256 && r.y1 * 256 ≤ e.y1 && e.x0 ≤ r.x0 * 256

/-- The same on its right. -/
def onRight (r : IRect) (e : Edge) : Bool :=
  e.y0 ≤ r.y0 * 256 && r.y1 * 256 ≤ e.y1 && e.x0 == e.x1 && r.x1 * 256 ≤ e.x0

/-- The outline covers every pixel of the block completely. -/
def fills (r : IRect) (es : Array Edge) : Bool :=
  es.toList.all (clears r) && ((es.toList.filter (onLeft r)).map (·.wind)).sum != 0 && es.toList.any (onRight r)

theorem windAt_cleared {r : IRect} {e : Edge} (h : clears r e = true) {ys u : Int} (hy : r.y0 * 256 ≤ ys)
    (hy' : ys < r.y1 * 256) (hu : r.x0 * 256 ≤ u) (hu' : u < r.x1 * 256) :
    windAt e ys u = if onLeft r e then e.wind else 0 := by
  simp only [clears, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [windAt, crosses, onLeft, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with (h | h) | ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hx : e.xAt ys = e.x0 := by simp [Edge.xAt, h₃]
    rw [hx]
    rcases h₄ with h₄ | h₄
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem winding_cleared {r : IRect} {es : List Edge} (h : es.all (clears r) = true) {ys u : Int}
    (hy : r.y0 * 256 ≤ ys) (hy' : ys < r.y1 * 256) (hu : r.x0 * 256 ≤ u) (hu' : u < r.x1 * 256) :
    (es.map fun e => windAt e ys u).sum = ((es.filter (onLeft r)).map (·.wind)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.sum_cons, ih h.2, windAt_cleared h.1 hy hy' hu hu', List.filter_cons]
    split <;> simp

theorem inside_of_fills {r : IRect} {es : Array Edge} (h : fills r es = true) {ys u : Int}
    (hy : r.y0 * 256 ≤ ys) (hy' : ys < r.y1 * 256) (hu : r.x0 * 256 ≤ u) (hu' : u < r.x1 * 256) :
    insideAt .nonzero es ys u = true := by
  simp only [fills, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at h
  obtain ⟨⟨all, left⟩, e, he, right⟩ := h
  simp only [insideAt, Bool.and_eq_true]
  constructor
  · simp only [inside, bne_iff_ne, ne_eq, winding]
    rw [winding_cleared all hy hy' hu hu']
    exact left
  · simp only [onRight, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at right
    simp only [hasRight, List.any_eq_true, Bool.and_eq_true, crosses, decide_eq_true_eq]
    have hx : e.xAt ys = e.x0 := by simp [Edge.xAt, right.1.2]
    exact ⟨e, he, by omega, by rw [hx]; omega⟩

/-- Every pixel of the block has full coverage. -/
theorem coverage_of_fills {r : IRect} {es : Array Edge} (h : fills r es = true) {p : Px}
    (hp : r.contains ⟨p.1, p.2⟩) (cfg : Config) : DisplayList.coverage cfg es .nonzero p = 255 := by
  simp only [GRect.contains] at hp
  have hbox : (DisplayList.pixelBox p).contains ⟨p.1, p.2⟩ := by
    simp [DisplayList.pixelBox, GRect.contains]; omega
  have line : ∀ j, j < cfg.samples → lineLen es .nonzero (sampleY cfg.samples p.2 j) p.1 = 256 := by
    intro j hj
    have hs := sampleY_bounds cfg.samples p.2 j hj
    have sub : (subUnit : Int) = 256 := rfl
    rw [lineLen, natSum_congr (g := fun _ => 1), natSum_const]
    intro k hk
    rw [ite_eq_left]
    apply inside_of_fills h <;> simp only [sub] at * <;> omega
  have all : area es .nonzero cfg p.1 p.2 = 256 * cfg.samples := by
    rw [area, natSum_congr (g := fun _ => 256) line, natSum_const, Nat.mul_comm]
  rw [DisplayList.coverage, spec, ite_eq_left hbox, all]
  exact covByte_full _ cfg.one_le_samples

/-- A rounded box in one solid colour gives its colour to every pixel of the block, whatever was there before. -/
theorem box_colour {r : Rect} {radius : Len} {block : IRect} {ink : Rgba} (solid : ink.a = 255) (full : ¬ r.IsEmpty)
    (h : fills block (DisplayList.edges {} Aff.id (Path.ofRoundedRect r radius)) = true) {p : Px}
    (hp : block.contains ⟨p.1, p.2⟩) (below : Rgba) :
    DisplayList.denote (.roundedRect r radius (.solid ink)) p below = ink := by
  simp only [DisplayList.denote, DisplayList.eval, full, ↓reduceIte, DisplayList.draw, DisplayList.samplePaint,
    coverage_of_fills h hp, Rgba.premulChan_opaque, Rgba.modulate_full, over₈_opaque ink _ solid]

theorem rgba_solid (c : Color) : (rgba c).a = 255 := by
  simp [rgba, Rgba.ofRgb]

end Lean2048.Window
