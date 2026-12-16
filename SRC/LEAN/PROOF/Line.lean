/- One line of four cells: the code's `slide` does what the rule says. The proofs go through all
ways in which the four cells can be empty or equal. -/
import SPEC.Rules

namespace Lean2048

set_option maxHeartbeats 4000000

/-- Split into the cases that matter for a line and compute. -/
macro "line_cases " a:ident b:ident c:ident d:ident : tactic => `(tactic| (
  by_cases ha : $a = 0 <;> by_cases hb : $b = 0 <;> by_cases hc : $c = 0 <;> by_cases hd : $d = 0 <;>
  by_cases hab : $a = $b <;> by_cases hbc : $b = $c <;> by_cases hcd : $c = $d <;>
  by_cases hac : $a = $c <;> by_cases had : $a = $d <;> by_cases hbd : $b = $d <;>
  simp_all [slideLine, slide, Sliding.next, lineRule, mergeRule, mergedTiles, tilesOf, hasPair]))

theorem slideLine_eq_rule (a b c d : Nat) : slideLine [a, b, c, d] = lineRule [a, b, c, d] := by
  line_cases a b c d

theorem slide_gained (a b c d : Nat) :
    (slide [a, b, c, d]).gained = (mergedTiles (tilesOf [a, b, c, d])).sum := by
  line_cases a b c d <;> omega

theorem slideLine_form (a b c d : Nat) : ∃ w x y z, slideLine [a, b, c, d] = [w, x, y, z] := by
  line_cases a b c d

theorem slideLine_sum (a b c d : Nat) : (slideLine [a, b, c, d]).sum = a + b + c + d := by
  line_cases a b c d <;> omega

/-- Every tile after the move was there before or is twice a tile that was there. -/
theorem slideLine_mem (a b c d : Nat) : ∀ v ∈ slideLine [a, b, c, d], v ≠ 0 →
    v ∈ [a, b, c, d] ∨ ∃ w ∈ mergedTiles (tilesOf [a, b, c, d]), v = w := by
  line_cases a b c d

/-- A merged tile is twice a tile of the line, and it is in the line after the move. -/
theorem mergedTiles_mem (a b c d : Nat) : ∀ v ∈ mergedTiles (tilesOf [a, b, c, d]),
    v ∈ slideLine [a, b, c, d] ∧ ∃ w ∈ [a, b, c, d], w ≠ 0 ∧ v = w + w := by
  line_cases a b c d

/-- A tile either stays in the line or is merged into a tile twice as high. -/
theorem slideLine_keeps (a b c d : Nat) : ∀ v ∈ [a, b, c, d], v ≠ 0 →
    v ∈ slideLine [a, b, c, d] ∨ v + v ∈ slideLine [a, b, c, d] := by
  line_cases a b c d

/-- A line that can slide neither way is empty, or it is full and has no two equal neighbours. -/
theorem slideLine_stuck (a b c d : Nat) :
    (slideLine [a, b, c, d] = [a, b, c, d] ∧ slideLine [d, c, b, a] = [d, c, b, a]) ↔
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ hasPair [a, b, c, d] = false) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
  by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hcd : c = d <;>
  (try have hab' := Ne.symm hab) <;> (try have hbc' := Ne.symm hbc) <;>
  (try have hcd' := Ne.symm hcd) <;>
  by_cases hac : a = c <;> by_cases hbd : b = d <;> by_cases had : a = d <;>
  (try have hac' := Ne.symm hac) <;> (try have hbd' := Ne.symm hbd) <;> (try have had' := Ne.symm had) <;>
  simp_all [slideLine, slide, Sliding.next, hasPair]

/-- If the rule changes a line, the line has an empty cell afterwards. -/
theorem lineRule_zero (a b c d : Nat) (h : lineRule [a, b, c, d] ≠ [a, b, c, d]) :
    0 ∈ lineRule [a, b, c, d] := by
  revert h
  line_cases a b c d

/-- The places where the tiles of a line stop: each is one of the four cells. -/
theorem stops_small (a b c d : Nat) : (slide [a, b, c, d]).stops.length = 4 ∧
    ∀ k ∈ (slide [a, b, c, d]).stops, k < 4 := by
  line_cases a b c d

theorem stops_form (a b c d : Nat) : ∃ p q r s, (slide [a, b, c, d]).stops.reverse = [p, q, r, s] ∧
    p < 4 ∧ q < 4 ∧ r < 4 ∧ s < 4 := by
  obtain ⟨hl, hs⟩ := stops_small a b c d
  match h : (slide [a, b, c, d]).stops, hl with
  | [s, r, q, p], _ =>
    rw [h] at hs
    exact ⟨p, q, r, s, rfl, hs p (by simp), hs q (by simp), hs r (by simp), hs s (by simp)⟩

/-- The number in each cell after the move is the sum of the tiles that stop there. -/
theorem stops_sum (a b c d p q r s : Nat)
    (h : (slide [a, b, c, d]).stops.reverse = [p, q, r, s]) :
    slideLine [a, b, c, d] =
      [0, 1, 2, 3].map fun k => (if p = k then a else 0) + (if q = k then b else 0) +
        (if r = k then c else 0) + (if s = k then d else 0) := by
  line_cases a b c d <;> (obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp) <;> omega

end Lean2048
