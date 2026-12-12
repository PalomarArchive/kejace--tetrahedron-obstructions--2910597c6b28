module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLocal
public import IntegrableSystems.Simplex.TrackT.FirstCompanionEntwining

/-!
# Exact first and third Hirota partial graphs over a division ring

This completes both directions of the literal source companion graph relations
from Kassotakis, arXiv:2410.06888, §4. All maps and triple charts are the existing
DivisionRing definitions. Ordered inverse formulas remain distinct; no simplex
or total-map identity is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingGraphs

open RefactorizationPrinciple HirotaCompanionCharts FirstCompanionEntwining

variable {K : Type*} [DivisionRing K]

/-- The ordered difference version of the parallel-sum identity. -/
theorem parallel_difference (y z : K) (h : y - z ≠ 0) :
    y * (y - z)⁻¹ * z = z * (y - z)⁻¹ * y := by
  have hs : y + -z ≠ 0 := by simpa only [sub_eq_add_neg] using h
  simpa only [sub_eq_add_neg, mul_neg, neg_mul, neg_inj] using
    HirotaDivisionRingLocal.parallel_sum y (-z) hs

/-- The reverse original denominator for a third-companion output is its middle output. -/
theorem third_reverse_sum (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    q.1 + (third q).2.2 = (third q).2.1 := by
  change q.1 + q.1 * q.2.2 * (q.2.1 - q.2.2)⁻¹ =
    q.1 * q.2.1 * (q.2.1 - q.2.2)⁻¹
  have he : q.2.1 = (q.2.1 - q.2.2) + q.2.2 := by abel
  calc
    _ = q.1 * ((q.2.1 - q.2.2) + q.2.2) * (q.2.1 - q.2.2)⁻¹ := by
      simp only [mul_add, add_mul, mul_assoc, mul_inv_cancel₀ h, mul_one]
    _ = _ := congrArg (fun t ↦ q.1 * t * (q.2.1 - q.2.2)⁻¹) he.symm

/-- The middle output times the first output recovers the ordered first-middle input product. -/
theorem third_right_product (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    (third q).2.1 * (third q).1 = q.1 * q.2.1 := by
  dsimp [third]
  simp only [mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The ordered cross relation needed to recover the third original input. -/
theorem third_cross_product (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    (third q).2.1 * q.2.2 = (third q).2.2 * q.2.1 := by
  simpa only [third, mul_assoc] using
    congrArg (fun t ↦ q.1 * t) (parallel_difference q.2.1 q.2.2 h)

/-- The third companion's reverse chart denominator is the first input. -/
theorem third_difference (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    (third q).2.1 - (third q).2.2 = q.1 := by
  change q.1 * q.2.1 * (q.2.1 - q.2.2)⁻¹ -
    q.1 * q.2.2 * (q.2.1 - q.2.2)⁻¹ = q.1
  calc
    _ = q.1 * (q.2.1 - q.2.2) * (q.2.1 - q.2.2)⁻¹ := by noncomm_ring
    _ = q.1 := by rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

/-- The literal third companion preserves its chosen nonzero chart over a division ring. -/
theorem third_preserves (q : Triple K) (h : ThirdChart q) : ThirdChart (third q) := by
  rcases h with ⟨hx, hy, hz, hd⟩
  exact ⟨hd, mul_ne_zero (mul_ne_zero hx hy) (inv_ne_zero hd),
    mul_ne_zero (mul_ne_zero hx hz) (inv_ne_zero hd),
    by rw [third_difference q hd]; exact hx⟩

/-- A regular third-companion input reconstructs the original partial graph. -/
theorem original_recovery (q : Triple K) (h : ThirdChart q) :
    OriginalGraph (q.1, q.2.1, (third q).2.2)
      ((third q).1, (third q).2.1, q.2.2) := by
  have ho := third_preserves q h
  have hv := third_reverse_sum q h.2.2.2
  refine ⟨⟨h.1, h.2.1, ho.2.2.1, hv ▸ ho.2.1⟩, ?_⟩
  apply Prod.ext
  · change (q.1 + (third q).2.2)⁻¹ * q.1 * q.2.1 = (third q).1
    rw [hv, mul_assoc, ← third_right_product q h.2.2.2, ← mul_assoc,
      inv_mul_cancel₀ ho.2.1, one_mul]
  · apply Prod.ext
    · exact hv
    · change (q.1 + (third q).2.2)⁻¹ * (third q).2.2 * q.2.1 = q.2.2
      rw [hv, mul_assoc, ← third_cross_product q h.2.2.2, ← mul_assoc,
        inv_mul_cancel₀ ho.2.1, one_mul]

/-- The exact third partial graph equivalence, including domain clauses on both sides. -/
theorem third_graph_iff (x y z u v w : K) :
    OriginalGraph (x, y, z) (u, v, w) ↔ ThirdGraph (x, y, w) (u, v, z) := by
  constructor
  · rintro ⟨h, he⟩
    have hr := HirotaDivisionRingLocal.third_recovery (x, y, z) h
    rw [he] at hr
    exact hr
  · rintro ⟨h, he⟩
    have hr := original_recovery (x, y, w) h
    rw [he] at hr
    exact hr

/-- New DivisionRing reflection proof: the original map is fixed by local reversal. -/
theorem reflect_original : reflect (original (K := K)) = original := by
  funext q
  rcases q with ⟨x, y, z⟩
  simp [reflect, reverseTriple, original, add_comm]

/-- Literal factor order makes the reflected third map exactly the first companion. -/
theorem reflect_third : reflect (third (K := K)) = first := rfl

/-- Literal reversal exchanges the first companion back with the third. -/
theorem reflect_first : reflect (first (K := K)) = third := rfl

/-- Original-chart membership is invariant under reversal over a division ring. -/
theorem originalChart_reverse (q : Triple K) :
    OriginalChart (reverseTriple q) ↔ OriginalChart q := by
  change (q.2.2 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.1 ≠ 0 ∧ q.2.2 + q.1 ≠ 0) ↔ _
  rw [add_comm q.2.2 q.1]
  constructor <;> rintro ⟨hx, hy, hz, hd⟩ <;> exact ⟨hz, hy, hx, hd⟩

/-- Reversal exchanges the third and first chart predicates with no product reordering. -/
theorem thirdChart_reverse (q : Triple K) :
    ThirdChart (reverseTriple q) ↔ FirstChart q := by
  constructor <;> rintro ⟨hx, hy, hz, hd⟩ <;> exact ⟨hz, hy, hx, hd⟩

/-- The exact first partial graph equivalence follows by literal coordinate reversal. -/
theorem first_graph_iff (x y z u v w : K) :
    OriginalGraph (x, y, z) (u, v, w) ↔ FirstGraph (u, y, z) (x, v, w) := by
  have hr := third_graph_iff z y x w v u
  simpa [OriginalGraph, ThirdGraph, FirstGraph, OriginalChart, ThirdChart, FirstChart,
    original, third, first, Prod.mk.injEq, add_comm, and_comm, and_left_comm, and_assoc] using hr

/-- Literal reversal also proves preservation of the first-companion chart. -/
theorem first_preserves (q : Triple K) (h : FirstChart q) : FirstChart (first q) :=
  (thirdChart_reverse (first q)).mp
    (third_preserves (reverseTriple q) ((thirdChart_reverse q).mpr h))

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingGraphs
