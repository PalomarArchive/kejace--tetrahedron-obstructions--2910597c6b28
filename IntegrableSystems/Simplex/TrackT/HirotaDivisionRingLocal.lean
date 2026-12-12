module

public import IntegrableSystems.Simplex.TrackT.HirotaCompanionCharts
public import Mathlib.Tactic.NoncommRing

/-!
# Ordered local Hirota third-companion recovery over a division ring

Kassotakis, arXiv:2410.06888, §4 `hirotaq` and the following companion
display are used with their literal multiplication order. The existing
DivisionRing formulas and chart predicates are reused. No commutativity
of the inputs is assumed, and no inverse formula is identified with its
original map. This file proves only the stated local forward recovery.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLocal

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- An ordered identity following from the invertibility of the sum, without `x*z=z*x`. -/
theorem parallel_sum (x z : K) (h : x + z ≠ 0) :
    x * (x + z)⁻¹ * z = z * (x + z)⁻¹ * x := by
  have hz : z = (x + z) - x := by abel
  calc
    x * (x + z)⁻¹ * z = x * (x + z)⁻¹ * ((x + z) - x) :=
      congrArg (fun t ↦ x * (x + z)⁻¹ * t) hz
    _ = x - x * (x + z)⁻¹ * x := by
      simp only [mul_sub, mul_assoc, inv_mul_cancel₀ h, mul_one]
    _ = ((x + z) - x) * (x + z)⁻¹ * x := by
      simp only [sub_mul, mul_inv_cancel₀ h, one_mul]
    _ = z * (x + z)⁻¹ * x :=
      congrArg (fun t ↦ t * (x + z)⁻¹ * x) hz.symm

/-- The original ordered outputs sum to the original middle coordinate. -/
theorem original_sum (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    (original q).1 + (original q).2.2 = q.2.1 := by
  change (q.1 + q.2.2)⁻¹ * q.1 * q.2.1 +
    (q.1 + q.2.2)⁻¹ * q.2.2 * q.2.1 = q.2.1
  calc
    _ = (q.1 + q.2.2)⁻¹ * (q.1 + q.2.2) * q.2.1 := by noncomm_ring
    _ = q.2.1 := by rw [inv_mul_cancel₀ h, one_mul]

/-- Multiplying the first output on the left by the sum recovers the ordered input product. -/
theorem original_left_product (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    (q.1 + q.2.2) * (original q).1 = q.1 * q.2.1 := by
  dsimp [original]
  simp only [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The parallel-sum identity gives the ordered cross-product relation. -/
theorem original_cross_product (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    q.1 * (original q).2.2 = q.2.2 * (original q).1 := by
  simpa only [original, mul_assoc] using
    congrArg (fun t ↦ t * q.2.1) (parallel_sum q.1 q.2.2 h)

/-- The original division-ring map preserves its explicit nonzero triple chart. -/
theorem original_preserves (q : Triple K) (h : OriginalChart q) :
    OriginalChart (original q) := by
  rcases h with ⟨hx, hy, hz, hs⟩
  exact ⟨mul_ne_zero (mul_ne_zero (inv_ne_zero hs) hx) hy, hs,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hs) hz) hy,
    by rw [original_sum q hs]; exact hy⟩

/-- The literal third companion recovers the third input on the original division-ring chart.
The target partial graph includes the companion's actual nonzero denominator condition. -/
theorem third_recovery (q : Triple K) (h : OriginalChart q) :
    ThirdGraph (q.1, q.2.1, (original q).2.2)
      ((original q).1, (original q).2.1, q.2.2) := by
  have ho := original_preserves q h
  have hg : q.2.1 - (original q).2.2 = (original q).1 := by
    rw [← original_sum q h.2.2.2]
    exact add_sub_cancel_right _ _
  refine ⟨⟨h.1, h.2.1, ho.2.2.1, hg ▸ ho.1⟩, ?_⟩
  apply Prod.ext
  · exact hg
  · apply Prod.ext
    · change q.1 * q.2.1 * (q.2.1 - (original q).2.2)⁻¹ = (original q).2.1
      rw [hg, ← original_left_product q h.2.2.2, mul_assoc,
        mul_inv_cancel₀ ho.1, mul_one]
      rfl
    · change q.1 * (original q).2.2 * (q.2.1 - (original q).2.2)⁻¹ = q.2.2
      rw [hg, original_cross_product q h.2.2.2, mul_assoc,
        mul_inv_cancel₀ ho.1, mul_one]

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLocal
