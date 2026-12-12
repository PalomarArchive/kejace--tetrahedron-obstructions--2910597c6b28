module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingGraphs

/-!
# Ordered Hirota inverse pairs on division-ring charts

The six literal formulas are those of Kassotakis, arXiv:2410.06888, §4.
This proves the displayed inverse maps preserve their explicit charts and
undo their corresponding maps in both orders. Exact inverse partial graph
equivalences retain the domain clauses. No map is identified with its inverse.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverses

open RefactorizationPrinciple HirotaCompanionCharts FirstCompanionEntwining

variable {K : Type*} [DivisionRing K]

/-- The literal original inverse has reverse denominator equal to the middle input. -/
theorem originalInverse_sum (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    (originalInverse q).1 + (originalInverse q).2.2 = q.2.1 := by
  change q.2.1 * q.1 * (q.1 + q.2.2)⁻¹ +
    q.2.1 * q.2.2 * (q.1 + q.2.2)⁻¹ = q.2.1
  calc
    _ = q.2.1 * (q.1 + q.2.2) * (q.1 + q.2.2)⁻¹ := by noncomm_ring
    _ = q.2.1 := by rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

/-- The literal original inverse preserves the original nonzero chart. -/
theorem originalInverse_preserves (q : Triple K) (h : OriginalChart q) :
    OriginalChart (originalInverse q) := by
  rcases h with ⟨hx, hy, hz, hs⟩
  exact ⟨mul_ne_zero (mul_ne_zero hy hx) (inv_ne_zero hs), hs,
    mul_ne_zero (mul_ne_zero hy hz) (inv_ne_zero hs),
    by rw [originalInverse_sum q hs]; exact hy⟩

private theorem original_last_product (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    (q.1 + q.2.2) * (original q).2.2 = q.2.2 * q.2.1 := by
  dsimp [original]
  simp only [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The displayed ordered inverse undoes the original map on the original chart. -/
theorem original_inverse_left (q : Triple K) (h : OriginalChart q) :
    originalInverse (original q) = q := by
  have hs := HirotaDivisionRingLocal.original_sum q h.2.2.2
  apply Prod.ext
  · change (q.1 + q.2.2) * (original q).1 *
      ((original q).1 + (original q).2.2)⁻¹ = q.1
    rw [hs, HirotaDivisionRingLocal.original_left_product q h.2.2.2,
      mul_assoc, mul_inv_cancel₀ h.2.1, mul_one]
  · apply Prod.ext
    · exact hs
    · change (q.1 + q.2.2) * (original q).2.2 *
        ((original q).1 + (original q).2.2)⁻¹ = q.2.2
      rw [hs, original_last_product q h.2.2.2,
        mul_assoc, mul_inv_cancel₀ h.2.1, mul_one]

/-- The original map undoes its displayed ordered inverse on the same chart. -/
theorem original_inverse_right (q : Triple K) (h : OriginalChart q) :
    original (originalInverse q) = q := by
  have hs := originalInverse_sum q h.2.2.2
  apply Prod.ext
  · change ((originalInverse q).1 + (originalInverse q).2.2)⁻¹ *
      (q.2.1 * q.1 * (q.1 + q.2.2)⁻¹) * (q.1 + q.2.2) = q.1
    rw [hs]
    simp only [mul_assoc, inv_mul_cancel_left₀ h.2.1,
      inv_mul_cancel₀ h.2.2.2, mul_one]
  · apply Prod.ext
    · exact hs
    · change ((originalInverse q).1 + (originalInverse q).2.2)⁻¹ *
        (q.2.1 * q.2.2 * (q.1 + q.2.2)⁻¹) * (q.1 + q.2.2) = q.2.2
      rw [hs]
      simp only [mul_assoc, inv_mul_cancel_left₀ h.2.1,
        inv_mul_cancel₀ h.2.2.2, mul_one]

/-- The literal third inverse has reverse chart denominator equal to the first input. -/
theorem thirdInverse_difference (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    (thirdInverse q).2.1 - (thirdInverse q).2.2 = q.1 := by
  change (q.2.1 - q.2.2)⁻¹ * q.2.1 * q.1 -
    (q.2.1 - q.2.2)⁻¹ * q.2.2 * q.1 = q.1
  calc
    _ = (q.2.1 - q.2.2)⁻¹ * (q.2.1 - q.2.2) * q.1 := by noncomm_ring
    _ = q.1 := by rw [inv_mul_cancel₀ h, one_mul]

/-- The literal third inverse preserves the third-companion nonzero chart. -/
theorem thirdInverse_preserves (q : Triple K) (h : ThirdChart q) :
    ThirdChart (thirdInverse q) := by
  rcases h with ⟨hx, hy, hz, hd⟩
  exact ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero hd) hy) hx,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hd) hz) hx,
    by rw [thirdInverse_difference q hd]; exact hx⟩

private theorem third_last_product (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    (third q).2.2 * (third q).1 = q.1 * q.2.2 := by
  dsimp [third]
  simp only [mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The displayed ordered third inverse undoes the third companion on its chart. -/
theorem third_inverse_left (q : Triple K) (h : ThirdChart q) :
    thirdInverse (third q) = q := by
  have hd := HirotaDivisionRingGraphs.third_difference q h.2.2.2
  apply Prod.ext
  · exact hd
  · apply Prod.ext
    · change ((third q).2.1 - (third q).2.2)⁻¹ * (third q).2.1 * (third q).1 = q.2.1
      rw [hd, mul_assoc, HirotaDivisionRingGraphs.third_right_product q h.2.2.2,
        inv_mul_cancel_left₀ h.1]
    · change ((third q).2.1 - (third q).2.2)⁻¹ * (third q).2.2 * (third q).1 = q.2.2
      rw [hd, mul_assoc, third_last_product q h.2.2.2, inv_mul_cancel_left₀ h.1]

/-- The third companion undoes its displayed ordered inverse on the same chart. -/
theorem third_inverse_right (q : Triple K) (h : ThirdChart q) :
    third (thirdInverse q) = q := by
  have hd := thirdInverse_difference q h.2.2.2
  apply Prod.ext
  · exact hd
  · apply Prod.ext
    · change (q.2.1 - q.2.2) * ((q.2.1 - q.2.2)⁻¹ * q.2.1 * q.1) *
        ((thirdInverse q).2.1 - (thirdInverse q).2.2)⁻¹ = q.2.1
      rw [hd]
      simp only [mul_assoc, mul_inv_cancel_left₀ h.2.2.2,
        mul_inv_cancel₀ h.1, mul_one]
    · change (q.2.1 - q.2.2) * ((q.2.1 - q.2.2)⁻¹ * q.2.2 * q.1) *
        ((thirdInverse q).2.1 - (thirdInverse q).2.2)⁻¹ = q.2.2
      rw [hd]
      simp only [mul_assoc, mul_inv_cancel_left₀ h.2.2.2,
        mul_inv_cancel₀ h.1, mul_one]

/-- Fresh ordered reflection identity for the displayed inverse companions. -/
theorem reflect_thirdInverse : reflect (thirdInverse (K := K)) = firstInverse := rfl

/-- The reverse ordered reflection identity for the displayed inverse companions. -/
theorem reflect_firstInverse : reflect (firstInverse (K := K)) = thirdInverse := rfl

/-- The literal first inverse preserves its chart by ordered coordinate reflection. -/
theorem firstInverse_preserves (q : Triple K) (h : FirstChart q) :
    FirstChart (firstInverse q) :=
  (HirotaDivisionRingGraphs.thirdChart_reverse (firstInverse q)).mp
    (thirdInverse_preserves (reverseTriple q)
      ((HirotaDivisionRingGraphs.thirdChart_reverse q).mpr h))

/-- The literal first inverse undoes the first companion on its chart. -/
theorem first_inverse_left (q : Triple K) (h : FirstChart q) :
    firstInverse (first q) = q := by
  have ht := third_inverse_left (reverseTriple q)
    ((HirotaDivisionRingGraphs.thirdChart_reverse q).mpr h)
  exact congrArg reverseTriple ht

/-- The first companion undoes its literal inverse on the same chart. -/
theorem first_inverse_right (q : Triple K) (h : FirstChart q) :
    first (firstInverse q) = q := by
  have ht := third_inverse_right (reverseTriple q)
    ((HirotaDivisionRingGraphs.thirdChart_reverse q).mpr h)
  exact congrArg reverseTriple ht

/-- Exact original inverse partial graph equivalence, retaining both domain clauses. -/
theorem original_graph_inverse (q o : Triple K) :
    OriginalGraph q o ↔ OriginalChart o ∧ originalInverse o = q := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨HirotaDivisionRingLocal.original_preserves q h, original_inverse_left q h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨originalInverse_preserves o h, original_inverse_right o h⟩

/-- Exact third inverse partial graph equivalence, retaining both domain clauses. -/
theorem third_graph_inverse (q o : Triple K) :
    ThirdGraph q o ↔ ThirdChart o ∧ thirdInverse o = q := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨HirotaDivisionRingGraphs.third_preserves q h, third_inverse_left q h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨thirdInverse_preserves o h, third_inverse_right o h⟩

/-- Exact first inverse partial graph equivalence, retaining both domain clauses. -/
theorem first_graph_inverse (q o : Triple K) :
    FirstGraph q o ↔ FirstChart o ∧ firstInverse o = q := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨HirotaDivisionRingGraphs.first_preserves q h, first_inverse_left q h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨firstInverse_preserves o h, first_inverse_right o h⟩

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverses
