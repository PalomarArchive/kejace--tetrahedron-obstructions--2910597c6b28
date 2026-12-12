module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLocal

/-!
# Five actual call charts determine the ordered Hirota path domain

Over a division ring, the four actual left input charts and the first actual
right input chart force the remaining three right input charts. The proof
uses ordered denominator identities, without a commutative polynomial chart.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingPathChartCriteria

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- The fourth left denominator detects the second right denominator by ordered multiplication. -/
theorem left_fourth_denominator (a b c e f : K)
    (hP : a + c ≠ 0) (hR : a + c + f ≠ 0) (hS : c + f ≠ 0) :
    (a + c + f) * ((a + c)⁻¹ * c * b +
      (a + c + f)⁻¹ * f * ((a + c)⁻¹ * a * b + e)) =
        (c + f) * (b + (c + f)⁻¹ * f * e) := by
  calc
    _ = (a + c + f) * (a + c)⁻¹ * c * b +
        f * ((a + c)⁻¹ * a * b + e) := by
      rw [mul_add]
      simp only [← mul_assoc, mul_inv_cancel₀ hR, one_mul]
    _ = (a + c) * (a + c)⁻¹ * c * b +
        f * ((a + c)⁻¹ * (a + c)) * b + f * e := by noncomm_ring
    _ = (c + f) * b + f * e := by
      rw [mul_inv_cancel₀ hP, inv_mul_cancel₀ hP]
      noncomm_ring
    _ = _ := by
      rw [mul_add]
      simp only [← mul_assoc, mul_inv_cancel₀ hS, one_mul]

/-- The fourth right denominator is controlled by the first two left denominators. -/
theorem right_fourth_denominator (a b c e f : K)
    (hP : a + c ≠ 0) (hR : a + c + f ≠ 0) (hS : c + f ≠ 0) :
    (a + c + f) * ((a + c + f)⁻¹ * a * (b + (c + f)⁻¹ * f * e) +
      (c + f)⁻¹ * c * e) = (a + c) * ((a + c)⁻¹ * a * b + e) := by
  calc
    _ = a * (b + (c + f)⁻¹ * f * e) +
        (a + c + f) * (c + f)⁻¹ * c * e := by
      rw [mul_add]
      simp only [← mul_assoc, mul_inv_cancel₀ hR, one_mul]
    _ = a * b + a * ((c + f)⁻¹ * (c + f)) * e +
        (c + f) * (c + f)⁻¹ * c * e := by noncomm_ring
    _ = a * b + (a + c) * e := by
      rw [inv_mul_cancel₀ hS, mul_inv_cancel₀ hS]
      noncomm_ring
    _ = _ := by
      rw [mul_add]
      simp only [← mul_assoc, mul_inv_cancel₀ hP, one_mul]

/-- Four actual left charts and the first actual right chart imply all eight actual charts. -/
theorem pathsDomain_of_left_and_first_right (s : State K)
    (hl : ∀ i, OriginalChart (leftInputs original s i))
    (hr : OriginalChart (rightInputs original s 0)) :
    PathsDomain original OriginalChart s := by
  let A := original (s 0, s 1, s 2)
  let B := original (A.1, s 3, s 4)
  let C := original (A.2.1, B.2.1, s 5)
  let D := original (s 2, s 4, s 5)
  let F := original (s 1, s 3, D.2.2)
  let G := original (s 0, F.2.1, D.2.1)
  have hA : OriginalChart (s 0, s 1, s 2) := hl 0
  have hB : OriginalChart (A.1, s 3, s 4) := by
    simpa [leftInputs, step₁₂₃, onTriple, readTriple, A] using hl 1
  have hC : OriginalChart (A.2.1, B.2.1, s 5) := by
    simpa [leftInputs, step₁₂₃, step₁₂₄, onTriple, readTriple, A, B] using hl 2
  have hE : OriginalChart (A.2.2, B.2.2, C.2.2) := by
    simpa [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, onTriple, readTriple, A, B, C]
      using hl 3
  have hD : OriginalChart (s 2, s 4, s 5) := hr
  have hP : s 0 + s 2 ≠ 0 := hA.2.2.2
  have hQ : A.1 + s 4 ≠ 0 := hB.2.2.2
  have hR : s 0 + s 2 + s 5 ≠ 0 := hC.2.2.2
  have hS : s 2 + s 5 ≠ 0 := hD.2.2.2
  have hV : s 1 + D.2.2 ≠ 0 := by
    intro hv
    have he := left_fourth_denominator (s 0) (s 1) (s 2) (s 4) (s 5) hP hR hS
    change (s 0 + s 2 + s 5) * (A.2.2 + C.2.2) =
      (s 2 + s 5) * (s 1 + D.2.2) at he
    rw [hv, mul_zero] at he
    exact (mul_ne_zero hR hE.2.2.2) he
  have hF : OriginalChart (s 1, s 3, D.2.2) :=
    ⟨hA.2.1, hB.2.1, (HirotaDivisionRingLocal.original_preserves _ hD).2.2.1, hV⟩
  have hG : OriginalChart (s 0, F.2.1, D.2.1) := by
    refine ⟨hA.1, hV, hS, ?_⟩
    simpa only [D, original, add_assoc] using hR
  have hX : G.1 + D.1 ≠ 0 := by
    intro hx
    have he : (s 0 + s 2 + s 5) * (G.1 + D.1) =
        (s 0 + s 2) * (A.1 + s 4) := by
      simpa only [G, F, D, A, original, add_assoc] using
        right_fourth_denominator (s 0) (s 1) (s 2) (s 4) (s 5) hP hR hS
    rw [hx, mul_zero] at he
    exact (mul_ne_zero hP hQ) he.symm
  have hJ : OriginalChart (G.1, F.1, D.1) :=
    ⟨(HirotaDivisionRingLocal.original_preserves _ hG).1,
      (HirotaDivisionRingLocal.original_preserves _ hF).1,
      (HirotaDivisionRingLocal.original_preserves _ hD).1, hX⟩
  intro i
  refine ⟨hl i, ?_⟩
  fin_cases i
  · exact hr
  · simpa [rightInputs, step₂₃₄, onTriple, readTriple, D] using hF
  · simpa [rightInputs, step₂₃₄, step₁₃₄, onTriple, readTriple, D, F] using hG
  · simpa [rightInputs, step₂₃₄, step₁₃₄, step₁₂₄, onTriple, readTriple, D, F, G] using hJ

/-- The eight-call domain is equivalent to these five actual call charts. -/
theorem pathsDomain_iff_left_and_first_right (s : State K) :
    PathsDomain original OriginalChart s ↔
      ((∀ i, OriginalChart (leftInputs original s i)) ∧
        OriginalChart (rightInputs original s 0)) :=
  ⟨fun h ↦ ⟨fun i ↦ (h i).1, (h 0).2⟩,
    fun h ↦ pathsDomain_of_left_and_first_right s h.1 h.2⟩

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingPathChartCriteria
