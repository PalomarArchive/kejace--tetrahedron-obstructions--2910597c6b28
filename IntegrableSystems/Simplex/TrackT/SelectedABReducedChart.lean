module

public import IntegrableSystems.Simplex.TrackT.SelectedABSupplementedUnique

/-!
# A smaller supplemented A/B uniqueness chart and its boundary controls

Retain `ABRegular`, `det Y ≠ 0`, `x₁*y₁ ≠ 0`, and `z₅ ≠ 0`.
The other coordinate nonzero assumptions of `ABUniqueChart` are unnecessary.
The fourth input remains unrestricted, including its fifth coordinate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedABReducedChart

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected
open ABPlaneRefactorization SelectedABSupplementedUnique

variable {K : Type*} [Field K]

/-- The explicit reduced input chart for both supplemented graph identities. -/
def ReducedChart (x y z : Fin 5 → K) : Prop :=
  ABRegular x y z ∧ abDet y ≠ 0 ∧ x 0 * y 0 ≠ 0 ∧ z 4 ≠ 0

/-- Every input in the old chart satisfies the reduced chart. -/
theorem oldChart_implies_reduced (x y z : Fin 5 → K) (h : ABUniqueChart x y z) :
    ReducedChart x y z :=
  ⟨h.1, h.2.1, mul_ne_zero (h.2.2.1 0) (h.2.2.2.1 0), h.2.2.2.2 4⟩

omit [Field K] in
private theorem eq_of_block_scalar (x y : Fin 5 → K)
    (hb : block x = block y) (hs : x 4 = y 4) : x = y := by
  funext i
  fin_cases i
  · exact congrFun hb 0
  · exact congrFun hb 1
  · exact congrFun hb 2
  · exact congrFun hb 3
  · exact hs

private theorem recover_first_three (x y z u v w : Fin 5 → K) (s : K)
    (h : ReducedChart x y z) (hc : CoreA x y z u v w)
    (hu0 : u 0 = x 0 * y 0) (hu4 : u 4 = x 4) (hv4 : v 4 = y 4) (hw4 : w 4 = s)
    (hdu : u 4 * abDet u = x 4 * abDet x)
    (hdv : v 4 * abDet v = y 4 * abDet y) :
    u = abU x y z ∧ v = abV x y z ∧ w = abW x y z s := by
  have hdu' : abDet u = abDet x := by
    apply mul_left_cancel₀ h.1.2.2.2.1
    simpa only [hu4] using hdu
  have hdv' : abDet v = abDet y := by
    apply mul_left_cancel₀ h.1.2.2.2.2
    simpa only [hv4] using hdv
  obtain ⟨hbu, hbv, hbw⟩ := normalized_core_unique x y z u v w s
    h.1 h.2.1 h.2.2.1 hc hu0 hdu' hdv'
  exact ⟨eq_of_block_scalar u _ hbu hu4, eq_of_block_scalar v _ hbv hv4,
    eq_of_block_scalar w _ hbw hw4⟩

/-- A's supplemented local problem is its literal graph on the reduced chart. -/
theorem selectedA_unique (x y z t : Fin 5 → K) (h : ReducedChart x y z)
    (u v w r : Fin 5 → K) :
    LocalEquation shapeA x y z t u v w r ∧ ASupplement x y z u v w ↔
      (u, v, w, r) = selectedA (x, y, z, t) := by
  constructor
  · rintro ⟨hl, hu0, hu4, hv4, hw4, hdu, hdv⟩
    obtain ⟨hc, hr⟩ := (shapeA_normalized_iff x y z t u v w r
      h.1.2.2.2.1 h.1.2.2.2.2 h.2.2.2 hu4 hv4 hw4).1 hl
    obtain ⟨hu, hv, hw⟩ := recover_first_three x y z u v w (z 4) h hc
      hu0 hu4 hv4 hw4 hdu hdv
    exact Prod.ext hu (Prod.ext hv (Prod.ext hw hr))
  · intro he
    have hl := selectedA_local x y z t h.1
    have hs := selectedA_supplement x y z h.1
    cases he
    exact ⟨hl, hs⟩

/-- B has the same reduced uniqueness chart, with no condition on the fourth input. -/
theorem selectedB_unique (x y z t : Fin 5 → K) (h : ReducedChart x y z)
    (u v w r : Fin 5 → K) :
    LocalEquation shapeB x y z t u v w r ∧ BSupplement x y z t u v w r ↔
      (u, v, w, r) = selectedB (x, y, z, t) := by
  constructor
  · rintro ⟨hl, hu0, hu4, hv4, hw4, hdu, hdv⟩
    obtain ⟨hc, hr⟩ := (shapeB_normalized_iff x y z t u v w r
      h.1.2.2.2.1 h.1.2.2.2.2 hu4 hv4).1 hl
    have hw4' : w 4 = y 4 * t 4 := by
      rw [hr] at hw4
      change w 4 * (z 4 / y 4) = z 4 * t 4 at hw4
      apply mul_right_cancel₀ (div_ne_zero h.2.2.2 h.1.2.2.2.2)
      calc
        w 4 * (z 4 / y 4) = z 4 * t 4 := hw4
        _ = (y 4 * t 4) * (z 4 / y 4) := by field_simp [h.1.2.2.2.2]
    obtain ⟨hu, hv, hw⟩ := recover_first_three x y z u v w (y 4 * t 4) h hc
      hu0 hu4 hv4 hw4' hdu hdv
    exact Prod.ext hu (Prod.ext hv (Prod.ext hw hr))
  · intro he
    have hl := selectedB_local x y z t h.1
    have hs := selectedB_supplement x y z t h.1
    cases he
    exact ⟨hl, hs⟩

/-- The rational identity block with scalar one. -/
def identityFactor : Fin 5 → ℚ := ![1, 0, 0, 1, 1]

/-- A rational singular middle block with all entries one. -/
def singularMiddle : Fin 5 → ℚ := ![1, 1, 1, 1, 1]

/-- A second output in the singular-middle supplemented fibre. -/
def singularCandidate : Quadruple (Fin 5 → ℚ) :=
  (identityFactor, ![1, 2, 1, 2, 1], ![1, 0, 0, 1 / 2, 1], identityFactor)

/-- A supplemented A solution distinct from the displayed selected output. -/
def AAlternative (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K)) : Prop :=
  LocalEquation shapeA x y z t o.1 o.2.1 o.2.2.1 o.2.2.2 ∧
    ASupplement x y z o.1 o.2.1 o.2.2.1 ∧ o ≠ selectedA (x, y, z, t)

/-- A supplemented B solution distinct from its displayed selected output. -/
def BAlternative (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K)) : Prop :=
  LocalEquation shapeB x y z t o.1 o.2.1 o.2.2.1 o.2.2.2 ∧
    BSupplement x y z t o.1 o.2.1 o.2.2.1 o.2.2.2 ∧ o ≠ selectedB (x, y, z, t)

/-- The reduced chart strictly includes rational inputs excluded by the old coordinate torus. -/
theorem reducedChart_strict_control :
    ReducedChart identityFactor identityFactor identityFactor ∧
      ¬ ABUniqueChart identityFactor identityFactor identityFactor := by
  norm_num [ReducedChart, ABUniqueChart, ABRegular, identityFactor, abDet, abDenom,
    Fin.forall_fin_succ]

/-- Removing only the middle-determinant guard admits a second supplemented A and B output. -/
theorem detY_guard_counterexample :
    ABRegular identityFactor singularMiddle identityFactor ∧ abDet singularMiddle = 0 ∧
      identityFactor 0 * singularMiddle 0 ≠ 0 ∧ identityFactor 4 ≠ 0 ∧
      AAlternative identityFactor singularMiddle identityFactor identityFactor singularCandidate ∧
      BAlternative identityFactor singularMiddle identityFactor identityFactor
        singularCandidate := by
  norm_num [ABRegular, abDet, abDenom, identityFactor, singularMiddle, singularCandidate,
    AAlternative, BAlternative, localEquation_shapeA_iff, localEquation_shapeB_iff, CorrA, CorrB,
    ASupplement, BSupplement, selectedA, selectedB, abU, abV, abW, aFourth, bFourth,
    funext_iff, Fin.forall_fin_succ]

/-- An invertible block with zero upper-left coordinate. -/
def swapFactor : Fin 5 → ℚ := ![0, 1, 1, 0, 1]

/-- The correlated core gauge produces this second normalized-zero output. -/
def zeroFirstCandidate : Quadruple (Fin 5 → ℚ) :=
  (![0, 1 / 2, 2, 0, 1], ![1 / 2, 0, 0, 2, 1], ![2, 0, 0, 1 / 2, 1], identityFactor)

/-- Removing only the nonzero normalization product also destroys both uniqueness claims. -/
theorem firstProduct_guard_counterexample :
    ABRegular swapFactor identityFactor identityFactor ∧ abDet identityFactor ≠ 0 ∧
      swapFactor 0 * identityFactor 0 = 0 ∧ identityFactor 4 ≠ 0 ∧
      AAlternative swapFactor identityFactor identityFactor identityFactor zeroFirstCandidate ∧
      BAlternative swapFactor identityFactor identityFactor identityFactor zeroFirstCandidate := by
  norm_num [ABRegular, abDet, abDenom, identityFactor, swapFactor, zeroFirstCandidate,
    AAlternative, BAlternative, localEquation_shapeA_iff, localEquation_shapeB_iff, CorrA, CorrB,
    ASupplement, BSupplement, selectedA, selectedB, abU, abV, abW, aFourth, bFourth,
    funext_iff, Fin.forall_fin_succ]

/-- An identity two-by-two block whose separate scalar is zero. -/
def zeroScalarFactor : Fin 5 → ℚ := ![1, 0, 0, 1, 0]

/-- A's last output scalar is free when the third scalar pivot vanishes. -/
def zeroScalarACandidate : Quadruple (Fin 5 → ℚ) :=
  (identityFactor, identityFactor, zeroScalarFactor, ![1, 0, 0, 1, 2])

/-- B's third output scalar is free at the same input boundary. -/
def zeroScalarBCandidate : Quadruple (Fin 5 → ℚ) :=
  (identityFactor, identityFactor, ![1, 0, 0, 1, 2], zeroScalarFactor)

/-- Removing only `z₅ ≠ 0` permits independent scalar alternatives for A and B. -/
theorem thirdScalar_guard_counterexample :
    ABRegular identityFactor identityFactor zeroScalarFactor ∧ abDet identityFactor ≠ 0 ∧
      identityFactor 0 * identityFactor 0 ≠ 0 ∧ zeroScalarFactor 4 = 0 ∧
      AAlternative identityFactor identityFactor zeroScalarFactor identityFactor
        zeroScalarACandidate ∧
      BAlternative identityFactor identityFactor zeroScalarFactor identityFactor
        zeroScalarBCandidate := by
  norm_num [ABRegular, abDet, abDenom, identityFactor, zeroScalarFactor,
    zeroScalarACandidate, zeroScalarBCandidate, AAlternative, BAlternative,
    localEquation_shapeA_iff, localEquation_shapeB_iff, CorrA, CorrB,
    ASupplement, BSupplement, selectedA, selectedB, abU, abV, abW, aFourth, bFourth,
    funext_iff, Fin.forall_fin_succ]

end IntegrableSystems.Simplex.TrackT.SelectedABReducedChart
