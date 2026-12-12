module

public import IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization

/-!
# Supplemented uniqueness for the literal selected A/B maps

The existing `ABUniqueChart` and supplementary equations are retained exactly.
The proof separates normalized three-block factorization from the scalar
equations, so the fourth B input may have zero fifth coordinate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedABSupplementedUnique

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected
open NormalizedSixBlockFactorization ABPlaneRefactorization

variable {K : Type*} [Field K]

/-- The raw nine-equation core is the transposed three-block product identity. -/
theorem coreA_smallReverse (x y z u v w : Fin 5 → K) (h : CoreA x y z u v w) :
    smallReverse (transposeBlock (block u)) (transposeBlock (block v))
      (transposeBlock (block w)) = (smallReverse (block x) (block y) (block z)).transpose := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [smallReverse, tri12, tri13, tri23, block, transposeBlock,
    Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  · linear_combination h0
  · linear_combination h3
  · linear_combination h6
  · linear_combination h1
  · linear_combination h4
  · linear_combination h7
  · linear_combination h2
  · linear_combination h5
  · linear_combination h8

/-- Determinant conservation follows from the actual raw core relation. -/
theorem coreA_det_product (x y z u v w : Fin 5 → K) (h : CoreA x y z u v w) :
    abDet u * abDet v * abDet w = abDet x * abDet y * abDet z := by
  have hd := congrArg Matrix.det (coreA_smallReverse x y z u v w h)
  simpa only [Matrix.det_transpose, small_det, det_transposeBlock, det_block] using hd

omit [Field K] in
private theorem transposeBlock_injective : Function.Injective (transposeBlock (K := K)) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 1
  · exact congrFun h 3

/-- The two determinant constraints and first-coordinate normalization determine the core. -/
theorem normalized_core_unique (x y z u v w : Fin 5 → K) (s : K) (h : ABRegular x y z)
    (hy : abDet y ≠ 0) (ha : x 0 * y 0 ≠ 0) (hc : CoreA x y z u v w)
    (hu0 : u 0 = x 0 * y 0) (hdu : abDet u = abDet x) (hdv : abDet v = abDet y) :
    block u = block (abU x y z) ∧ block v = block (abV x y z) ∧
      block w = block (abW x y z s) := by
  have hv0 : v 0 = 1 := by
    apply mul_left_cancel₀ ha
    simpa only [hu0, mul_one] using hc.1
  have hdw : abDet w = abDet z := by
    have hp := coreA_det_product x y z u v w hc
    rw [hdu, hdv] at hp
    exact mul_left_cancel₀ (mul_ne_zero h.1 hy) hp
  have hU := abU_det x y z h.2.2.1
  have hV := abV_det x y z h.1 h.2.1
  have hW := abW_det x y z s h.1 h.2.2.1
  have hcore := abCore_local x y z s h.1 h.2.1 h.2.2.1
  have hp := (coreA_smallReverse x y z _ _ _ hcore).trans
    (coreA_smallReverse x y z u v w hc).symm
  have hs := small_unique
    (transposeBlock (block (abU x y z))) (transposeBlock (block (abV x y z)))
    (transposeBlock (block (abW x y z s)))
    (transposeBlock (block u)) (transposeBlock (block v)) (transposeBlock (block w))
    rfl hv0
    (by simpa only [det_transposeBlock, det_block, hU] using h.1)
    (by simpa only [det_transposeBlock, det_block, hW] using h.2.1)
    (by
      change abDenom x y z / (abDet x * abDet z) ≠ 0
      exact div_ne_zero h.2.2.1 (mul_ne_zero h.1 h.2.1))
    (by simpa only [det_transposeBlock, det_block, hU] using hdu)
    (by simpa only [det_transposeBlock, det_block, hV] using hdv)
    (by simpa only [det_transposeBlock, det_block, hW] using hdw) hp
  exact ⟨transposeBlock_injective hs.1.symm, transposeBlock_injective hs.2.1.symm,
    transposeBlock_injective hs.2.2.symm⟩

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

/-- The literal A outputs satisfy all six supplementary equations on the original chart. -/
theorem selectedA_supplement (x y z : Fin 5 → K) (h : ABRegular x y z) :
    ASupplement x y z (abU x y z) (abV x y z) (abW x y z (z 4)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change x 4 * abDet (abU x y z) = x 4 * abDet x
    rw [abU_det x y z h.2.2.1]
  · change y 4 * abDet (abV x y z) = y 4 * abDet y
    rw [abV_det x y z h.1 h.2.1]

/-- The literal B outputs satisfy their supplement, including at `t₅ = 0`. -/
theorem selectedB_supplement (x y z t : Fin 5 → K) (h : ABRegular x y z) :
    BSupplement x y z t (abU x y z) (abV x y z) (abW x y z (y 4 * t 4))
      (bFourth x y z) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (y 4 * t 4) * (z 4 / y 4) = z 4 * t 4
    field_simp [h.2.2.2.2]
  · change x 4 * abDet (abU x y z) = x 4 * abDet x
    rw [abU_det x y z h.2.2.1]
  · change y 4 * abDet (abV x y z) = y 4 * abDet y
    rw [abV_det x y z h.1 h.2.1]

/-- The supplemented A correspondence equals the literal selected graph on `ABUniqueChart`. -/
theorem selectedA_supplemented_unique : ASupplementedUniqueObligation K := by
  intro x y z t h u v w r
  constructor
  · rintro ⟨hl, hu0, hu4, hv4, hw4, hdu, hdv⟩
    obtain ⟨hc, hr⟩ := (shapeA_normalized_iff x y z t u v w r
      h.1.2.2.2.1 h.1.2.2.2.2 (h.2.2.2.2 4) hu4 hv4 hw4).1 hl
    have hdu' : abDet u = abDet x := by
      apply mul_left_cancel₀ h.1.2.2.2.1
      simpa only [hu4] using hdu
    have hdv' : abDet v = abDet y := by
      apply mul_left_cancel₀ h.1.2.2.2.2
      simpa only [hv4] using hdv
    obtain ⟨hbu, hbv, hbw⟩ := normalized_core_unique x y z u v w (z 4) h.1 h.2.1
      (mul_ne_zero (h.2.2.1 0) (h.2.2.2.1 0)) hc hu0 hdu' hdv'
    have hu := eq_of_block_scalar u (abU x y z) hbu hu4
    have hv := eq_of_block_scalar v (abV x y z) hbv hv4
    have hw := eq_of_block_scalar w (abW x y z (z 4)) hbw hw4
    exact Prod.ext hu (Prod.ext hv (Prod.ext hw hr))
  · intro he
    have hl := selectedA_local x y z t h.1
    have hs := selectedA_supplement x y z h.1
    cases he
    exact ⟨hl, hs⟩

/-- The supplemented B correspondence equals its literal graph, with no fourth-input chart. -/
theorem selectedB_supplemented_unique : BSupplementedUniqueObligation K := by
  intro x y z t h u v w r
  constructor
  · rintro ⟨hl, hu0, hu4, hv4, hw4, hdu, hdv⟩
    obtain ⟨hc, hr⟩ := (shapeB_normalized_iff x y z t u v w r
      h.1.2.2.2.1 h.1.2.2.2.2 hu4 hv4).1 hl
    have hw4' : w 4 = y 4 * t 4 := by
      rw [hr] at hw4
      change w 4 * (z 4 / y 4) = z 4 * t 4 at hw4
      apply mul_right_cancel₀ (div_ne_zero (h.2.2.2.2 4) h.1.2.2.2.2)
      calc
        w 4 * (z 4 / y 4) = z 4 * t 4 := hw4
        _ = (y 4 * t 4) * (z 4 / y 4) := by field_simp [h.1.2.2.2.2]
    have hdu' : abDet u = abDet x := by
      apply mul_left_cancel₀ h.1.2.2.2.1
      simpa only [hu4] using hdu
    have hdv' : abDet v = abDet y := by
      apply mul_left_cancel₀ h.1.2.2.2.2
      simpa only [hv4] using hdv
    obtain ⟨hbu, hbv, hbw⟩ := normalized_core_unique x y z u v w (y 4 * t 4)
      h.1 h.2.1 (mul_ne_zero (h.2.2.1 0) (h.2.2.2.1 0)) hc hu0 hdu' hdv'
    have hu := eq_of_block_scalar u (abU x y z) hbu hu4
    have hv := eq_of_block_scalar v (abV x y z) hbv hv4
    have hw := eq_of_block_scalar w (abW x y z (y 4 * t 4)) hbw hw4'
    exact Prod.ext hu (Prod.ext hv (Prod.ext hw hr))
  · intro he
    have hl := selectedB_local x y z t h.1
    have hs := selectedB_supplement x y z t h.1
    cases he
    exact ⟨hl, hs⟩

end IntegrableSystems.Simplex.TrackT.SelectedABSupplementedUnique
