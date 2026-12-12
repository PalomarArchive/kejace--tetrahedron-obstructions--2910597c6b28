module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelected

/-! # Uniqueness of the supplemented C correspondence (Track T5d) -/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- On the stated chart, the local relation plus the six supplementary equations
uniquely identifies the selected C output. -/
theorem selectedC_unique (x y z t u v w r : Fin 4 → K)
    (h : CUniqueChart x y z t) (hc : CorrC x y z t u v w r)
    (hs : CSupplement x y z t u v w) :
    (u, v, w, r) = selectedC (x, y, z, t) := by
  rcases h with ⟨⟨ht, hx2, hS⟩, hx0, hy1, hz0, ht2, hy2⟩
  rcases And.intro hc hs with
    ⟨⟨huw0, huvw1, hcomb, huw3, hv1, hrv2, hrv3, hvw3, hrprod, hw3⟩,
      ⟨hsel0, hv2, hw2, hu2, hw0, hu1⟩⟩
  have hu0 : u 0 = y 0 / t 0 := (eq_div_iff ht).2 (by simpa [hw0] using huw0)
  have hu3 : u 3 = y 3 := mul_right_cancel₀ ht (by simpa [hw0, mul_comm] using huw3)
  have hv0 : v 0 = x 0 * z 0 := mul_left_cancel₀ hy1
    (by simpa [hu1, mul_comm, mul_left_comm, mul_assoc] using hsel0)
  have hw1 : w 1 = 1 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx0 hy1) hz0)
    (by simpa only [hsel0, mul_one] using huvw1)
  have hv3 : v 3 = cDenom x y z t := by simpa [hw1, cDenom] using hvw3
  have hr1 : r 1 = z 1 := mul_right_cancel₀ hx2 (by simpa [hv2, mul_comm] using hrv2)
  have hr2 : r 2 = z 2 / x 2 := (eq_div_iff hx2).2 (by simpa [hv2] using hrv3)
  have hr3 : r 3 = z 3 / cDenom x y z t := (eq_div_iff hS).2
    (mul_right_cancel₀ (mul_ne_zero ht2 hy2)
      (by simpa [hv3, hw2, mul_comm, mul_left_comm, mul_assoc] using hrprod))
  rw [hu2, hu1, hv0, hw2, hr3] at hcomb
  field_simp [hS] at hcomb
  simp only [cDenom] at hcomb
  have hr0mul : r 0 * (t 1 * x 3 + t 2 * x 0 * y 1 * z 3) = t 1 * x 3 * z 0 := by
    linear_combination hcomb
  have hr0 : r 0 = t 1 * x 3 * z 0 / cDenom x y z t := (eq_div_iff hS).2 hr0mul
  simp [selectedC, cU, cV, cW, cR, funext_iff, Fin.forall_fin_succ,
    hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3, hr0, hr1, hr2, hr3]

/-- Existence and uniqueness for the supplemented local C problem on its explicit chart. -/
theorem selectedC_existsUnique (x y z t : Fin 4 → K) (h : CUniqueChart x y z t) :
    ∃! q : Quadruple (Fin 4 → K),
      LocalEquation shapeC x y z t q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      CSupplement x y z t q.1 q.2.1 q.2.2.1 :=
  ⟨selectedC (x, y, z, t), ⟨selectedC_local x y z t h.1, selectedC_supplement x y z t⟩,
    fun q hq ↦ selectedC_unique x y z t q.1 q.2.1 q.2.2.1 q.2.2.2 h
      ((localEquation_shapeC_iff x y z t q.1 q.2.1 q.2.2.1 q.2.2.2).mp hq.1) hq.2⟩

/-- The uniqueness chart is nonempty: all input coefficients equal to 1 over ℚ. -/
theorem cUniqueChart_rational_control :
    CUniqueChart (fun _ ↦ (1 : ℚ)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  norm_num [CUniqueChart, CRegular, cDenom]

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
