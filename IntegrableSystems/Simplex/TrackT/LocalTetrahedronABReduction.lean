module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelectedAB

/-!
# A smaller arithmetic presentation of the selected A/B core

The literal maps are those of Chirkov–Konstantinou-Rizos, arXiv:2403.17070,
§4.2, equations (13) and (16). This module reorganizes their common core without
adding nonzero coordinate assumptions. It does not assert a simplex identity.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- Numerator of the common second output's upper-right coordinate. -/
def abCoreN (x y z : Fin 5 → K) : K :=
  x 3 * y 1 * z 0 - x 1 * abDet y * z 1

/-- The common second output's lower-left coordinate. -/
def abCoreM (x y z : Fin 5 → K) : K :=
  x 2 * z 2 + x 0 * y 2 * z 3

/-- The shared large denominator is a determinant product plus two short factors. -/
theorem abDenom_factor (x y z : Fin 5 → K) :
    abDenom x y z = abDet x * abDet z * abDet y + abCoreN x y z * abCoreM x y z := by
  dsimp [abDenom, abDet, abCoreN, abCoreM]
  ring

/-- A shorter expression for the common second output's bottom-right coordinate. -/
def abCorePivot (x y z : Fin 5 → K) : K :=
  abDet y + abCoreN x y z / (abDet x * abDet z) * abCoreM x y z

/-- The large denominator is the determinant product times the short pivot. -/
theorem abDenom_eq_corePivot (x y z : Fin 5 → K)
    (hx : abDet x ≠ 0) (hz : abDet z ≠ 0) :
    abDenom x y z = abDet x * abDet z * abCorePivot x y z := by
  rw [abDenom_factor]
  dsimp [abCorePivot]
  field_simp

/-- With the two determinant pivots nonzero, the new and old remaining pivots agree. -/
theorem abCorePivot_ne_zero_iff (x y z : Fin 5 → K)
    (hx : abDet x ≠ 0) (hz : abDet z ≠ 0) :
    abCorePivot x y z ≠ 0 ↔ abDenom x y z ≠ 0 := by
  rw [abDenom_eq_corePivot x y z hx hz]
  simp [hx, hz]

/-- The first output keeps the first input's determinant on the original chart. -/
theorem abU_det (x y z : Fin 5 → K) (hD : abDenom x y z ≠ 0) :
    abDet (abU x y z) = abDet x := by
  dsimp [abDet, abU]
  field_simp [hD]
  simp only [abDenom]
  ring

/-- The second output keeps the second input's determinant. -/
theorem abV_det (x y z : Fin 5 → K) (hx : abDet x ≠ 0) (hz : abDet z ≠ 0) :
    abDet (abV x y z) = abDet y := by
  simp only [abDet] at hx hz
  dsimp [abDet, abV]
  field_simp [hx, hz]
  simp only [abDenom]
  ring

/-- The third output keeps the third input's determinant, independently of its scalar. -/
theorem abW_det (x y z : Fin 5 → K) (s : K)
    (hx : abDet x ≠ 0) (hD : abDenom x y z ≠ 0) :
    abDet (abW x y z s) = abDet z := by
  simp only [abDet] at hx
  dsimp [abDet, abW]
  field_simp [hx, hD]
  simp only [abDenom]
  ring

/-- The first literal output in the shorter pivot presentation, on the original chart. -/
theorem abU_compact (x y z : Fin 5 → K)
    (hx : abDet x ≠ 0) (hz : abDet z ≠ 0) (hD : abDenom x y z ≠ 0) :
    abU x y z =
      ![x 0 * y 0,
        (x 1 * abDet y * z 3 - x 3 * y 1 * z 2) / (abDet z * abCorePivot x y z),
        x 2 * z 0 + x 0 * y 2 * z 1,
        x 3 * y 3 / abCorePivot x y z, x 4] := by
  have hH := (abCorePivot_ne_zero_iff x y z hx hz).2 hD
  have h := abDenom_eq_corePivot x y z hx hz
  ext i
  fin_cases i <;> simp [abU, h]
  all_goals field_simp [hx, hz, hH]
  all_goals simp only [abDet]
  all_goals ring

/-- The second literal output uses the short pivot directly. -/
theorem abV_compact (x y z : Fin 5 → K)
    (hx : abDet x ≠ 0) (hz : abDet z ≠ 0) :
    abV x y z =
      ![1, abCoreN x y z / (abDet x * abDet z), abCoreM x y z,
        abCorePivot x y z, y 4] := by
  have h := abDenom_eq_corePivot x y z hx hz
  ext i
  fin_cases i <;> simp [abV, abCoreN, abCoreM, h]
  all_goals field_simp [hx, hz]
  all_goals simp only [abDet]
  all_goals ring

/-- The third literal output in the shorter pivot presentation. -/
theorem abW_compact (x y z : Fin 5 → K) (s : K)
    (hx : abDet x ≠ 0) (hz : abDet z ≠ 0) (hD : abDenom x y z ≠ 0) :
    abW x y z s =
      ![y 0 * z 0, (x 0 * z 1 * abDet y - x 2 * y 1 * z 0) / abDet x,
        (x 3 * z 2 + x 1 * y 2 * z 3) / abCorePivot x y z,
        y 3 * z 3 / abCorePivot x y z, s] := by
  have hH := (abCorePivot_ne_zero_iff x y z hx hz).2 hD
  have h := abDenom_eq_corePivot x y z hx hz
  ext i
  fin_cases i <;> simp [abW, h]
  all_goals field_simp [hx, hz, hH]
  all_goals simp only [abDet]

/-- Diagonal conjugation of the two-by-two block, preserving the scalar coordinate. -/
def abGauge (a : Kˣ) (x : Fin 5 → K) : Fin 5 → K :=
  ![x 0, (a : K) * x 1, ((a⁻¹ : Kˣ) : K) * x 2, x 3, x 4]

/-- The unit gauge preserves the block determinant. -/
theorem abGauge_det (a : Kˣ) (x : Fin 5 → K) : abDet (abGauge a x) = abDet x := by
  simp [abGauge, abDet, mul_assoc, mul_left_comm]

/-- Unit gauges compose by multiplication. -/
theorem abGauge_mul (a b : Kˣ) (x : Fin 5 → K) :
    abGauge a (abGauge b x) = abGauge (a * b) x := by
  ext i
  fin_cases i <;> simp [abGauge, mul_assoc, mul_comm]

/-- The short numerator has the middle gauge weight. -/
theorem abCoreN_gauge (a c : Kˣ) (x y z : Fin 5 → K) :
    abCoreN (abGauge a x) (abGauge (a * c) y) (abGauge c z) =
      ((a * c : Kˣ) : K) * abCoreN x y z := by
  simp only [abCoreN, abGauge_det]
  simp [abGauge, mul_assoc, mul_left_comm, mul_comm, mul_sub]

/-- The short lower-left expression has the inverse middle gauge weight. -/
theorem abCoreM_gauge (a c : Kˣ) (x y z : Fin 5 → K) :
    abCoreM (abGauge a x) (abGauge (a * c) y) (abGauge c z) =
      (((a * c)⁻¹ : Kˣ) : K) * abCoreM x y z := by
  simp [abCoreM, abGauge, mul_assoc, mul_left_comm, mul_comm, mul_add]

/-- The common large denominator is unchanged by a compatible triple of gauges. -/
theorem abDenom_gauge (a c : Kˣ) (x y z : Fin 5 → K) :
    abDenom (abGauge a x) (abGauge (a * c) y) (abGauge c z) = abDenom x y z := by
  simp only [abDenom_factor, abGauge_det, abCoreN_gauge, abCoreM_gauge]
  simp [mul_assoc, mul_left_comm, mul_comm]
  field_simp

/-- The original shared denominator chart is invariant under the compatible gauges. -/
theorem abRegular_gauge_iff (a c : Kˣ) (x y z : Fin 5 → K) :
    ABRegular (abGauge a x) (abGauge (a * c) y) (abGauge c z) ↔ ABRegular x y z := by
  simp only [ABRegular, abGauge_det, abDenom_gauge]
  simp [abGauge]

/-- The first core output has the first gauge, with no denominator hypotheses. -/
theorem abU_gauge (a c : Kˣ) (x y z : Fin 5 → K) :
    abU (abGauge a x) (abGauge (a * c) y) (abGauge c z) = abGauge a (abU x y z) := by
  simp only [abU, abGauge_det, abDenom_gauge]
  ext i
  fin_cases i <;>
    simp [abGauge, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv,
      mul_add, add_mul, mul_sub, sub_mul]

/-- The second core output has the middle gauge, with no denominator hypotheses. -/
theorem abV_gauge (a c : Kˣ) (x y z : Fin 5 → K) :
    abV (abGauge a x) (abGauge (a * c) y) (abGauge c z) =
      abGauge (a * c) (abV x y z) := by
  simp only [abV, abGauge_det, abDenom_gauge]
  ext i
  fin_cases i <;>
    simp [abGauge, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv,
      mul_add, add_mul, mul_sub, sub_mul]

/-- The third core output has the third gauge, independently of its scalar. -/
theorem abW_gauge (a c : Kˣ) (x y z : Fin 5 → K) (s : K) :
    abW (abGauge a x) (abGauge (a * c) y) (abGauge c z) s =
      abGauge c (abW x y z s) := by
  simp only [abW, abGauge_det, abDenom_gauge]
  ext i
  fin_cases i <;>
    simp [abGauge, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv,
      mul_add, add_mul, mul_sub, sub_mul]

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
