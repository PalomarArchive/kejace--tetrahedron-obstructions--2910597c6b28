module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronFamilies
public import IntegrableSystems.Simplex.FourSimplex

/-!
# Selected local correspondences and the slaved factor (Tracks T5c and T5d)

Primary source: Chirkov–Konstantinou-Rizos, arXiv:2403.17070, §4.2, Propositions
4.3 and 4.5. The local polynomial systems are equations (9) and (11).

A's scalar normalization separates the fourth output from a closed first-three
block relation. For C the supplementary equations must be included in uniqueness;
nonzero input coordinates alone do not remove the raw correspondence's gauge.
No 4-simplex identity or scalar lattice consistency is inferred from these statements.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- The nine equations involving only the 2 × 2 blocks in A's first three factors. -/
def CoreA (x y z u v w : Fin 5 → K) : Prop :=
  u 0 * v 0 = x 0 * y 0 ∧
  u 1 * w 0 + u 0 * v 1 * w 2 = x 1 * y 0 ∧
  u 1 * w 1 + u 0 * v 1 * w 3 = y 1 ∧
  u 2 * v 0 = x 2 * z 0 + x 0 * y 2 * z 1 ∧
  u 3 * w 0 + u 2 * v 1 * w 2 = x 3 * z 0 + x 1 * y 2 * z 1 ∧
  u 3 * w 1 + u 2 * v 1 * w 3 = y 3 * z 1 ∧
  v 2 = x 2 * z 2 + x 0 * y 2 * z 3 ∧
  v 3 * w 2 = x 3 * z 2 + x 1 * y 2 * z 3 ∧ v 3 * w 3 = y 3 * z 3

/-- The fourth output forced by A after fixing the three scalar blocks. -/
def aFourth (x y t : Fin 5 → K) : Fin 5 → K :=
  ![t 0, t 1 * y 4 / x 4, t 2 * x 4 / y 4, t 3, t 4]

set_option maxHeartbeats 2000000 in
/-- With the scalar blocks unchanged and nonzero, A's local equation is exactly a
closed first-three block relation plus the slaved fourth update. -/
theorem shapeA_normalized_iff (x y z t u v w r : Fin 5 → K)
    (hx : x 4 ≠ 0) (hy : y 4 ≠ 0) (hz : z 4 ≠ 0)
    (hu : u 4 = x 4) (hv : v 4 = y 4) (hw : w 4 = z 4) :
    LocalEquation shapeA x y z t u v w r ↔ CoreA x y z u v w ∧ r = aFourth x y t := by
  simp [localEquation_shapeA_iff, CorrA, CoreA, aFourth, funext_iff,
    Fin.forall_fin_succ, hu, hv, hw, eq_div_iff hx, eq_div_iff hy,
    hx, hy, hz,
    and_comm, and_left_comm, and_assoc]

/-- The first-three block relation ignores all six scalar-block coordinates. -/
theorem coreA_scalar_independent (x y z u v w : Fin 5 → K) (a b c d e f : K) :
    CoreA (Function.update x 4 a) (Function.update y 4 b) (Function.update z 4 c)
      (Function.update u 4 d) (Function.update v 4 e) (Function.update w 4 f) ↔
      CoreA x y z u v w := by
  simp [CoreA, Function.update]

/-- The fourth output forced by B after fixing its first two scalar coordinates. -/
def bFourth (x y z : Fin 5 → K) : Fin 5 → K :=
  ![z 0, y 4 * z 1 / x 4, x 4 * z 2 / y 4, z 3, z 4 / y 4]

set_option maxHeartbeats 2000000 in
/-- B has the same closed 2 × 2 block relation as A, with a different forced fourth output.
Its fifth `w` coordinate remains unrestricted by the local equation. -/
theorem shapeB_normalized_iff (x y z t u v w r : Fin 5 → K)
    (hx : x 4 ≠ 0) (hy : y 4 ≠ 0) (hu : u 4 = x 4) (hv : v 4 = y 4) :
    LocalEquation shapeB x y z t u v w r ↔ CoreA x y z u v w ∧ r = bFourth x y z := by
  simp [localEquation_shapeB_iff, CorrB, CoreA, bFourth, funext_iff,
    Fin.forall_fin_succ, hu, hv, eq_div_iff hx, eq_div_iff hy, hx, hy,
    mul_comm, and_comm, and_left_comm, and_assoc]

/-- The nontrivial denominator of the source's selected C map. -/
def cDenom (x y z t : Fin 4 → K) : K :=
  t 1 * x 3 + t 2 * x 0 * y 1 * z 3

/-- All denominators of the displayed C map are nonzero. -/
def CRegular (x y z t : Fin 4 → K) : Prop :=
  t 0 ≠ 0 ∧ x 2 ≠ 0 ∧ cDenom x y z t ≠ 0

/-- Additional input factors needed for uniqueness with the supplementary equations. -/
def CUniqueChart (x y z t : Fin 4 → K) : Prop :=
  CRegular x y z t ∧ x 0 ≠ 0 ∧ y 1 ≠ 0 ∧ z 0 ≠ 0 ∧ t 2 ≠ 0 ∧ y 2 ≠ 0

/-- The supplementary equations in the proof of Proposition 4.5. -/
def CSupplement (x y z t u v w : Fin 4 → K) : Prop :=
  u 1 * v 0 = x 0 * y 1 * z 0 ∧ v 2 = x 2 ∧ w 2 = t 2 * y 2 ∧
  u 2 = y 2 ∧ w 0 = t 0 ∧ u 1 = y 1

/-- The first selected C output. -/
def cU (y t : Fin 4 → K) : Fin 4 → K := ![y 0 / t 0, y 1, y 2, y 3]

/-- The second selected C output. -/
def cV (x y z t : Fin 4 → K) : Fin 4 → K :=
  ![x 0 * z 0, x 1 * z 1, x 2, cDenom x y z t]

/-- The third selected C output. -/
def cW (y t : Fin 4 → K) : Fin 4 → K := ![t 0, 1, t 2 * y 2, t 3 * y 3]

/-- The fourth selected C output. -/
def cR (x y z t : Fin 4 → K) : Fin 4 → K :=
  ![t 1 * x 3 * z 0 / cDenom x y z t, z 1, z 2 / x 2, z 3 / cDenom x y z t]

/-- Proposition 4.5's selected rational C map; its meaningful chart is explicit above. -/
def selectedC (q : Quadruple (Fin 4 → K)) : Quadruple (Fin 4 → K) :=
  (cU q.2.1 q.2.2.2, cV q.1 q.2.1 q.2.2.1 q.2.2.2,
    cW q.2.1 q.2.2.2, cR q.1 q.2.1 q.2.2.1 q.2.2.2)

/-- The selected C map satisfies the local equation on its denominator chart. -/
theorem selectedC_local (x y z t : Fin 4 → K) (h : CRegular x y z t) :
    LocalEquation shapeC x y z t (cU y t) (cV x y z t) (cW y t) (cR x y z t) := by
  simp [localEquation_shapeC_iff, CorrC, cU, cV, cW, cR, h.1, h.2.1, h.2.2]
  field_simp [h.2.2]
  simp [cDenom, mul_comm, mul_left_comm, mul_assoc]

/-- The displayed C output satisfies all six supplementary equations. -/
theorem selectedC_supplement (x y z t : Fin 4 → K) :
    CSupplement x y z t (cU y t) (cV x y z t) (cW y t) := by
  simp [CSupplement, cU, cV, cW, mul_comm, mul_left_comm, mul_assoc]

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
