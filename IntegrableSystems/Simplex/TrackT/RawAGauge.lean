module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelectedAB

/-!
# Six-unit gauge action on every raw shape-A solution

The three core weights are `(A,B,C)` and the three scalar weights are `(P,Q,R)`.
Only these six scaling parameters are units; no input or output pivot is assumed.
This is a symmetry of the full raw correspondence, not a generic parametrization.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RawAGauge

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- Six independent units, ordered `(A,B,C,P,Q,R)`. -/
abbrev Parameters (K : Type*) [Field K] := Fin 6 → Kˣ

/-- The gauge transforms only the output quadruple; all input data stay fixed. -/
def act (g : Parameters K) (o : Quadruple (Fin 5 → K)) : Quadruple (Fin 5 → K) :=
  let u := o.1
  let v := o.2.1
  let w := o.2.2.1
  let r := o.2.2.2
  (![↑(g 0) * u 0, ↑(g 1) * u 1, ↑(g 0) * u 2, ↑(g 1) * u 3, ↑(g 3) * u 4],
    ![↑((g 0)⁻¹) * v 0, ↑(g 2 * (g 0)⁻¹) * v 1, v 2, ↑(g 2) * v 3, ↑(g 4) * v 4],
    ![↑((g 1)⁻¹) * w 0, ↑((g 1)⁻¹) * w 1, ↑((g 2)⁻¹) * w 2,
      ↑((g 2)⁻¹) * w 3, ↑(g 5) * w 4],
    ![↑((g 3)⁻¹) * r 0, ↑((g 3)⁻¹) * r 1, ↑((g 4)⁻¹) * r 2,
      ↑((g 4)⁻¹) * r 3, ↑((g 5)⁻¹) * r 4])

/-- Every raw shape-A local solution is preserved, including all exceptional input loci. -/
theorem local_iff (g : Parameters K) (x y z t : Fin 5 → K)
    (o : Quadruple (Fin 5 → K)) :
    LocalEquation shapeA x y z t (act g o).1 (act g o).2.1
      (act g o).2.2.1 (act g o).2.2.2 ↔
      LocalEquation shapeA x y z t o.1 o.2.1 o.2.2.1 o.2.2.2 := by
  simp [localEquation_shapeA_iff, CorrA, act, mul_assoc, mul_left_comm, mul_comm]

/-- The same action preserves the closed nine-equation core without any chart. -/
theorem core_iff (g : Parameters K) (x y z : Fin 5 → K)
    (o : Quadruple (Fin 5 → K)) :
    CoreA x y z (act g o).1 (act g o).2.1 (act g o).2.2.1 ↔
      CoreA x y z o.1 o.2.1 o.2.2.1 := by
  simp [CoreA, act, mul_assoc, mul_left_comm, mul_comm]

/-- Unit parameters equal to one act as the identity. -/
theorem act_one (o : Quadruple (Fin 5 → K)) : act 1 o = o := by
  ext i <;> fin_cases i <;> simp [act]

/-- Componentwise multiplication of six units gives composition of the action. -/
theorem act_mul (g h : Parameters K) (o : Quadruple (Fin 5 → K)) :
    act (g * h) o = act g (act h o) := by
  dsimp [act]
  ext i <;> fin_cases i <;> simp [mul_assoc, mul_left_comm, mul_comm]

/-- Componentwise inverse parameters undo the action from the left. -/
theorem act_inv_left (g : Parameters K) (o : Quadruple (Fin 5 → K)) :
    act g⁻¹ (act g o) = o := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- They also undo it from the right. -/
theorem act_inv_right (g : Parameters K) (o : Quadruple (Fin 5 → K)) :
    act g (act g⁻¹ o) = o := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- Every fixed gauge is a bijection of all output quadruples. -/
theorem act_bijective (g : Parameters K) : Function.Bijective (act g) := by
  refine ⟨?_, ?_⟩
  · exact (show Function.LeftInverse (act g⁻¹) (act g) from act_inv_left g).injective
  · intro o
    exact ⟨act g⁻¹ o, act_inv_right g o⟩

/-- Six output entries used as coordinates on a separate generic parametrization chart. -/
def readCoordinates (o : Quadruple (Fin 5 → K)) : Fin 6 → K :=
  ![o.2.1 0, o.2.1 3, o.2.2.1 0, o.1 4, o.2.1 4, o.2.2.1 4]

/-- The weights on `(v₁,v₄,w₁,u₅,v₅,w₅)` induced by the actual six-unit action. -/
def scaleCoordinates (g : Parameters K) (p : Fin 6 → K) : Fin 6 → K :=
  ![↑((g 0)⁻¹) * p 0, ↑(g 2) * p 1, ↑((g 1)⁻¹) * p 2,
    ↑(g 3) * p 3, ↑(g 4) * p 4, ↑(g 5) * p 5]

/-- The readback weights are exact, even where they do not form a parametrization. -/
theorem readCoordinates_act (g : Parameters K) (o : Quadruple (Fin 5 → K)) :
    readCoordinates (act g o) = scaleCoordinates g (readCoordinates o) := rfl

end IntegrableSystems.Simplex.TrackT.RawAGauge
