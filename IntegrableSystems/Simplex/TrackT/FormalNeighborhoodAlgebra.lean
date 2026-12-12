module

public import IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
public import IntegrableSystems.Simplex.TrackT.InvertibleLax
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Formal local refactorization near the identity

The three-parameter block is `[[1+t*a,t*b],[t*c,1+2*t*a]]` over
`𝔽₅[[t]]`. Its local product has an invertible linear part. The resulting
coefficient contraction constructs the unique local output on the whole
formal neighborhood. Tetrahedron consistency is a separate question.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax

open Matrix PowerSeries FormalSeriesFixedPoint
open GroupTetrahedronMaps LocalUniqueness LaxEmbeddingBridge

abbrev Series := PowerSeries (ZMod 5)
abbrev Parameters := Fin 9 → Series
abbrev BlockParameters := Fin 3 → Series
abbrev Matrix3 := Matrix (Fin 3) (Fin 3) Series

local instance : CharP Series 5 := charP_of_injective_ringHom PowerSeries.C_injective 5

/-- The shared normalized block, with all parameters arbitrary power series. -/
def block (x : BlockParameters) : Matrix (Fin 2) (Fin 2) Series :=
  !![1 + X * x 0, X * x 1; X * x 2, 1 + 2 * X * x 0]

def first (v : Parameters) : Matrix3 := !![v 0, v 1, 0; v 2, 2 * v 0, 0; 0, 0, 0]
def second (v : Parameters) : Matrix3 := !![v 3, 0, v 4; 0, 0, 0; v 5, 0, 2 * v 3]
def third (v : Parameters) : Matrix3 := !![0, 0, 0; 0, v 6, v 7; 0, v 8, 2 * v 6]

def linear (v : Parameters) : Matrix3 := first v + second v + third v

def inverseLinear (m : Matrix3) : Parameters :=
  ![2 * m 0 0 + 2 * m 1 1 + 4 * m 2 2, m 0 1, m 1 0,
    4 * m 0 0 + 3 * m 1 1 + m 2 2, m 0 2, m 2 0,
    m 0 0 + 2 * m 1 1 + 2 * m 2 2, m 1 2, m 2 1]

/-- The diagonal linearization is invertible in characteristic five. -/
theorem inverseLinear_linear (v : Parameters) : inverseLinear (linear v) = v := by
  have : CharP Series 5 := inferInstance
  funext i
  fin_cases i <;> simp [inverseLinear, linear, first, second, third] <;> ring_nf
  all_goals reduce_mod_char!

theorem linear_inverseLinear (m : Matrix3) : linear (inverseLinear m) = m := by
  have : CharP Series 5 := inferInstance
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseLinear, linear, first, second, third] <;> ring_nf
  all_goals reduce_mod_char!

theorem linear_injective : Function.Injective linear :=
  fun _ _ h ↦ by simpa only [inverseLinear_linear] using congrArg inverseLinear h

def quadraticForward (v : Parameters) : Matrix3 :=
  first v * second v + first v * third v + second v * third v

def quadraticReverse (v : Parameters) : Matrix3 :=
  third v * second v + third v * first v + second v * first v

def cubicForward (v : Parameters) : Matrix3 := first v * second v * third v

def cubicReverse (v : Parameters) : Matrix3 := third v * second v * first v

/-- The terms left after removing the linear part of the local equation. -/
def nonlinear (q p : Parameters) : Parameters :=
  inverseLinear (quadraticReverse q - quadraticForward p +
    (X : Series) • (cubicReverse q - cubicForward p))

/-- The exact local equation will be equivalent to being a fixed point of this map. -/
def step (q p : Parameters) : Parameters := fun i ↦ q i + X * nonlinear q p i

theorem nonlinear_preservesPrefix (q : Parameters) : PreservesPrefix (nonlinear q) := by
  intro n u v h i
  change CoeffEq n _ _
  fin_cases i <;>
    simp [nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third]
  all_goals gcongr
  all_goals first | exact CoeffEq.refl _ _ | exact h _

theorem step_raisesPrefix (q : Parameters) : RaisesPrefix (step q) :=
  raisesPrefix_X_mul q (nonlinear q) (nonlinear_preservesPrefix q)

/-- The unique formal candidate, defined without choosing roots or a local branch. -/
def localLift (q : Parameters) : Parameters := fixedPoint (step q)

theorem localLift_fixed (q : Parameters) : step q (localLift q) = localLift q :=
  fixedPoint_eq (step q) (step_raisesPrefix q)

theorem localLift_unique (q p : Parameters) (h : step q p = p) : p = localLift q :=
  fixedPoint_unique (step q) (step_raisesPrefix q) p h

end IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax
