module

public import IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
public import IntegrableSystems.Simplex.TrackT.InvertibleLax
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The formal block `[[1+t*a,t*b],[t*c,1+2*t*a]]` over a field in which six is invertible

The coefficient field `k` is arbitrary; the linear part of the three-factor
product is inverted with the rational formulas

    a₁ = (2r+2s-h)/6,   a₂ = (4r-2s+h)/6,   a₃ = (-4r+2s+2h)/6,

so every statement that uses the inverse assumes `6 ≠ 0` in `k`. This covers
`k = ℚ` and every field of characteristic zero. The fixed-point machinery is
imported from `TrackT.FormalSeriesFixedPoint`; nothing here reduces modulo a prime.
Tetrahedron consistency is a separate question.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint

/-- Formal power series in one variable `t = X` over the coefficient field. -/
abbrev Series (k : Type*) [Field k] := PowerSeries k
/-- The nine normalized parameters of three blocks. -/
abbrev Parameters (k : Type*) [Field k] := Fin 9 → Series k
/-- The label set: three arbitrary formal power series `(a,b,c)`. -/
abbrev BlockParameters (k : Type*) [Field k] := Fin 3 → Series k
abbrev Matrix3 (k : Type*) [Field k] := Matrix (Fin 3) (Fin 3) (Series k)

variable {k : Type*} [Field k]

/-- The shared normalized block, with all parameters arbitrary power series. -/
def block (x : BlockParameters k) : Matrix (Fin 2) (Fin 2) (Series k) :=
  !![1 + X * x 0, X * x 1; X * x 2, 1 + 2 * X * x 0]

def first (v : Parameters k) : Matrix3 k := !![v 0, v 1, 0; v 2, 2 * v 0, 0; 0, 0, 0]
def second (v : Parameters k) : Matrix3 k := !![v 3, 0, v 4; 0, 0, 0; v 5, 0, 2 * v 3]
def third (v : Parameters k) : Matrix3 k := !![0, 0, 0; 0, v 6, v 7; 0, v 8, 2 * v 6]

/-- The linear part of the three-factor product. On the three `a`-parameters it is
`(a₁,a₂,a₃) ↦ (a₁+a₂, 2*a₁+a₃, 2*a₂+2*a₃)`, of determinant `-6`. -/
def linear (v : Parameters k) : Matrix3 k := first v + second v + third v

/-- The integer matrix of the linear part on the three `a`-parameters has determinant `-6`. -/
theorem diagonalLinearization_det :
    (!![1, 1, 0; 2, 0, 1; 0, 2, 2] : Matrix (Fin 3) (Fin 3) ℤ).det = -6 := by
  simp [Matrix.det_fin_three]

/-- The constant series `1/6`. -/
def sixth (k : Type*) [Field k] : Series k := C (6⁻¹ : k)

theorem six_mul_sixth [NeZero (6 : k)] : (6 : Series k) * sixth k = 1 := by
  rw [sixth, ← map_ofNat (C (R := k)) 6, ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one]

/-- The inverse of the linear part, with denominator six. -/
def inverseLinear (m : Matrix3 k) : Parameters k :=
  ![sixth k * (2 * m 0 0 + 2 * m 1 1 - m 2 2), m 0 1, m 1 0,
    sixth k * (4 * m 0 0 + m 2 2 - 2 * m 1 1), m 0 2, m 2 0,
    sixth k * (2 * m 1 1 + 2 * m 2 2 - 4 * m 0 0), m 1 2, m 2 1]

/-- The diagonal linearization is invertible whenever six is. -/
theorem inverseLinear_linear [NeZero (6 : k)] (v : Parameters k) :
    inverseLinear (linear v) = v := by
  have h := six_mul_sixth (k := k)
  funext i
  fin_cases i <;> simp [inverseLinear, linear, first, second, third]
  · linear_combination v 0 * h
  · linear_combination v 3 * h
  · linear_combination v 6 * h

theorem linear_inverseLinear [NeZero (6 : k)] (m : Matrix3 k) :
    linear (inverseLinear m) = m := by
  have h := six_mul_sixth (k := k)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inverseLinear, linear, first, second, third]
  · linear_combination m 0 0 * h
  · linear_combination m 1 1 * h
  · linear_combination m 2 2 * h

theorem linear_injective [NeZero (6 : k)] : Function.Injective (linear (k := k)) :=
  fun _ _ h ↦ by simpa only [inverseLinear_linear] using congrArg inverseLinear h

def quadraticForward (v : Parameters k) : Matrix3 k :=
  first v * second v + first v * third v + second v * third v

def quadraticReverse (v : Parameters k) : Matrix3 k :=
  third v * second v + third v * first v + second v * first v

def cubicForward (v : Parameters k) : Matrix3 k := first v * second v * third v

def cubicReverse (v : Parameters k) : Matrix3 k := third v * second v * first v

/-- The terms left after removing the linear part of the local equation. -/
def nonlinear (q p : Parameters k) : Parameters k :=
  inverseLinear (quadraticReverse q - quadraticForward p +
    (X : Series k) • (cubicReverse q - cubicForward p))

/-- The exact local equation is equivalent to being a fixed point of this map. -/
def step (q p : Parameters k) : Parameters k := fun i ↦ q i + X * nonlinear q p i

theorem nonlinear_preservesPrefix (q : Parameters k) : PreservesPrefix (nonlinear q) := by
  intro n u v h i
  change CoeffEq n _ _
  fin_cases i <;>
    simp [nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third]
  all_goals gcongr
  all_goals first | exact CoeffEq.refl _ _ | exact h _

/-- The nonlinear part also preserves prefixes of the input parameters. -/
theorem nonlinear_input_preservesPrefix (p : Parameters k) :
    PreservesPrefix (fun q ↦ nonlinear q p) := by
  intro n u v h i
  change CoeffEq n _ _
  fin_cases i <;>
    simp [nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third]
  all_goals gcongr
  all_goals first | exact CoeffEq.refl _ _ | exact h _

theorem step_raisesPrefix (q : Parameters k) : RaisesPrefix (step q) :=
  raisesPrefix_X_mul q (nonlinear q) (nonlinear_preservesPrefix q)

/-- The unique formal candidate, defined without choosing roots or a local branch. -/
def localLift (q : Parameters k) : Parameters k := fixedPoint (step q)

theorem localLift_fixed (q : Parameters k) : step q (localLift q) = localLift q :=
  fixedPoint_eq (step q) (step_raisesPrefix q)

theorem localLift_unique (q p : Parameters k) (h : step q p = p) : p = localLift q :=
  fixedPoint_unique (step q) (step_raisesPrefix q) p h

end IntegrableSystems.Simplex.TGL2CharZero
