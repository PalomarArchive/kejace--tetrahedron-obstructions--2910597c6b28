module

public import IntegrableSystems.Variational.Multiform.BKPCompletionCurves
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Polynomial numerators of the actual BKP completion and logarithmic velocities

The sixteen scaled vertices have the common pivot denominator X₀. Their formal
partial derivatives are matched to the already proved actual completion
derivative; no new tangent interpretation is assumed.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.Multiform.BKPCompletionPolynomials

open MvPolynomial OppositePairThreeForm BKPCompletionCurves

/-- The eleven-variable real polynomial ring for the actual initial data. -/
abbrev Poly := MvPolynomial (Fin 11) ℝ

/-- The completion pivot as a polynomial. -/
def pivot : Poly := X 0

/-- The five literal polynomial numerators in the existing completion order. -/
def numeratorPoly : Fin 5 → Poly :=
  ![X 1 * X 8 - X 2 * X 6 + X 3 * X 5,
    X 1 * X 9 - X 2 * X 7 + X 4 * X 5,
    X 1 * X 10 - X 3 * X 7 + X 4 * X 6,
    X 2 * X 10 - X 3 * X 9 + X 4 * X 8,
    X 5 * X 10 - X 6 * X 9 + X 7 * X 8]

/-- Sixteen polynomial vertices, with the common pivot denominator removed. -/
def scaledVertex : Fin 16 → Poly :=
  ![pivot * X 0, pivot * X 1, pivot * X 2, pivot * X 3,
    pivot * X 4, pivot * X 5, pivot * X 6, pivot * X 7,
    pivot * X 8, pivot * X 9, pivot * X 10,
    numeratorPoly 0, numeratorPoly 1, numeratorPoly 2, numeratorPoly 3, numeratorPoly 4]

/-- Numerator of an ordinary coordinate velocity after its common squared pivot denominator. -/
def velocityNumerator (i : Fin 16) (j : Fin 11) : Poly :=
  pivot * pderiv j (scaledVertex i) -
    C ((Pi.single j (1 : ℝ) : Fin 11 → ℝ) 0) * scaledVertex i

/-- Denominator of the corresponding logarithmic coordinate velocity. -/
def logDenominator (i : Fin 16) : Poly := pivot * scaledVertex i

/-- The polynomial pivot evaluates to the actual first input. -/
theorem eval_pivot (z : Fin 11 → ℝ) : eval z pivot = z 0 := by
  simp [pivot]

/-- Each literal polynomial numerator evaluates to the existing completion numerator. -/
theorem eval_numeratorPoly (z : Fin 11 → ℝ) (k : Fin 5) :
    eval z (numeratorPoly k) = numerator z k := by
  fin_cases k <;> simp [numeratorPoly, numerator]

/-- Formal differentiation of a coordinate evaluates to its actual basis-direction coefficient. -/
theorem eval_coordinate_partial (z : Fin 11 → ℝ) (j k : Fin 11) :
    eval z (pderiv j (X k : Poly)) = (Pi.single j (1 : ℝ) : Fin 11 → ℝ) k := by
  by_cases h : j = k
  · subst k
    simp
  · simp [pderiv_X, Ne.symm h]

/-- Formal partial derivatives match the already established polarized numerator derivative. -/
theorem eval_numeratorPoly_partial (z : Fin 11 → ℝ) (j : Fin 11) (k : Fin 5) :
    eval z (pderiv j (numeratorPoly k)) =
      numeratorVariation z (Pi.single j 1) k := by
  fin_cases k
  all_goals dsimp only [numeratorPoly, numeratorVariation, numerator]
  all_goals simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals simp only [map_add, map_sub, pderiv_mul, map_mul,
    eval_X, eval_coordinate_partial, Pi.add_apply]
  all_goals ring

/-- The actual rational completion is the scaled polynomial vertex divided by its common pivot. -/
theorem completion_eq_div_scaledVertex (z : Fin 11 → ℝ) (hz : z 0 ≠ 0) (i : Fin 16) :
    completion z i = eval z (scaledVertex i) / z 0 := by
  fin_cases i <;>
    simp [scaledVertex, pivot, numeratorPoly, completion, numerator, hz]

/-- Exact common-pivot clearing for every actual completed vertex. -/
theorem eval_scaledVertex (z : Fin 11 → ℝ) (hz : z 0 ≠ 0) (i : Fin 16) :
    eval z (scaledVertex i) = z 0 * completion z i := by
  have he := (eq_div_iff hz).mp (completion_eq_div_scaledVertex z hz i)
  simpa only [mul_comm] using he.symm

/-- The polynomial velocity numerator is exactly the already proved ordinary completion derivative. -/
theorem completionDerivative_eq_fraction
    (z : Fin 11 → ℝ) (hz : z 0 ≠ 0) (j : Fin 11) (i : Fin 16) :
    completionDerivative z (Pi.single j 1) i =
      eval z (velocityNumerator i j) / (z 0) ^ 2 := by
  fin_cases i
  all_goals dsimp only [velocityNumerator, scaledVertex, completionDerivative]
  all_goals simp only [Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals simp only [map_sub, map_mul, map_add, eval_C,
    pderiv_mul, eval_coordinate_partial, eval_numeratorPoly_partial,
    eval_numeratorPoly, pivot, eval_X]
  all_goals field_simp [hz]
  all_goals ring

/-- The total rational logarithmic tangent has the displayed polynomial numerator and denominator. -/
theorem logTangent_eq_fraction
    (z : Fin 11 → ℝ) (hz : z 0 ≠ 0) (j : Fin 11) (i : Fin 16) :
    logTangent z (Pi.single j 1) i =
      eval z (velocityNumerator i j) / eval z (logDenominator i) := by
  simp only [logTangent, completionDerivative_eq_fraction z hz j i,
    completion_eq_div_scaledVertex z hz i, logDenominator, map_mul, eval_pivot]
  rw [div_div_div_comm, pow_two, mul_div_cancel_right₀ _ hz, div_div]
  rw [mul_comm (eval z (scaledVertex i)) (z 0)]

/-- Full support and the pivot chart make every scaled polynomial vertex nonzero. -/
theorem eval_scaledVertex_ne_zero
    (z : Fin 11 → ℝ) (hz : z 0 ≠ 0) (hf : FullSupport (completion z)) (i : Fin 16) :
    eval z (scaledVertex i) ≠ 0 := by
  rw [eval_scaledVertex z hz i]
  exact mul_ne_zero hz (hf i)

/-- The actual logarithmic denominators are nonzero on the full-support pivot chart. -/
theorem eval_logDenominator_ne_zero
    (z : Fin 11 → ℝ) (hz : z 0 ≠ 0) (hf : FullSupport (completion z)) (i : Fin 16) :
    eval z (logDenominator i) ≠ 0 := by
  simp only [logDenominator, map_mul, eval_pivot]
  exact mul_ne_zero hz (eval_scaledVertex_ne_zero z hz hf i)

end IntegrableSystems.Variational.Multiform.BKPCompletionPolynomials
