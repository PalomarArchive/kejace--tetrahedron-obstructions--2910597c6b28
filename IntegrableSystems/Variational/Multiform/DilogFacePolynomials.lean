module

public import IntegrableSystems.Variational.Multiform.BKPCompletionPolynomials
public import IntegrableSystems.Variational.Multiform.DilogHessianFactorization
public import IntegrableSystems.Variational.Multiform.DilogCubeVariation

/-!
# Literal face indexing and scaled opposite-product polynomials

The polynomial face products use exactly the existing lower/upper vertex
ordering. Their evaluated binomials differ from the analytic chart binomials
by the nonzero squared completion pivot.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.Multiform.DilogFacePolynomials

open MvPolynomial OppositePairThreeForm BKPCompletionCurves BKPCompletionPolynomials
  DilogOppositePairVariation DilogCubeVariation

/-- The literal sixteen-vertex index of each existing lower or upper face coordinate. -/
def faceVertex (i : Fin 4) (b : Bool) : Fin 8 → Fin 16 :=
  if b then
    ![![4, 7, 9, 10, 12, 13, 14, 15],
      ![3, 6, 8, 10, 11, 13, 14, 15],
      ![2, 5, 8, 9, 11, 12, 14, 15],
      ![1, 5, 6, 7, 11, 12, 13, 15]] i
  else
    ![![0, 1, 2, 3, 5, 6, 8, 11],
      ![0, 1, 2, 4, 5, 7, 9, 12],
      ![0, 1, 3, 4, 6, 7, 10, 13],
      ![0, 2, 3, 4, 8, 9, 10, 14]] i

/-- The scaled polynomial vertices of an actual oriented face. -/
def scaledFace (i : Fin 4) (b : Bool) (k : Fin 8) : Poly :=
  scaledVertex (faceVertex i b k)

/-- The polynomial opposite product in the existing four-pair ordering. -/
def oppositeProductPoly (i : Fin 4) (b : Bool) (a : Fin 4) : Poly :=
  scaledFace i b (oppositePair a).1 * scaledFace i b (oppositePair a).2

/-- First product in one of the six ordered product pairs. -/
def pairA (i : Fin 4) (b : Bool) (p : Fin 6) : Poly :=
  oppositeProductPoly i b (productPair p).1

/-- Second product in one of the six ordered product pairs. -/
def pairB (i : Fin 4) (b : Bool) (p : Fin 6) : Poly :=
  oppositeProductPoly i b (productPair p).2

/-- The exact polynomial corresponding to the signed analytic binomial. -/
def pairBinomial (i : Fin 4) (b : Bool) (p : Fin 6) (s : Fin 2) : Poly :=
  pairB i b p - C (pairSign s) * pairA i b p

/-- Denominator of the factored rational dilogarithmic corner tangent. -/
def pairDenominator (i : Fin 4) (b : Bool) (p : Fin 6) (s : Fin 2) : Poly :=
  pairBinomial i b p s * pairA i b p * pairB i b p

/-- The new index map is exactly the existing face restriction, coordinate by coordinate. -/
theorem faceRestriction_eq (f : CubeField ℝ) (i : Fin 4) (b : Bool) (k : Fin 8) :
    faceRestriction i b f k = f (faceVertex i b k) := by
  cases b <;> fin_cases i <;> fin_cases k <;> rfl

/-- Every polynomial face coordinate evaluates to pivot times its actual completed coordinate. -/
theorem eval_scaledFace (z : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (i : Fin 4) (b : Bool) (k : Fin 8) :
    eval z (scaledFace i b k) = z 0 * faceRestriction i b (completion z) k := by
  simp only [scaledFace, eval_scaledVertex z hz, faceRestriction_eq]

/-- Every polynomial opposite product evaluates to squared pivot times the actual face product. -/
theorem eval_oppositeProductPoly (z : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (i : Fin 4) (b : Bool) (a : Fin 4) :
    eval z (oppositeProductPoly i b a) =
      (z 0) ^ 2 * oppositeProduct (faceRestriction i b (completion z)) a := by
  simp only [oppositeProductPoly, map_mul, eval_scaledFace z hz, oppositeProduct]
  ring

/-- The polynomial signed binomial has exactly the analytic chart divisor, up to squared pivot. -/
theorem eval_pairBinomial (z : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (i : Fin 4) (b : Bool) (p : Fin 6) (s : Fin 2) :
    eval z (pairBinomial i b p s) = (z 0) ^ 2 *
      (oppositeProduct (faceRestriction i b (completion z)) (productPair p).2 -
        pairSign s * oppositeProduct (faceRestriction i b (completion z)) (productPair p).1) := by
  simp only [pairBinomial, pairA, pairB, map_sub, map_mul, eval_C,
    eval_oppositeProductPoly z hz]
  ring

/-- All polynomial opposite products are nonzero on the existing pivot and regular cube chart. -/
theorem eval_oppositeProductPoly_ne_zero (z : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (hf : CubeRegular (completion z)) (i : Fin 4) (b : Bool) (a : Fin 4) :
    eval z (oppositeProductPoly i b a) ≠ 0 := by
  rw [eval_oppositeProductPoly z hz]
  apply mul_ne_zero (pow_ne_zero 2 hz)
  exact mul_ne_zero ((hf i b).1 _) ((hf i b).1 _)

/-- The exact analytic binomial controls give nonzero evaluation of every polynomial binomial. -/
theorem eval_pairBinomial_ne_zero (z : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (hf : CubeRegular (completion z)) (i : Fin 4) (b : Bool) (p : Fin 6) (s : Fin 2) :
    eval z (pairBinomial i b p s) ≠ 0 := by
  rw [eval_pairBinomial z hz]
  exact mul_ne_zero (pow_ne_zero 2 hz) ((hf i b).2 p s)

/-- All proposed dilogarithmic polynomial denominators are nonzero on the original analytic chart. -/
theorem eval_pairDenominator_ne_zero (z : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (hf : CubeRegular (completion z)) (i : Fin 4) (b : Bool) (p : Fin 6) (s : Fin 2) :
    eval z (pairDenominator i b p s) ≠ 0 := by
  simp only [pairDenominator, map_mul]
  exact mul_ne_zero
    (mul_ne_zero (eval_pairBinomial_ne_zero z hz hf i b p s)
      (eval_oppositeProductPoly_ne_zero z hz hf i b (productPair p).1))
    (eval_oppositeProductPoly_ne_zero z hz hf i b (productPair p).2)

end IntegrableSystems.Variational.Multiform.DilogFacePolynomials
