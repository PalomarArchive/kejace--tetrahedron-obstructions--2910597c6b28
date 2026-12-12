module

public import IntegrableSystems.Simplex.TrackT.PolynomialDifferentialTetrahedron
public import IntegrableSystems.Simplex.TrackT.CommutingLocalControl
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

/-!
# A finite-field obstruction to scalar-to-tangent tetrahedron lifting

Over every finite field, a polynomial map can represent the identity function
while its formal derivative is any prescribed constant matrix. Choosing the swap
of the first and last coordinates gives a scalar tetrahedron map whose actual full
tangent map fails the tetrahedron equation at an explicit six-coordinate state.
Thus infinitude cannot simply be dropped from the proved polynomial lifting theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FiniteFieldTangentObstruction

open MvPolynomial Matrix RefactorizationPrinciple GroupTetrahedronMaps LinearTetrahedron

noncomputable section

variable {K : Type*} [Field K] [Fintype K]
variable {σ : Type*} [Fintype σ]

/-- A polynomial presentation of the identity function over any finite field
whose formal derivative is the prescribed constant matrix. -/
def frobeniusIdentity (M : Matrix σ σ K) (i : σ) : MvPolynomial σ K :=
  X i ^ Fintype.card K + ∑ j, C (M i j) * (X j - X j ^ Fintype.card K)

/-- Every matrix gives exactly the same scalar identity function. -/
theorem eval_frobeniusIdentity (M : Matrix σ σ K) (x : σ → K) (i : σ) :
    eval x (frobeniusIdentity M i) = x i := by
  simp [frobeniusIdentity, FiniteField.pow_card]

omit [Fintype σ] in
private theorem pderiv_cardPow [DecidableEq σ] (i j : σ) :
    pderiv j ((X i : MvPolynomial σ K) ^ Fintype.card K) = 0 := by
  have hcard : (Fintype.card K : MvPolynomial σ K) = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K), FiniteField.cast_card_eq_zero, map_zero]
  rw [pderiv_pow, hcard]
  simp

/-- The formal derivative of that scalar identity presentation is exactly the chosen
matrix, as a polynomial identity rather than merely an equality after evaluation. -/
theorem pderiv_frobeniusIdentity [DecidableEq σ] (M : Matrix σ σ K) (i j : σ) :
    pderiv j (frobeniusIdentity M i) = C (M i j) := by
  simp only [frobeniusIdentity, map_add, map_sum, pderiv_C_mul, map_sub,
    pderiv_cardPow, zero_add, sub_zero]
  simp [pderiv_X, Pi.single_apply]

/-- The first/last swap matrix fixes the middle variation. -/
def swapMatrix : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- The swap-derivative counterexample over every finite field. -/
def counterPolynomials : Fin 3 → MvPolynomial (Fin 3) K :=
  frobeniusIdentity swapMatrix

/-- The counterexample polynomial triple is pointwise the scalar identity map. -/
theorem polynomialMap_counter : polynomialMap (counterPolynomials (K := K)) = id := by
  funext q
  simp [polynomialMap, counterPolynomials, eval_frobeniusIdentity]

/-- Its formal Jacobian swaps the outer coordinates at every actual background. -/
theorem jacobian_counter (q : Triple K) :
    jacobian counterPolynomials q = swapMatrix := by
  ext i j
  simp [jacobian, counterPolynomials, pderiv_frobeniusIdentity]

/-- The original full tangent update preserves each background coordinate and swaps
the outer variations. It is computed from the actual formal Jacobian at that background. -/
theorem tangentMap_counter (q : Triple (K × K)) :
    tangentMap counterPolynomials q =
      ((q.1.1, q.2.2.2), (q.2.1.1, q.2.1.2), (q.2.2.1, q.1.2)) := by
  simp [tangentMap, polynomialMap_counter, jacobian_counter, linearMap,
    swapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The scalar tetrahedron hypothesis holds at every input, since the scalar map is identity. -/
theorem scalar_tetrahedron : IsTetrahedronMap (polynomialMap (counterPolynomials (K := K))) := by
  rw [polynomialMap_counter]
  exact CommutingLocalControl.isTetrahedronMap_id

/-- Six actual tangent inputs with zero background and one nonzero variation. -/
def witness : State (K × K) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]

/-- The two original four-step tangent paths have different first variations. -/
theorem witness_paths :
    (leftPath (tangentMap (counterPolynomials (K := K))) witness 0).2 = 0 ∧
      (rightPath (tangentMap (counterPolynomials (K := K))) witness 0).2 = 1 := by
  norm_num [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, witness, tangentMap_counter]

/-- The actual full tangent map fails the tetrahedron equation. -/
theorem not_tangent_tetrahedron : ¬ IsTetrahedronMap (tangentMap (counterPolynomials (K := K))) := by
  intro h
  have he := congrArg (fun s : State (K × K) ↦ (s 0).2) (h witness)
  rw [witness_paths.1, witness_paths.2] at he
  exact zero_ne_one he

/-- Dropping infinitude from the original scalar-polynomial-to-full-tangent implication
is false over every finite field. This uses the existing scalar and tangent APIs without
an auxiliary relation. -/
theorem not_all_scalar_tetrahedron_lift :
    ¬ ∀ P : Fin 3 → MvPolynomial (Fin 3) K,
      IsTetrahedronMap (polynomialMap P) → IsTetrahedronMap (tangentMap P) :=
  fun h ↦ not_tangent_tetrahedron (h counterPolynomials scalar_tetrahedron)

/-- The two-element field gives an immediate explicit quadratic control. -/
theorem counterPolynomials_f2 :
    counterPolynomials (K := ZMod 2) =
      ![X 0 ^ 2 + X 2 - X 2 ^ 2, X 1, X 2 ^ 2 + X 0 - X 0 ^ 2] := by
  funext i
  fin_cases i <;>
    simp [counterPolynomials, frobeniusIdentity, swapMatrix, Fin.sum_univ_three] <;> ring

end

end IntegrableSystems.Simplex.TrackT.FiniteFieldTangentObstruction
