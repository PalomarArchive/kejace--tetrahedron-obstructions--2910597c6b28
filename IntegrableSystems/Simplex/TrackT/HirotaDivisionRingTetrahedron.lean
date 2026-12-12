module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingFactorization
public import Mathlib.Algebra.Group.Opposite

/-!
# The ordered Hirota tetrahedron identity on its actual path domain

Doliwa--Kashaev, arXiv:2005.11840, §2.2, Proposition 2.3, equation (2.9).
The source local matrix orientation is transported through the multiplicative
opposite monoid, without transposing noncommuting matrix entries. Every actual
local call has the existing explicit nonzero chart. No formula is identified
with its ordered inverse, and no scalar lattice consistency is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingTetrahedron

open RefactorizationPrinciple HirotaCompanionCharts HirotaDivisionRingFactorization

variable {K : Type*} [DivisionRing K]

/-- Opposite multiplication aligns the source Lax equation with the generic principle. -/
def opFactor (i : Fin 6) (y : K) : (Matrix (Fin 4) (Fin 4) K)ᵐᵒᵖ :=
  MulOpposite.op (factor i y)

/-- The three actual pairs of disjoint coordinate-plane factors commute. -/
theorem disjointCommute : DisjointCommute (opFactor (K := K)) := by
  constructor <;> intro x y
  all_goals
    change _ * _ = _ * _
    apply MulOpposite.unop_injective
    simp only [opFactor, MulOpposite.unop_mul, MulOpposite.unop_op]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [factor, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The literal ordered map gives all four required embedded local refactorizations. -/
theorem refactorizes : Refactorizes (opFactor (K := K)) original OriginalChart := by
  constructor <;> intro q h
  all_goals
    obtain ⟨h1, h2, h3⟩ := HirotaDivisionRingLax.local_relation q h.2.2.2
    unfold LocalRefactorization
    apply MulOpposite.unop_injective
    simp only [opFactor, MulOpposite.unop_mul, MulOpposite.unop_op]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [factor, Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals first
      | exact h1.symm
      | exact h2.symm
      | exact h3.symm
      | exact (add_comm _ _).trans h2.symm
      | exact h3.symm.trans (add_comm _ _)

/-- Unwrapping the canonical opposite-monoid product gives the source reverse product. -/
theorem canonical_unop (s : State K) :
    MulOpposite.unop (canonicalProduct opFactor s) = reverseProduct factor s := by
  simp [canonicalProduct, reverseProduct, word, opFactor, mul_assoc]

/-- The generic principle's actual product is injective on the verified three-pivot chart. -/
theorem canonical_injOn : Set.InjOn (canonicalProduct (opFactor (K := K)))
    {s | Regular s} := by
  intro s hs t _ h
  apply reverse_parameters_eq s t hs
  simpa only [canonical_unop] using congrArg MulOpposite.unop h

/-- Actual left calls three and four supply the three endpoint factorization pivots. -/
theorem left_regular (s : State K) (h : PathsDomain original OriginalChart s) :
    Regular (leftPath original s) := by
  have h3 := HirotaDivisionRingLocal.original_preserves (leftInputs original s 2) (h 2).1
  have h4 := HirotaDivisionRingLocal.original_preserves (leftInputs original s 3) (h 3).1
  refine ⟨?_, ?_, ?_⟩
  · simpa [leftPath, leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple] using h3.1
  · simpa [leftPath, leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple] using h3.2.1
  · simpa [leftPath, leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple] using h4.2.1

/-- Actual right calls three and four supply the three endpoint factorization pivots. -/
theorem right_regular (s : State K) (h : PathsDomain original OriginalChart s) :
    Regular (rightPath original s) := by
  have h3 := HirotaDivisionRingLocal.original_preserves (rightInputs original s 2) (h 2).2
  have h4 := HirotaDivisionRingLocal.original_preserves (rightInputs original s 3) (h 3).2
  refine ⟨?_, ?_, ?_⟩
  · simpa [rightPath, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple] using h4.2.1
  · simpa [rightPath, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple] using h3.2.1
  · simpa [rightPath, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple] using h3.2.2.1

/-- The ordinary ordered Hirota tetrahedron identity on the actual eight-call chart. -/
theorem tetrahedron (s : State K) (h : PathsDomain original OriginalChart s) :
    leftPath original s = rightPath original s :=
  tetrahedron_of_refactorization disjointCommute refactorizes {s | Regular s}
    canonical_injOn s h (left_regular s h) (right_regular s h)

/-- The all-ones rational input gives a concrete nonempty actual domain for the identity. -/
theorem rational_control :
    PathsDomain original OriginalChart (![1, 1, 1, 1, 1, 1] : State ℚ) ∧
      leftPath original (![1, 1, 1, 1, 1, 1] : State ℚ) =
        rightPath original (![1, 1, 1, 1, 1, 1] : State ℚ) := by
  have h : PathsDomain original OriginalChart (![1, 1, 1, 1, 1, 1] : State ℚ) := by
    intro i
    fin_cases i <;>
      norm_num [PathsDomain, leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄,
        step₂₃₄, onTriple, readTriple, OriginalChart, original]
  exact ⟨h, tetrahedron _ h⟩

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingTetrahedron
