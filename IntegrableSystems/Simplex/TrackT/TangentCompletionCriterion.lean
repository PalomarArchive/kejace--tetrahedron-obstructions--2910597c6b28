module

public import IntegrableSystems.Simplex.TrackT.TangentCompletionJacobian
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A complete finite criterion for formal tangent completion

The original tangent-completion obligation itself forces a nonsingular row minor on the
unprescribed variables. Combining this with the explicit residual criterion removes any
supplied-pivot hypothesis. The conclusion concerns the stated finite linearized equations,
not nonlinear completion or global potential reconstruction.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.TangentCompletionCriterion

open Matrix DualNumberConsistency TangentCompletionJacobian
open scoped Classical

variable {K : Type*} [Field K]

/-- A rectangular matrix with a left inverse has a nonsingular minor using all its columns
and an injective choice of rows. The determinant expansion is multilinearity in the rows. -/
theorem exists_row_minor_of_left_inverse {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β K) (L : Matrix β α K)
    (hLA : L * A = 1) : ∃ r : β ↪ α, (A.submatrix r id).det ≠ 0 := by
  have hex : ∃ r : β → α, (A.submatrix r id).det ≠ 0 := by
    by_contra hn
    push Not at hn
    have hrows : L * A = fun i ↦ ∑ j, L i j • A j := by
      ext i k
      simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
    have hz : (L * A).det = 0 := by
      rw [hrows]
      change (detRowAlternating : (β → K) [⋀^β]→ₗ[K] K).toMultilinearMap _ = 0
      rw [MultilinearMap.map_sum]
      apply Finset.sum_eq_zero
      intro r _
      rw [MultilinearMap.map_smul_univ]
      change (∏ i, L i (r i)) * (A.submatrix r id).det = 0
      rw [hn r, mul_zero]
    rw [hLA, det_one] at hz
    exact one_ne_zero hz
  obtain ⟨r, hr⟩ := hex
  have hi : Function.Injective r := by
    intro i j hij
    apply (linearIndependent_rows_of_det_ne_zero hr).injective
    change A (r i) = A (r j)
    rw [hij]
  exact ⟨⟨r, hi⟩, hr⟩

/-- Injectivity on column vectors forces a nonsingular minor of actual rows over a field. -/
theorem exists_row_minor_of_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β K) (hA : Function.Injective A.mulVec) :
    ∃ r : β ↪ α, (A.submatrix r id).det ≠ 0 := by
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hA)
  have hmat : LinearMap.toMatrix' g * A = 1 := by
    have hm := congrArg (fun f : (β → K) →ₗ[K] (β → K) ↦ LinearMap.toMatrix' f) hg
    simpa only [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] using hm
  exact exists_row_minor_of_left_inverse A (LinearMap.toMatrix' g) hmat

variable {n m : ℕ}

/-- Uniqueness at zero prescribed data already forces injectivity of the unknown-variable
Jacobian block. This is derived from the original obligation, not an additional rank premise. -/
theorem unknownBlock_injective_of_tangentCompletion
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n)) (background : Fin n → K)
    (h : PotentialTangentCompletionObligation faces I background) :
    Function.Injective (unknownBlock (jacobian faces background) I).mulVec := by
  apply (LinearMap.ker_eq_bot
    (f := (unknownBlock (jacobian faces background) I).mulVecLin)).mp
  rw [Matrix.ker_mulVecLin_eq_bot_iff]
  intro u hu
  have hw : jacobian faces background *ᵥ assemble I 0 u = 0 := by
    rw [mulVec_split _ I]
    simp only [assemble_initial, assemble_unknown]
    change initialBlock (jacobian faces background) I *ᵥ 0 +
      unknownBlock (jacobian faces background) I *ᵥ u = 0
    rw [mulVec_zero, zero_add, hu]
  have hz := (obligation_iff_linearCompletion faces I background).mp h (0 : I → K)
  have he : assemble I 0 u = 0 := hz.unique ⟨fun i ↦ assemble_initial I 0 u i, hw⟩
    ⟨fun _ ↦ rfl, mulVec_zero _⟩
  funext i
  simpa only [assemble_unknown, Pi.zero_apply] using congrFun he i

/-- The original obligation supplies its own nonsingular pivot rows, with no rank or
cardinality hypothesis. Their number is exactly the number of unprescribed variables. -/
theorem exists_pivot_of_tangentCompletion (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (background : Fin n → K)
    (h : PotentialTangentCompletionObligation faces I background) :
    ∃ r : {i // i ∉ I} ↪ Fin m,
      (pivotBlock (jacobian faces background) I r).det ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_row_minor_of_injective (unknownBlock (jacobian faces background) I)
    (unknownBlock_injective_of_tangentCompletion faces I background h)
  exact ⟨r, hr⟩

/-- Complete finite criterion for the original formal tangent-completion obligation.
There are no supplied-pivot, rank, nonempty, or nonlinear-solvability hypotheses: a suitable
actual row minor and its vanishing residual are both necessary and sufficient. -/
theorem tangentCompletion_iff_exists_pivot (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (background : Fin n → K) :
    PotentialTangentCompletionObligation faces I background ↔
      ∃ r : {i // i ∉ I} ↪ Fin m,
        (pivotBlock (jacobian faces background) I r).det ≠ 0 ∧
          residual (jacobian faces background) I r = 0 := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := exists_pivot_of_tangentCompletion faces I background h
    exact ⟨r, hr, (tangentCompletion_iff faces I background r hr).mp h⟩
  · rintro ⟨r, hr, hs⟩
    exact (tangentCompletion_iff faces I background r hr).mpr hs

end IntegrableSystems.Simplex.TrackT.TangentCompletionCriterion
