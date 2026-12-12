module

public import IntegrableSystems.Simplex.TrackT.SecondOrderPolynomialExpansion
public import IntegrableSystems.Simplex.TrackT.TangentCompletionCriterion

/-!
# Exact second-order completion and the obstruction beyond tangent solvability

On an actual Jacobian pivot chart, second-order polynomial completion is an affine
linear system with the actual quadratic source. Its projected source is an additional
obstruction even when every first-order prescribed datum completes uniquely.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.SecondOrderCompletion

open MvPolynomial Matrix DualNumberConsistency TangentCompletionJacobian
open SecondOrderPolynomialExpansion
open scoped Classical

variable {K : Type*} [Field K] {n m : ℕ}

/-- The actual quadratic source vector of the original face polynomials. -/
def quadraticSource (faces : Fin m → MvPolynomial (Fin n) K) (b v : Fin n → K) : Fin m → K :=
  fun j ↦ quadraticCoefficient (faces j) b v

/-- Solve the actual pivot equations with prescribed second-order initial coefficients
and a forcing vector. The unknown coordinates are `-B⁻¹ (JrI a + Qr)`. -/
def forcedCompletion (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (a : I → K) (Q : Fin m → K) : Fin n → K :=
  assemble I a (-((pivotBlock J I r)⁻¹ *ᵥ (pivotInitial J I r *ᵥ a + Q ∘ r)))

/-- The forcing component left after solving the selected unknown-column equations. -/
def forcingResidual (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (Q : Fin m → K) : Fin m → K :=
  Q - unknownBlock J I *ᵥ ((pivotBlock J I r)⁻¹ *ᵥ (Q ∘ r))

@[simp] theorem forcedCompletion_initial (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (a : I → K) (Q : Fin m → K) (i : I) :
    forcedCompletion J I r a Q i = a i := by
  simp [forcedCompletion]

/-- Any solution of the selected affine equations is the explicit candidate. -/
theorem eq_forcedCompletion_of_pivot (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock J I r).det ≠ 0)
    (a : I → K) (Q : Fin m → K) (w : Fin n → K) (hi : ∀ i : I, w i = a i)
    (hw : ∀ j, (J *ᵥ w) (r j) + Q (r j) = 0) : w = forcedCompletion J I r a Q := by
  have he : pivotBlock J I r *ᵥ (fun i ↦ w i) = -(pivotInitial J I r *ᵥ a + Q ∘ r) := by
    funext j
    have hs := congrFun (mulVec_split J I w) (r j)
    rw [show (fun i : I ↦ w i) = a from funext hi] at hs
    have hh := hw j
    rw [hs] at hh
    change (pivotInitial J I r *ᵥ a) j +
      (pivotBlock J I r *ᵥ (fun i ↦ w i)) j + Q (r j) = 0 at hh
    change (pivotBlock J I r *ᵥ (fun i ↦ w i)) j =
      -((pivotInitial J I r *ᵥ a) j + Q (r j))
    linear_combination hh
  have hu := congrArg (fun u ↦ (pivotBlock J I r)⁻¹ *ᵥ u) he
  simp only [mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    one_mulVec] at hu
  funext i
  by_cases h : i ∈ I
  · simpa [forcedCompletion, assemble, h] using hi ⟨i, h⟩
  · simpa [forcedCompletion, assemble, h, mulVec_mulVec] using congrFun hu ⟨i, h⟩

/-- The full equation residual of the explicit candidate, without any pivot assumption. -/
theorem mulVec_forcedCompletion (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (a : I → K) (Q : Fin m → K) :
    J *ᵥ forcedCompletion J I r a Q + Q = residual J I r *ᵥ a + forcingResidual J I r Q := by
  rw [mulVec_split J I]
  simp only [forcedCompletion, assemble_initial, assemble_unknown]
  change initialBlock J I *ᵥ a +
    unknownBlock J I *ᵥ (-((pivotBlock J I r)⁻¹ *ᵥ (pivotInitial J I r *ᵥ a + Q ∘ r))) + Q = _
  simp only [mulVec_neg, mulVec_add, mulVec_mulVec, TangentCompletionJacobian.residual, sub_mulVec,
    forcingResidual, Matrix.mul_assoc]
  abel

/-- Sharp affine completion criterion for each prescribed datum on the actual nonsingular
pivot chart. It includes existence and uniqueness among all original coordinate vectors. -/
theorem forced_completion_iff (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock J I r).det ≠ 0)
    (a : I → K) (Q : Fin m → K) :
    (∃! w : Fin n → K, (∀ i : I, w i = a i) ∧ J *ᵥ w + Q = 0) ↔
      residual J I r *ᵥ a + forcingResidual J I r Q = 0 := by
  constructor
  · rintro ⟨w, hw, _⟩
    have he := eq_forcedCompletion_of_pivot J I r hB a Q w hw.1
      (fun j ↦ congrFun hw.2 (r j))
    rw [he, mulVec_forcedCompletion] at hw
    exact hw.2
  · intro h
    refine ⟨forcedCompletion J I r a Q, ⟨forcedCompletion_initial J I r a Q, ?_⟩, ?_⟩
    · rw [mulVec_forcedCompletion, h]
    · intro w hw
      exact eq_forcedCompletion_of_pivot J I r hB a Q w hw.1
        (fun j ↦ congrFun hw.2 (r j))

/-- At an actual solution and an actual tangent, vanishing of the original faces through
order two is exactly the forced Jacobian system. Coefficients zero and one are retained
in the left-hand predicate and discharged only by the explicit hypotheses. -/
theorem secondOrderSolves_iff_affine (faces : Fin m → MvPolynomial (Fin n) K)
    (b v w : Fin n → K) (hb : ∀ j, eval b (faces j) = 0)
    (hv : ∀ j, LinearizedRelation (faces j) b v) :
    SecondOrderSolves faces b v w ↔ jacobian faces b *ᵥ w + quadraticSource faces b v = 0 := by
  rw [secondOrderSolves_iff]
  have hv' : ∀ j, differential (faces j) b v = 0 := hv
  simp only [hb, hv', implies_true, true_and]
  exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩

/-- Exact second-order completion criterion for arbitrary finite original polynomial
faces, with actual background and tangent hypotheses and an actual nonsingular row minor. -/
theorem secondOrder_completion_iff (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (b v : Fin n → K) (hb : ∀ j, eval b (faces j) = 0)
    (hv : ∀ j, LinearizedRelation (faces j) b v)
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock (jacobian faces b) I r).det ≠ 0)
    (a : I → K) :
    (∃! w : Fin n → K, (∀ i : I, w i = a i) ∧ SecondOrderSolves faces b v w) ↔
      residual (jacobian faces b) I r *ᵥ a +
        forcingResidual (jacobian faces b) I r (quadraticSource faces b v) = 0 := by
  simp_rw [secondOrderSolves_iff_affine faces b v _ hb hv]
  exact forced_completion_iff _ I r hB a _

/-- When the complete tangent residual vanishes, the sole remaining second-order
obstruction is the projected quadratic source, independently of prescribed second-order data. -/
theorem secondOrder_completion_iff_of_residual_zero (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (b v : Fin n → K) (hb : ∀ j, eval b (faces j) = 0)
    (hv : ∀ j, LinearizedRelation (faces j) b v)
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock (jacobian faces b) I r).det ≠ 0)
    (hr : residual (jacobian faces b) I r = 0) (a : I → K) :
    (∃! w : Fin n → K, (∀ i : I, w i = a i) ∧ SecondOrderSolves faces b v w) ↔
      forcingResidual (jacobian faces b) I r (quadraticSource faces b v) = 0 := by
  rw [secondOrder_completion_iff faces I b v hb hv r hB a, hr, zero_mulVec, zero_add]

/-- The original complete tangent obligation supplies a genuine pivot for the exact
second-order test. No rank, supplied pivot, or nonempty index premise is added. -/
theorem exists_secondOrder_criterion_of_tangentCompletion
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n)) (b v : Fin n → K)
    (hb : ∀ j, eval b (faces j) = 0) (hv : ∀ j, LinearizedRelation (faces j) b v)
    (hT : PotentialTangentCompletionObligation faces I b) :
    ∃ r : {i // i ∉ I} ↪ Fin m,
      (pivotBlock (jacobian faces b) I r).det ≠ 0 ∧
      residual (jacobian faces b) I r = 0 ∧
      ∀ a : I → K,
        (∃! w : Fin n → K, (∀ i : I, w i = a i) ∧ SecondOrderSolves faces b v w) ↔
          forcingResidual (jacobian faces b) I r (quadraticSource faces b v) = 0 := by
  obtain ⟨r, hB, hr⟩ :=
    (TangentCompletionCriterion.tangentCompletion_iff_exists_pivot faces I b).mp hT
  exact ⟨r, hB, hr, secondOrder_completion_iff_of_residual_zero faces I b v hb hv r hB hr⟩

/-- An overdetermined nonlinear system whose two first-order equations agree at zero. -/
def obstructedFaces : Fin 2 → MvPolynomial (Fin 2) K := ![X 1 - X 0 ^ 2, X 1]

/-- The zero background solves both original nonlinear equations. -/
theorem obstructed_background : ∀ j, eval (0 : Fin 2 → K) (obstructedFaces j) = 0 := by
  intro j
  fin_cases j <;> simp [obstructedFaces]

/-- The original complete first-order obligation holds for every prescribed initial
variation, over every field. Its unique completion sets the second coordinate to zero. -/
theorem obstructed_tangentCompletion :
    PotentialTangentCompletionObligation (obstructedFaces (K := K)) (firstInitial 1) 0 := by
  intro prescribed
  refine ⟨![prescribed 0, 0], ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by simpa [firstInitial] using hi
    subst i
    rfl
  · intro j
    fin_cases j <;>
      simp [LinearizedRelation, obstructedFaces, Fin.sum_univ_two, Pi.single_apply]
  · intro w hw
    have hx := hw.1 0 (by simp [firstInitial])
    have hy := hw.2 1
    simp [LinearizedRelation, obstructedFaces, Pi.single_apply] at hy
    funext i
    fin_cases i <;> simp [hx, hy]

/-- The first-order input `x=ε,y=0` is an actual tangent to both original equations. -/
theorem obstructed_firstOrder :
    ∀ j, LinearizedRelation (obstructedFaces (K := K) j) 0 ![1, 0] := by
  intro j
  fin_cases j <;>
    simp [LinearizedRelation, obstructedFaces, Fin.sum_univ_two, Pi.single_apply]

/-- Despite full first-order unique completion, this actual tangent has no extension
through order two, even with unrestricted second-order initial coefficients. -/
theorem obstructed_no_secondOrder :
    ¬ ∃ w : Fin 2 → K, SecondOrderSolves obstructedFaces 0 ![1, 0] w := by
  rintro ⟨w, hw⟩
  have h0 := (secondOrderSolves_iff _ _ _ _).mp hw |>.2.2 0
  have h1 := (secondOrderSolves_iff _ _ _ _).mp hw |>.2.2 1
  norm_num [obstructedFaces, differential, quadraticCoefficient, seriesInput,
    Fin.sum_univ_two, pderiv_pow, Pi.single_apply] at h0 h1
  exact one_ne_zero (by linear_combination h1 - h0)

end IntegrableSystems.Simplex.TrackT.SecondOrderCompletion
