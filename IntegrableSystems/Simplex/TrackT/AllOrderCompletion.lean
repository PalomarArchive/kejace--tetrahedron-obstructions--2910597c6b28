module

public import IntegrableSystems.Simplex.TrackT.AllOrderPolynomialExpansion
public import IntegrableSystems.Simplex.TrackT.SecondOrderCompletion

/-!
# Exact nonlinear extension criteria at every finite formal order

The actual order coefficient is a forcing vector for the same background Jacobian.
All original lower equations remain part of the extension predicate. On an actual
square nonsingular unknown-column system, every prescribed next coefficient has a
unique extension; overdetermined systems retain the full projected forcing obstruction.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.AllOrderCompletion

open MvPolynomial Matrix DualNumberConsistency TangentCompletionJacobian
open AllOrderPolynomialExpansion SecondOrderCompletion
open scoped Classical

variable {K : Type*} [Field K] {n m : ℕ}

/-- At an actual lower-order solution, extending through the next order is precisely
the affine Jacobian system with its actual coefficient as forcing. -/
theorem extension_iff_affine (N : ℕ) (hN : 0 < N)
    (faces : Fin m → MvPolynomial (Fin n) K) (x : Fin n → PowerSeries K)
    (hl : SolvesThrough (N - 1) faces x) (w : Fin n → K) :
    SolvesThrough N faces (raiseOrder N x w) ↔
      jacobian faces (PowerSeries.constantCoeff ∘ x) *ᵥ w + orderSource N faces x = 0 := by
  rw [solvesThrough_raiseOrder_iff N hN, and_iff_right hl]
  constructor
  · intro h
    funext j
    exact (add_comm _ _).trans (h j)
  · intro h j
    exact (add_comm _ _).trans (congrFun h j)

/-- Sharp all-order extension criterion on an actual unknown-column pivot. The prescribed
data are increments to the next input coefficient; every lower original equation is retained. -/
theorem unique_extension_iff (N : ℕ) (hN : 0 < N)
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n))
    (x : Fin n → PowerSeries K) (hl : SolvesThrough (N - 1) faces x)
    (r : {i // i ∉ I} → Fin m)
    (hB : (pivotBlock (jacobian faces (PowerSeries.constantCoeff ∘ x)) I r).det ≠ 0)
    (a : I → K) :
    (∃! w : Fin n → K, (∀ i : I, w i = a i) ∧
      SolvesThrough N faces (raiseOrder N x w)) ↔
      residual (jacobian faces (PowerSeries.constantCoeff ∘ x)) I r *ᵥ a +
        forcingResidual (jacobian faces (PowerSeries.constantCoeff ∘ x)) I r
          (orderSource N faces x) = 0 := by
  simp_rw [extension_iff_affine N hN faces x hl]
  exact forced_completion_iff _ I r hB a _

/-- The original tangent obligation supplies an actual pivot, and leaves exactly the
projected order coefficient as the next nonlinear obstruction. -/
theorem exists_extension_criterion_of_tangentCompletion (N : ℕ) (hN : 0 < N)
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n))
    (x : Fin n → PowerSeries K) (hl : SolvesThrough (N - 1) faces x)
    (hT : PotentialTangentCompletionObligation faces I (PowerSeries.constantCoeff ∘ x)) :
    ∃ r : {i // i ∉ I} ↪ Fin m,
      (pivotBlock (jacobian faces (PowerSeries.constantCoeff ∘ x)) I r).det ≠ 0 ∧
      ∀ a : I → K,
        (∃! w : Fin n → K, (∀ i : I, w i = a i) ∧
          SolvesThrough N faces (raiseOrder N x w)) ↔
          forcingResidual (jacobian faces (PowerSeries.constantCoeff ∘ x)) I r
            (orderSource N faces x) = 0 := by
  obtain ⟨r, hB, hr⟩ := (TangentCompletionCriterion.tangentCompletion_iff_exists_pivot
    faces I (PowerSeries.constantCoeff ∘ x)).mp hT
  refine ⟨r, hB, fun a ↦ ?_⟩
  rw [unique_extension_iff N hN faces I x hl r hB a, hr, zero_mulVec, zero_add]

/-- In a square system whose selected rows exhaust all equations, every affine forcing
has one and only one completion. No compatibility condition is left over. -/
theorem square_forced_completion (J : Matrix (Fin m) (Fin n) K) (I : Set (Fin n))
    (r : {i // i ∉ I} ≃ Fin m) (hB : (pivotBlock J I r).det ≠ 0)
    (a : I → K) (Q : Fin m → K) :
    ∃! w : Fin n → K, (∀ i : I, w i = a i) ∧ J *ᵥ w + Q = 0 := by
  have hp : ∀ j, (J *ᵥ forcedCompletion J I r a Q) (r j) + Q (r j) = 0 := by
    intro j
    rw [mulVec_split J I]
    simp only [forcedCompletion, assemble_initial, assemble_unknown]
    change ((pivotInitial J I r *ᵥ a) +
      pivotBlock J I r *ᵥ (-((pivotBlock J I r)⁻¹ *ᵥ
        (pivotInitial J I r *ᵥ a + Q ∘ r))) + Q ∘ r) j = 0
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), one_mulVec]
    simp
  refine ⟨forcedCompletion J I r a Q, ⟨forcedCompletion_initial J I r a Q, ?_⟩, ?_⟩
  · funext j
    simpa using hp (r.symm j)
  · intro w hw
    exact eq_forcedCompletion_of_pivot J I r hB a Q w hw.1
      (fun j ↦ congrFun hw.2 (r j))

/-- Every actual solution through order `N-1` has a unique prescribed order-`N`
extension when the original unknown-column Jacobian is square nonsingular. -/
theorem square_unique_extension (N : ℕ) (hN : 0 < N)
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n))
    (x : Fin n → PowerSeries K) (hl : SolvesThrough (N - 1) faces x)
    (r : {i // i ∉ I} ≃ Fin m)
    (hB : (pivotBlock (jacobian faces (PowerSeries.constantCoeff ∘ x)) I r).det ≠ 0)
    (a : I → K) :
    ∃! w : Fin n → K, (∀ i : I, w i = a i) ∧ SolvesThrough N faces (raiseOrder N x w) := by
  simp_rw [extension_iff_affine N hN faces x hl]
  exact square_forced_completion _ I r hB a _

end IntegrableSystems.Simplex.TrackT.AllOrderCompletion
