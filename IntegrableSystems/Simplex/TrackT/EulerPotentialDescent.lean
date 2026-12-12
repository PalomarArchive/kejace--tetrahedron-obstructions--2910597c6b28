module

public import IntegrableSystems.Simplex.TrackT.EulerPotentialConverse
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exact field descent and real inequalities for corrected Euler potentials

The four independent cosine ratios and three sine complements give the exact obstruction
to realizing a prescribed regular signed branch over its original field. Over the reals
this becomes four strict positivity conditions and three upper bounds. Zero sine values
are allowed, and the prescribed branch variable is preserved.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.EulerPotentialDescent

open EulerPotentialBridge EulerPotentialSolution EulerPotentialConverse

variable {K : Type*} [Field K]

/-- The independent squared cosines, in the order `(c₀²,c₁²,c₂²,c₄²)`. -/
def cosineRatios (e : Fin 3 → K) (τ : Fin 8 → K) : Fin 4 → K :=
  ![e 2 * τ 0 * τ 4 / (τ 1 * τ 2), e 1 * τ 2 * τ 7 / (τ 4 * τ 6),
    e 0 * τ 0 * τ 6 / (τ 2 * τ 3), e 1 * τ 0 * τ 5 / (τ 1 * τ 3)]

/-- Seven square conditions over the original field, with zero sine complements allowed. -/
def SquareConditions (e : Fin 3 → K) (τ : Fin 8 → K) : Prop :=
  (∀ i, IsSquare (cosineRatios e τ i)) ∧ IsSquare (1 - cosineRatios e τ 0) ∧
    IsSquare (1 - cosineRatios e τ 2) ∧ IsSquare (1 - cosineRatios e τ 3)

/-- A full realization of the corrected Euler data with the prescribed signed branch. -/
def SignedEulerRealization (e : Fin 3 → K) (τ : Fin 8 → K) (H : K) : Prop :=
  ∃ C S : Fin 6 → K, RotationCoordinates C S ∧ CorrectedRatios e τ C ∧
    EulerMatrices C S ∧ branchWitness τ S = H

/-- The four ratio values are nonzero on the original potential chart. -/
theorem cosineRatios_ne_zero {e : Fin 3 → K} {τ : Fin 8 → K} (hr : Regular e τ)
    (i : Fin 4) : cosineRatios e τ i ≠ 0 := by
  fin_cases i <;> simp [cosineRatios, hr.1, hr.2]

/-- The corrected ratios identify the four selected cosine squares literally. -/
theorem cosineRatios_eq_squares {e : Fin 3 → K} {τ : Fin 8 → K} {C : Fin 6 → K}
    (hr : CorrectedRatios e τ C) : cosineRatios e τ = ![C 0^2, C 1^2, C 2^2, C 4^2] := by
  funext i
  fin_cases i
  · exact hr.2.2.1.symm
  · exact hr.2.2.2.2.1.symm
  · exact hr.1.symm
  · exact hr.2.1.symm

/-- All seven square conditions are necessary already for the rotation and ratio equations. -/
theorem squareConditions_of_rotations {e : Fin 3 → K} {τ : Fin 8 → K} {C S : Fin 6 → K}
    (hrot : RotationCoordinates C S) (hratio : CorrectedRatios e τ C) :
    SquareConditions e τ := by
  have hs (i : Fin 6) : IsSquare (1 - C i^2) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨S i, ?_⟩
    linear_combination -hrot i
  rw [SquareConditions, cosineRatios_eq_squares hratio]
  refine ⟨?_, hs 0, hs 2, hs 4⟩
  intro i
  fin_cases i <;> exact IsSquare.sq _

/-- Supplied sine roots can always be signed to realize the prescribed branch. Equality of
the squared products suffices even when the product vanishes or the field has characteristic two. -/
theorem signed_sines_of_squares (T a c d H : K)
    (hu : IsSquare (1 - a^2)) (hv : IsSquare (1 - c^2)) (hw : IsSquare (1 - d^2))
    (hH : H^2 = T^2 * (1 - a^2) * (1 - c^2) * (1 - d^2)) :
    ∃ u v w : K, (a^2 + u^2 = 1) ∧ (c^2 + v^2 = 1) ∧
      (d^2 + w^2 = 1) ∧ -T * u * v * w = H := by
  obtain ⟨u, hu⟩ := hu.exists_sq
  obtain ⟨v, hv⟩ := hv.exists_sq
  obtain ⟨w, hw⟩ := hw.exists_sq
  have he : (-T * u * v * w)^2 = H^2 := by
    rw [hH, hu, hv, hw]
    ring
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp he with he | he
  · refine ⟨u, v, w, ?_, ?_, ?_, he⟩
    · linear_combination -hu
    · linear_combination -hv
    · linear_combination -hw
  · refine ⟨u, v, -w, ?_, ?_, ?_, ?_⟩
    · linear_combination -hu
    · linear_combination -hv
    · rw [neg_sq]
      linear_combination -hw
    · linear_combination -he

/-- Exact descent of a prescribed regular signed branch to its original field. All seven
square conditions are necessary and sufficient, including zero sine complements. -/
theorem signedEuler_iff_squareConditions {e : Fin 3 → K} {τ : Fin 8 → K} {H : K}
    (hr : Regular e τ) (hB : BranchRelation e τ H) :
    SignedEulerRealization e τ H ↔ SquareConditions e τ := by
  constructor
  · rintro ⟨C, S, hrot, hratio, _, _⟩
    exact squareConditions_of_rotations hrot hratio
  · intro hs
    obtain ⟨a, ha⟩ := (hs.1 0).exists_sq
    obtain ⟨b, hb⟩ := (hs.1 1).exists_sq
    obtain ⟨c, hc⟩ := (hs.1 2).exists_sq
    obtain ⟨d, hd⟩ := (hs.1 3).exists_sq
    have hnorm : H^2 = (τ 1 * τ 2 * τ 3)^2 * (1 - a^2) * (1 - c^2) * (1 - d^2) :=
      hB.2.trans (branchProduct_normalized hr.2 a c d ha.symm hc.symm hd.symm)
    obtain ⟨u, v, w, hu, hv, hw, hH⟩ := signed_sines_of_squares (τ 1 * τ 2 * τ 3) a c d H
      (by simpa only [ha] using hs.2.1) (by simpa only [hc] using hs.2.2.1)
      (by simpa only [hd] using hs.2.2.2) hnorm
    exact ⟨reconstructedCosines a b c d,
      reconstructedSines a c d u ((w + u * v) / (a * c)) v w,
      reconstruct_of_signed_roots hr hB a b c d u v w ha.symm hb.symm hc.symm hd.symm
        hu hv hw hH⟩

/-- Complete local signed solvability over any field: the branch equations and seven
square conditions give exactly the corrected Euler realization on the regular chart. -/
theorem signedEuler_iff_branch_and_squares {e : Fin 3 → K} {τ : Fin 8 → K} {H : K}
    (hr : Regular e τ) :
    SignedEulerRealization e τ H ↔ BranchRelation e τ H ∧ SquareConditions e τ := by
  constructor
  · rintro ⟨C, S, hrot, hratio, hmatrix, hH⟩
    refine ⟨?_, squareConditions_of_rotations hrot hratio⟩
    rw [← hH]
    exact branch_relation hr hrot hratio hmatrix
  · rintro ⟨hB, hs⟩
    exact (signedEuler_iff_squareConditions hr hB).mpr hs

/-- The real criterion consists of four positive cosine ratios and three upper bounds. -/
def RealConditions (e : Fin 3 → ℝ) (τ : Fin 8 → ℝ) : Prop :=
  (∀ i, 0 < cosineRatios e τ i) ∧ cosineRatios e τ 0 ≤ 1 ∧
    cosineRatios e τ 2 ≤ 1 ∧ cosineRatios e τ 3 ≤ 1

/-- On the original nonzero chart, the seven square conditions are exactly seven real
inequalities. The non-strict upper bounds retain all zero-sine boundary cases. -/
theorem squareConditions_real_iff {e : Fin 3 → ℝ} {τ : Fin 8 → ℝ} (hr : Regular e τ) :
    SquareConditions e τ ↔ RealConditions e τ := by
  have hp (i : Fin 4) : IsSquare (cosineRatios e τ i) ↔ 0 < cosineRatios e τ i := by
    rw [Real.isSquare_iff]
    exact ⟨fun h ↦ lt_of_le_of_ne h (cosineRatios_ne_zero hr i).symm, le_of_lt⟩
  simp only [SquareConditions, RealConditions, hp, Real.isSquare_iff, sub_nonneg]

/-- Sharp real descent for a prescribed signed branch on the original regular chart. -/
theorem signedEuler_real_iff {e : Fin 3 → ℝ} {τ : Fin 8 → ℝ} {H : ℝ}
    (hr : Regular e τ) (hB : BranchRelation e τ H) :
    SignedEulerRealization e τ H ↔ RealConditions e τ :=
  (signedEuler_iff_squareConditions hr hB).trans (squareConditions_real_iff hr)

/-- A regular real potential whose prescribed nonzero branch does not descend to real
Euler rotations: its first independent cosine ratio is `-1`. -/
def obstructedRealPotential : Fin 8 → ℝ := ![1, 1, 1, 1, -1, -3, -1, 1]

/-- The square/inequality conditions are essential: a literal regular branch with `H = 4`
has no real corrected Euler realization. -/
theorem real_obstruction_control :
    Regular (fun _ ↦ 1) obstructedRealPotential ∧
      BranchRelation (fun _ ↦ 1) obstructedRealPotential 4 ∧
      ¬ ∃ C S : Fin 6 → ℝ, RotationCoordinates C S ∧
        CorrectedRatios (fun _ ↦ 1) obstructedRealPotential C ∧ EulerMatrices C S := by
  have hr : Regular (fun _ ↦ 1) obstructedRealPotential := by
    norm_num [Regular, obstructedRealPotential, Fin.forall_fin_succ]
  have hB : BranchRelation (fun _ ↦ 1) obstructedRealPotential 4 := by
    norm_num [BranchRelation, branchResidual, branchProduct, obstructedRealPotential]
  refine ⟨hr, hB, ?_⟩
  rintro ⟨C, S, hrot, hratio, _⟩
  have h := (squareConditions_real_iff hr).mp (squareConditions_of_rotations hrot hratio)
  have h0 := h.1 0
  norm_num [cosineRatios, obstructedRealPotential] at h0

end IntegrableSystems.Simplex.TrackT.EulerPotentialDescent
