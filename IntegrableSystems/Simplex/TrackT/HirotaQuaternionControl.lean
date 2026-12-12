module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverses
public import Mathlib.Algebra.Quaternion

/-!
# A noncommuting rational-quaternion control for the six literal Hirota formulas

At `(1,j,i)` the original, its inverse, the first companion and its inverse,
and the third companion and its inverse have distinct exact values. The
input lies in all three explicit local charts. This checks the source's
product order without substituting the commutative-field inverse identities.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaQuaternionControl

open RefactorizationPrinciple HirotaCompanionCharts
open scoped Quaternion

/-- The first standard imaginary rational quaternion. -/
def unitI : ℍ[ℚ] := ⟨0, 1, 0, 0⟩

/-- The second standard imaginary rational quaternion. -/
def unitJ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩

/-- The common noncommuting input for all six literal source formulas. -/
def control : Triple ℍ[ℚ] := (1, unitJ, unitI)

/-- The two imaginary input coordinates do not commute. -/
theorem input_noncommuting : unitI * unitJ ≠ unitJ * unitI := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  norm_num [unitI, unitJ] at hk

/-- Exact original-map value, including the sign of its third imaginary coordinate. -/
theorem original_control :
    original control =
      (⟨0, 0, 1 / 2, -1 / 2⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 1 / 2, 1 / 2⟩) := by
  ext <;> norm_num [original, control, unitI, unitJ,
    Quaternion.inv_def, Quaternion.normSq_def']

/-- Exact literal inverse-original value; its first and third outputs are exchanged here. -/
theorem originalInverse_control :
    originalInverse control =
      (⟨0, 0, 1 / 2, 1 / 2⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 1 / 2, -1 / 2⟩) := by
  ext <;> norm_num [originalInverse, control, unitI, unitJ,
    Quaternion.inv_def, Quaternion.normSq_def']

/-- Exact first-companion value with the inverse denominator on the right. -/
theorem first_control :
    first control =
      (⟨0, -1 / 2, 0, -1 / 2⟩, ⟨0, 1 / 2, 0, -1 / 2⟩, ⟨-1, 0, 1, 0⟩) := by
  ext <;> norm_num [first, control, unitI, unitJ,
    Quaternion.inv_def, Quaternion.normSq_def']

/-- Exact inverse-first value with the inverse denominator on the left. -/
theorem firstInverse_control :
    firstInverse control =
      (⟨0, -1 / 2, 0, 1 / 2⟩, ⟨0, 1 / 2, 0, 1 / 2⟩, ⟨-1, 0, 1, 0⟩) := by
  ext <;> norm_num [firstInverse, control, unitI, unitJ,
    Quaternion.inv_def, Quaternion.normSq_def']

/-- Exact third-companion value with the inverse denominator on the right. -/
theorem third_control :
    third control =
      (⟨0, -1, 1, 0⟩, ⟨1 / 2, 0, 0, -1 / 2⟩, ⟨-1 / 2, 0, 0, -1 / 2⟩) := by
  ext <;> norm_num [third, control, unitI, unitJ,
    Quaternion.inv_def, Quaternion.normSq_def']

/-- Exact inverse-third value with the inverse denominator on the left. -/
theorem thirdInverse_control :
    thirdInverse control =
      (⟨0, -1, 1, 0⟩, ⟨1 / 2, 0, 0, 1 / 2⟩, ⟨-1 / 2, 0, 0, 1 / 2⟩) := by
  ext <;> norm_num [thirdInverse, control, unitI, unitJ,
    Quaternion.inv_def, Quaternion.normSq_def']

/-- The common control belongs to all three explicit source input charts. -/
theorem control_charts :
    OriginalChart control ∧ FirstChart control ∧ ThirdChart control := by
  norm_num [OriginalChart, FirstChart, ThirdChart, control,
    ← Quaternion.normSq_ne_zero, Quaternion.normSq_def', unitI, unitJ]

/-- The source formulas ordered as original, inverse, first pair, then third pair. -/
def formulas : Fin 6 → (Triple ℍ[ℚ] → Triple ℍ[ℚ]) :=
  ![original, originalInverse, first, firstInverse, third, thirdInverse]

/-- All six literal formulas already have pairwise distinct values at the common chart control. -/
theorem values_injective : Function.Injective (fun i ↦ formulas i control) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h := congrArg
      (fun q : Triple ℍ[ℚ] ↦ (q.1.imI, q.1.imJ, q.1.imK, q.2.1.imK)) hij
    norm_num [formulas, original_control, originalInverse_control, first_control,
      firstInverse_control, third_control, thirdInverse_control] at h

/-- Hence the six literal maps are pairwise distinct as functions on rational quaternions. -/
theorem formulas_injective : Function.Injective formulas := by
  intro i j hij
  apply values_injective
  exact congrArg (fun f ↦ f control) hij

end IntegrableSystems.Simplex.TrackT.HirotaQuaternionControl
