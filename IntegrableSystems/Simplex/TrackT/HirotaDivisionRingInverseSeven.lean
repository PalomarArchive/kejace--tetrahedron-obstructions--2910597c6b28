module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingSevenGuard
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseEntwining

/-!
# Literal inverse mixed Hirota entwining on its actual call domain

Kassotakis, arXiv:2410.06888, inverse-equation appendix `enn7`, is the
ordered forward `en7` equation over the opposite scalar division ring.
The literal quadruple is `(firstInverse, firstInverse, third, third)`.
Every actual input and chart is transported explicitly.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseSeven

open RefactorizationPrinciple HirotaCompanionCharts
open HirotaDivisionRingInverseTetrahedron HirotaDivisionRingInverseEntwining

variable {K : Type*} [DivisionRing K]

/-- The literal inverse-third formula over the opposite ring is the forward third formula. -/
theorem thirdInverse_op (q : Triple K) :
    thirdInverse (opTriple q) = opTriple (third q) := by
  simp [thirdInverse, third, opTriple, mul_assoc]

/-- Every supported inverse-third update transports to a forward third-companion update. -/
theorem thirdInverse_onTriple_op (s : State K) (i j k : Fin 6) :
    onTriple thirdInverse i j k (opState s) = opState (onTriple third i j k s) := by
  have hr : thirdInverse (readTriple (opState s) i j k) =
      opTriple (third (readTriple s i j k)) := thirdInverse_op (readTriple s i j k)
  funext l
  by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hlk : l = k
  all_goals simp_all [onTriple, opState, opTriple, Function.update]

/-- The four actual left input triples for the literal inverse mixed equation. -/
def leftInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ firstInverse s) 0 3 4,
    readTriple (step₁₂₄ firstInverse (step₁₂₃ firstInverse s)) 1 3 5,
    readTriple (step₁₃₄ third (step₁₂₄ firstInverse (step₁₂₃ firstInverse s))) 2 4 5]

/-- The four actual right input triples, in chronological evaluation order. -/
def rightInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ third s) 1 3 5,
    readTriple (step₁₃₄ third (step₂₃₄ third s)) 0 3 4,
    readTriple (step₁₂₄ firstInverse (step₁₃₄ third (step₂₃₄ third s))) 0 1 2]

/-- The exact eight actual input charts of the literal inverse equation `enn7`. -/
def ActualCharts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i < 2 then FirstChart (leftInputs s i) else ThirdChart (leftInputs s i)) ∧
    (if i < 2 then ThirdChart (rightInputs s i) else FirstChart (rightInputs s i))

/-- The full opposite forward left path is the opposite of the literal inverse left path. -/
theorem left_path_op (s : State K) :
    EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse (opState s) =
      opState (EntwiningTetrahedron.leftPath firstInverse firstInverse third third s) := by
  simp only [EntwiningTetrahedron.leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    first_onTriple_op, thirdInverse_onTriple_op]

/-- The full opposite forward right path preserves the literal inverse call order. -/
theorem right_path_op (s : State K) :
    EntwiningTetrahedron.rightPath first first thirdInverse thirdInverse (opState s) =
      opState (EntwiningTetrahedron.rightPath firstInverse firstInverse third third s) := by
  simp only [EntwiningTetrahedron.rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    first_onTriple_op, thirdInverse_onTriple_op]

/-- Every actual inverse mixed left input transports to its opposite forward input. -/
theorem left_inputs_op (s : State K) (i : Fin 4) :
    HirotaDivisionRingCompanionSeven.leftInputs (opState s) i = opTriple (leftInputs s i) := by
  fin_cases i
  all_goals simp only [HirotaDivisionRingCompanionSeven.leftInputs, leftInputs,
    step₁₂₃, step₁₂₄, step₁₃₄, first_onTriple_op, thirdInverse_onTriple_op]
  all_goals rfl

/-- Every actual inverse mixed right input transports to its opposite forward input. -/
theorem right_inputs_op (s : State K) (i : Fin 4) :
    HirotaDivisionRingCompanionSeven.rightInputs (opState s) i =
      opTriple (rightInputs s i) := by
  fin_cases i
  all_goals simp only [HirotaDivisionRingCompanionSeven.rightInputs, rightInputs,
    step₂₃₄, step₁₃₄, step₁₂₄, first_onTriple_op, thirdInverse_onTriple_op]
  all_goals rfl

/-- Exact equivalence of all eight actual inverse and opposite-forward chart conditions. -/
theorem actualCharts_op_iff (s : State K) :
    HirotaDivisionRingCompanionSeven.ActualCharts (opState s) ↔ ActualCharts s := by
  simp only [HirotaDivisionRingCompanionSeven.ActualCharts, ActualCharts,
    left_inputs_op, right_inputs_op, first_chart_op, third_chart_op]

/-- Source `enn7` holds over every division ring on its own eight actual input charts. -/
theorem entwining (s : State K) (h : ActualCharts s) :
    EntwiningTetrahedron.leftPath firstInverse firstInverse third third s =
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third s := by
  have he := HirotaDivisionRingSevenGuard.entwining_of_actualCharts (opState s)
    ((actualCharts_op_iff s).mpr h)
  rw [left_path_op, right_path_op] at he
  funext i
  exact MulOpposite.op_injective (congrArg (fun q : State Kᵐᵒᵖ ↦ q i) he)

/-- The exact literal inverse mixed domain has a nonempty rational control. -/
theorem rational_actualCharts :
    ActualCharts (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) := by
  intro i
  fin_cases i <;>
    norm_num [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple, FirstChart, ThirdChart, firstInverse, third]

/-- Both literal inverse mixed rational paths attain the checked common endpoint. -/
theorem rational_endpoints :
    EntwiningTetrahedron.leftPath firstInverse firstInverse third third
        (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) =
      ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3] ∧
    EntwiningTetrahedron.rightPath firstInverse firstInverse third third
        (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) =
      ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3] := by
  have hA : (firstInverse : Triple ℚ → Triple ℚ) = first := funext firstInverse_eq
  have hC : (thirdInverse : Triple ℚ → Triple ℚ) = third := funext thirdInverse_eq
  simpa only [hA, hC] using HirotaDivisionRingCompanionSeven.rational_endpoints

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseSeven
