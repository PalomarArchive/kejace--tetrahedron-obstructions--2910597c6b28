module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingFirstEntwining
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseTetrahedron

/-!
# Literal inverse Hirota companion equations by scalar opposite transport

The source inverse formulas are the forward formulas over the opposite
division ring. Each actual local input, chart, and full path is transported;
the literal maps are never identified with their inverses over the original
division ring. The target equations are Kassotakis, arXiv:2410.06888, `enn1`
and `enn2`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseEntwining

open RefactorizationPrinciple HirotaCompanionCharts
open HirotaDivisionRingInverseTetrahedron

variable {K : Type*} [DivisionRing K]

/-- Opposite multiplication transports the literal inverse first companion. -/
theorem first_op (q : Triple K) :
    first (opTriple q) = opTriple (firstInverse q) := by
  simp [first, firstInverse, opTriple, mul_assoc]

/-- Opposite multiplication transports the literal inverse third companion. -/
theorem third_op (q : Triple K) :
    third (opTriple q) = opTriple (thirdInverse q) := by
  simp [third, thirdInverse, opTriple, mul_assoc]

/-- Scalar opposite transport preserves the actual first-companion chart. -/
theorem first_chart_op (q : Triple K) : FirstChart (opTriple q) ↔ FirstChart q := by
  simp [FirstChart, opTriple, ← MulOpposite.op_sub]

/-- Scalar opposite transport preserves the actual third-companion chart. -/
theorem third_chart_op (q : Triple K) : ThirdChart (opTriple q) ↔ ThirdChart q := by
  simp [ThirdChart, opTriple, ← MulOpposite.op_sub]

omit [DivisionRing K] in
private theorem onTriple_op_of (R : Triple Kᵐᵒᵖ → Triple Kᵐᵒᵖ)
    (Q : Triple K → Triple K) (hR : ∀ q, R (opTriple q) = opTriple (Q q))
    (s : State K) (i j k : Fin 6) :
    onTriple R i j k (opState s) = opState (onTriple Q i j k s) := by
  have hr : R (readTriple (opState s) i j k) =
      opTriple (Q (readTriple s i j k)) := hR (readTriple s i j k)
  funext l
  by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hlk : l = k
  all_goals simp_all [onTriple, opState, opTriple, Function.update]

/-- Each supported first-companion update transports, including its literal product order. -/
theorem first_onTriple_op (s : State K) (i j k : Fin 6) :
    onTriple first i j k (opState s) = opState (onTriple firstInverse i j k s) :=
  onTriple_op_of first firstInverse first_op s i j k

/-- Each supported third-companion update transports, including its literal product order. -/
theorem third_onTriple_op (s : State K) (i j k : Fin 6) :
    onTriple third i j k (opState s) = opState (onTriple thirdInverse i j k s) :=
  onTriple_op_of third thirdInverse third_op s i j k

/-- Actual chronological left inputs for inverse first-companion entwining. -/
def firstLeftInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ originalInverse s) 0 3 4,
    readTriple (step₁₂₄ firstInverse (step₁₂₃ originalInverse s)) 1 3 5,
    readTriple (step₁₃₄ firstInverse (step₁₂₄ firstInverse
      (step₁₂₃ originalInverse s))) 2 4 5]

/-- Actual chronological right inputs for inverse first-companion entwining. -/
def firstRightInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ firstInverse s) 1 3 5,
    readTriple (step₁₃₄ firstInverse (step₂₃₄ firstInverse s)) 0 3 4,
    readTriple (step₁₂₄ firstInverse (step₁₃₄ firstInverse
      (step₂₃₄ firstInverse s))) 0 1 2]

/-- The eight actual input charts for the literal inverse equation `enn1`. -/
def Enn1Charts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i = 0 then OriginalChart (firstLeftInputs s i)
      else FirstChart (firstLeftInputs s i)) ∧
    (if i = 3 then OriginalChart (firstRightInputs s i)
      else FirstChart (firstRightInputs s i))

/-- Actual chronological left inputs for inverse third-companion entwining. -/
def thirdLeftInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ thirdInverse s) 0 3 4,
    readTriple (step₁₂₄ thirdInverse (step₁₂₃ thirdInverse s)) 1 3 5,
    readTriple (step₁₃₄ thirdInverse (step₁₂₄ thirdInverse
      (step₁₂₃ thirdInverse s))) 2 4 5]

/-- Actual chronological right inputs for inverse third-companion entwining. -/
def thirdRightInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ originalInverse s) 1 3 5,
    readTriple (step₁₃₄ thirdInverse (step₂₃₄ originalInverse s)) 0 3 4,
    readTriple (step₁₂₄ thirdInverse (step₁₃₄ thirdInverse
      (step₂₃₄ originalInverse s))) 0 1 2]

/-- The eight actual input charts for the literal inverse equation `enn2`. -/
def Enn2Charts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i = 3 then OriginalChart (thirdLeftInputs s i)
      else ThirdChart (thirdLeftInputs s i)) ∧
    (if i = 0 then OriginalChart (thirdRightInputs s i)
      else ThirdChart (thirdRightInputs s i))

/-- The forward first-companion left path over the opposite ring is the literal inverse path. -/
theorem first_left_path_op (s : State K) :
    EntwiningTetrahedron.leftPath original first first first (opState s) =
      opState (EntwiningTetrahedron.leftPath originalInverse firstInverse
        firstInverse firstInverse s) := by
  simp only [EntwiningTetrahedron.leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple_op, first_onTriple_op]

/-- The forward first-companion right path transports with its actual chronological order. -/
theorem first_right_path_op (s : State K) :
    EntwiningTetrahedron.rightPath original first first first (opState s) =
      opState (EntwiningTetrahedron.rightPath originalInverse firstInverse
        firstInverse firstInverse s) := by
  simp only [EntwiningTetrahedron.rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple_op, first_onTriple_op]

/-- The forward third-companion left path over the opposite ring is the literal inverse path. -/
theorem third_left_path_op (s : State K) :
    EntwiningTetrahedron.leftPath third third third original (opState s) =
      opState (EntwiningTetrahedron.leftPath thirdInverse thirdInverse
        thirdInverse originalInverse s) := by
  simp only [EntwiningTetrahedron.leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple_op, third_onTriple_op]

/-- The forward third-companion right path transports with its actual chronological order. -/
theorem third_right_path_op (s : State K) :
    EntwiningTetrahedron.rightPath third third third original (opState s) =
      opState (EntwiningTetrahedron.rightPath thirdInverse thirdInverse
        thirdInverse originalInverse s) := by
  simp only [EntwiningTetrahedron.rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple_op, third_onTriple_op]

/-- Each actual inverse first-companion left input transports to the forward input. -/
theorem first_left_inputs_op (s : State K) (i : Fin 4) :
    HirotaDivisionRingFirstEntwining.leftInputs (opState s) i =
      opTriple (firstLeftInputs s i) := by
  fin_cases i
  · rfl
  · change readTriple (step₁₂₃ original (opState s)) 0 3 4 = _
    simp only [step₁₂₃, onTriple_op]
    rfl
  · change readTriple (step₁₂₄ first (step₁₂₃ original (opState s))) 1 3 5 = _
    simp only [step₁₂₃, step₁₂₄, onTriple_op, first_onTriple_op]
    rfl
  · change readTriple
      (step₁₃₄ first (step₁₂₄ first (step₁₂₃ original (opState s)))) 2 4 5 = _
    simp only [step₁₂₃, step₁₂₄, step₁₃₄, onTriple_op, first_onTriple_op]
    rfl

/-- Each actual inverse first-companion right input transports to the forward input. -/
theorem first_right_inputs_op (s : State K) (i : Fin 4) :
    HirotaDivisionRingFirstEntwining.rightInputs (opState s) i =
      opTriple (firstRightInputs s i) := by
  fin_cases i
  · rfl
  · change readTriple (step₂₃₄ first (opState s)) 1 3 5 = _
    simp only [step₂₃₄, first_onTriple_op]
    rfl
  · change readTriple (step₁₃₄ first (step₂₃₄ first (opState s))) 0 3 4 = _
    simp only [step₂₃₄, step₁₃₄, first_onTriple_op]
    rfl
  · change readTriple
      (step₁₂₄ first (step₁₃₄ first (step₂₃₄ first (opState s)))) 0 1 2 = _
    simp only [step₂₃₄, step₁₃₄, step₁₂₄, first_onTriple_op]
    rfl

/-- Each actual inverse third-companion left input transports to the forward input. -/
theorem third_left_inputs_op (s : State K) (i : Fin 4) :
    HirotaDivisionRingThirdEntwining.leftInputs (opState s) i =
      opTriple (thirdLeftInputs s i) := by
  fin_cases i
  all_goals simp only [HirotaDivisionRingThirdEntwining.leftInputs, thirdLeftInputs,
    step₁₂₃, step₁₂₄, step₁₃₄, third_onTriple_op]
  all_goals rfl

/-- Each actual inverse third-companion right input transports to the forward input. -/
theorem third_right_inputs_op (s : State K) (i : Fin 4) :
    HirotaDivisionRingThirdEntwining.rightInputs (opState s) i =
      opTriple (thirdRightInputs s i) := by
  fin_cases i
  all_goals simp only [HirotaDivisionRingThirdEntwining.rightInputs, thirdRightInputs,
    step₂₃₄, step₁₃₄, step₁₂₄, onTriple_op, third_onTriple_op]
  all_goals rfl

/-- Exact transport of all eight actual charts for the literal inverse equation `enn1`. -/
theorem enn1_charts_op_iff (s : State K) :
    HirotaDivisionRingFirstEntwining.ActualCharts (opState s) ↔ Enn1Charts s := by
  simp only [HirotaDivisionRingFirstEntwining.ActualCharts, Enn1Charts,
    first_left_inputs_op, first_right_inputs_op, chart_op, first_chart_op]

/-- Exact transport of all eight actual charts for the literal inverse equation `enn2`. -/
theorem enn2_charts_op_iff (s : State K) :
    HirotaDivisionRingThirdEntwining.ActualCharts (opState s) ↔ Enn2Charts s := by
  simp only [HirotaDivisionRingThirdEntwining.ActualCharts, Enn2Charts,
    third_left_inputs_op, third_right_inputs_op, chart_op, third_chart_op]

/-- Source `enn1` holds for the literal inverse formulas on their own eight actual charts. -/
theorem enn1 (s : State K) (h : Enn1Charts s) :
    EntwiningTetrahedron.leftPath originalInverse firstInverse firstInverse firstInverse s =
      EntwiningTetrahedron.rightPath originalInverse firstInverse firstInverse firstInverse s := by
  have he := HirotaDivisionRingFirstEntwining.entwining_of_actualCharts (opState s)
    ((enn1_charts_op_iff s).mpr h)
  rw [first_left_path_op, first_right_path_op] at he
  funext i
  exact MulOpposite.op_injective (congrArg (fun q : State Kᵐᵒᵖ ↦ q i) he)

/-- Source `enn2` holds for the literal inverse formulas on their own eight actual charts. -/
theorem enn2 (s : State K) (h : Enn2Charts s) :
    EntwiningTetrahedron.leftPath thirdInverse thirdInverse thirdInverse originalInverse s =
      EntwiningTetrahedron.rightPath thirdInverse thirdInverse thirdInverse originalInverse s := by
  have he := HirotaDivisionRingGuardCharacterization.third_entwining_of_actualCharts
    (opState s) ((enn2_charts_op_iff s).mpr h)
  rw [third_left_path_op, third_right_path_op] at he
  funext i
  exact MulOpposite.op_injective (congrArg (fun q : State Kᵐᵒᵖ ↦ q i) he)

/-- A nonempty rational control for the exact literal inverse first-companion domain. -/
theorem rational_enn1_charts :
    Enn1Charts (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) := by
  intro i
  fin_cases i <;>
    norm_num [firstLeftInputs, firstRightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple, OriginalChart, FirstChart, originalInverse, firstInverse]

/-- A nonempty rational control for the exact literal inverse third-companion domain. -/
theorem rational_enn2_charts :
    Enn2Charts (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) := by
  intro i
  fin_cases i <;>
    norm_num [thirdLeftInputs, thirdRightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple, OriginalChart, ThirdChart, originalInverse, thirdInverse]

/-- Both inverse first-companion rational paths attain the reflected control endpoint. -/
theorem rational_enn1_endpoints :
    EntwiningTetrahedron.leftPath originalInverse firstInverse firstInverse firstInverse
        (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) =
      ![1 / 2, 2, 1 / 2, 3, 1, 1 / 3] ∧
    EntwiningTetrahedron.rightPath originalInverse firstInverse firstInverse firstInverse
        (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) =
      ![1 / 2, 2, 1 / 2, 3, 1, 1 / 3] := by
  have hT : (originalInverse : Triple ℚ → Triple ℚ) = original := funext originalInverse_eq
  have hA : (firstInverse : Triple ℚ → Triple ℚ) = first := funext firstInverse_eq
  simpa only [hT, hA] using HirotaDivisionRingFirstEntwining.rational_endpoints

/-- Both inverse third-companion rational paths attain the original control endpoint. -/
theorem rational_enn2_endpoints :
    EntwiningTetrahedron.leftPath thirdInverse thirdInverse thirdInverse originalInverse
        (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) =
      ![1 / 3, 1, 1 / 2, 3, 2, 1 / 2] ∧
    EntwiningTetrahedron.rightPath thirdInverse thirdInverse thirdInverse originalInverse
        (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) =
      ![1 / 3, 1, 1 / 2, 3, 2, 1 / 2] := by
  have hT : (originalInverse : Triple ℚ → Triple ℚ) = original := funext originalInverse_eq
  have hC : (thirdInverse : Triple ℚ → Triple ℚ) = third := funext thirdInverse_eq
  simpa only [hT, hC] using HirotaDivisionRingThirdEntwining.rational_endpoints

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseEntwining
