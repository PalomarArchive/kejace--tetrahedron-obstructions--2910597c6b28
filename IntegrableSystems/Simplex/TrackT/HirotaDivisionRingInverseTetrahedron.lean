module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingTetrahedron
public import Mathlib.Algebra.Field.Opposite

/-!
# The literal ordered inverse Hirota tetrahedron identity

Doliwa--Kashaev, arXiv:2005.11840, §2.2, equation (2.7) and Corollary 2.4.
Scalar opposite multiplication identifies the literal inverse formula over `K`
with the original formula over `Kᵐᵒᵖ`. Actual supported inputs, paths and all
eight chart conditions are transported explicitly. No total inverse relation
on the whole carrier cube is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseTetrahedron

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- Apply scalar `op` in each coordinate of a triple. -/
def opTriple (q : Triple K) : Triple Kᵐᵒᵖ :=
  (MulOpposite.op q.1, MulOpposite.op q.2.1, MulOpposite.op q.2.2)

/-- Apply scalar `op` in each of the six state coordinates. -/
def opState (s : State K) : State Kᵐᵒᵖ := fun i ↦ MulOpposite.op (s i)

/-- Reversing scalar products transports the literal inverse to the literal original map. -/
theorem original_op (q : Triple K) :
    original (opTriple q) = opTriple (originalInverse q) := by
  simp [original, originalInverse, opTriple, mul_assoc]

/-- The actual triple chart is unchanged by scalar opposite transport. -/
theorem chart_op (q : Triple K) : OriginalChart (opTriple q) ↔ OriginalChart q := by
  simp [OriginalChart, opTriple, ← MulOpposite.op_add]

/-- Scalar opposite transport intertwines each actual supported update. -/
theorem onTriple_op (s : State K) (i j k : Fin 6) :
    onTriple original i j k (opState s) = opState (onTriple originalInverse i j k s) := by
  have hr : original (readTriple (opState s) i j k) =
      opTriple (originalInverse (readTriple s i j k)) := original_op (readTriple s i j k)
  funext l
  by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hlk : l = k
  all_goals simp_all [onTriple, opState, opTriple, Function.update]

/-- The whole left path transports, retaining its actual chronological order. -/
theorem left_path_op (s : State K) :
    leftPath original (opState s) = opState (leftPath originalInverse s) := by
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple_op]

/-- The whole right path transports, retaining its actual chronological order. -/
theorem right_path_op (s : State K) :
    rightPath original (opState s) = opState (rightPath originalInverse s) := by
  simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple_op]

/-- Every actual left input is the opposite of the corresponding inverse-map input. -/
theorem left_inputs_op (s : State K) (i : Fin 4) :
    leftInputs original (opState s) i = opTriple (leftInputs originalInverse s i) := by
  fin_cases i
  all_goals simp only [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, onTriple_op]
  all_goals rfl

/-- Every actual right input is the opposite of the corresponding inverse-map input. -/
theorem right_inputs_op (s : State K) (i : Fin 4) :
    rightInputs original (opState s) i = opTriple (rightInputs originalInverse s i) := by
  fin_cases i
  all_goals simp only [rightInputs, step₂₃₄, step₁₃₄, step₁₂₄, onTriple_op]
  all_goals rfl

/-- Exact equivalence of all eight actual chart conditions under scalar opposite transport. -/
theorem pathsDomain_op_iff (s : State K) :
    PathsDomain original OriginalChart (opState s) ↔
      PathsDomain originalInverse OriginalChart s := by
  simp only [PathsDomain, left_inputs_op, right_inputs_op, chart_op]

/-- Source Corollary 2.4 holds for the literal inverse on its actual eight-call chart. -/
theorem tetrahedron (s : State K) (h : PathsDomain originalInverse OriginalChart s) :
    leftPath originalInverse s = rightPath originalInverse s := by
  have he := HirotaDivisionRingTetrahedron.tetrahedron (opState s)
    ((pathsDomain_op_iff s).mpr h)
  rw [left_path_op, right_path_op] at he
  funext i
  exact MulOpposite.op_injective (congrArg (fun q : State Kᵐᵒᵖ ↦ q i) he)

/-- The all-ones rational point is a nonempty control for the literal inverse domain. -/
theorem rational_control :
    PathsDomain originalInverse OriginalChart (![1, 1, 1, 1, 1, 1] : State ℚ) ∧
      leftPath originalInverse (![1, 1, 1, 1, 1, 1] : State ℚ) =
        rightPath originalInverse (![1, 1, 1, 1, 1, 1] : State ℚ) := by
  have hmap : (originalInverse : Triple ℚ → Triple ℚ) = original :=
    funext originalInverse_eq
  have h : PathsDomain originalInverse OriginalChart (![1, 1, 1, 1, 1, 1] : State ℚ) := by
    simpa only [hmap] using HirotaDivisionRingTetrahedron.rational_control.1
  exact ⟨h, tetrahedron _ h⟩

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseTetrahedron
