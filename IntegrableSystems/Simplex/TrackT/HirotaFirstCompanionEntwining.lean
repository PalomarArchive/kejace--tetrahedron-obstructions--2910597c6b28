module

public import IntegrableSystems.Simplex.TrackT.HirotaThirdCompanionEntwining
public import IntegrableSystems.Simplex.TrackT.FirstCompanionEntwining

/-!
# Pointwise Hirota first-companion entwining by reflection

Kassotakis, arXiv:2410.06888, §4 `en1`, follows from the established
pointwise `en2` equation at an explicitly reflected state. The local
formulas, actual call inputs, and their chart predicates are all transported.
This is a commutative-field theorem with the reflected seed guard retained.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaFirstCompanionEntwining

open RefactorizationPrinciple HirotaCompanionCharts FirstCompanionEntwining

variable {K : Type*} [Field K]

/-- The ambient involution `(1 6)(2 5)`, fixing coordinates 3 and 4. -/
def reflectState (s : State K) : State K := ![s 5, s 4, s 2, s 3, s 1, s 0]

/-- The exact third-companion guard at the reflected state. -/
def Guard (s : State K) : Prop :=
  HirotaThirdCompanionEntwining.Guard (reflectState s)

private def leftInputsFor (T A : Triple K → Triple K) (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ T s) 0 3 4,
    readTriple (step₁₂₄ A (step₁₂₃ T s)) 1 3 5,
    readTriple (step₁₃₄ A (step₁₂₄ A (step₁₂₃ T s))) 2 4 5]

private def rightInputsFor (_T A : Triple K → Triple K) (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ A s) 1 3 5,
    readTriple (step₁₃₄ A (step₂₃₄ A s)) 0 3 4,
    readTriple (step₁₂₄ A (step₁₃₄ A (step₂₃₄ A s))) 0 1 2]

/-- The four actual left inputs for the quadruple `(original,first,first,first)`. -/
def leftInputs (s : State K) : Fin 4 → Triple K := leftInputsFor original first s

/-- The four actual right inputs in chronological evaluation order. -/
def rightInputs (s : State K) : Fin 4 → Triple K := rightInputsFor original first s

/-- Every actual call lies in the original or first-companion chart, as appropriate. -/
def ActualCharts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i = 0 then OriginalChart (leftInputs s i) else FirstChart (leftInputs s i)) ∧
    (if i = 3 then OriginalChart (rightInputs s i) else FirstChart (rightInputs s i))

omit [Field K] in
/-- The six-coordinate reflection is an involution. -/
theorem reflectState_involutive : Function.Involutive (reflectState (K := K)) := by
  intro s
  funext i
  fin_cases i <;> rfl

/-- Local coordinate reflection fixes the original Hirota formula. -/
theorem reflect_original : reflect (original (K := K)) = original := by
  funext q
  rcases q with ⟨x, y, z⟩
  simp [reflect, reverseTriple, original, add_comm]

/-- Local coordinate reflection turns the third companion into the first. -/
theorem reflect_third : reflect (third (K := K)) = first := rfl

/-- Reflection exchanges the companion formulas in both directions. -/
theorem reflect_first : reflect (first (K := K)) = third := rfl

/-- Reversing a triple preserves the original chart. -/
theorem originalChart_reverse (q : Triple K) :
    OriginalChart (reverseTriple q) ↔ OriginalChart q := by
  change (q.2.2 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.1 ≠ 0 ∧ q.2.2 + q.1 ≠ 0) ↔ _
  rw [add_comm q.2.2 q.1]
  constructor <;> rintro ⟨hx, hy, hz, hd⟩ <;> exact ⟨hz, hy, hx, hd⟩

/-- Reversing a third-chart triple gives exactly a first-chart triple. -/
theorem firstChart_reverse (q : Triple K) :
    FirstChart (reverseTriple q) ↔ ThirdChart q := by
  constructor <;> rintro ⟨hx, hy, hz, hd⟩ <;> exact ⟨hz, hy, hx, hd⟩

/-- Reversing a first-chart triple gives exactly a third-chart triple. -/
theorem thirdChart_reverse (q : Triple K) :
    ThirdChart (reverseTriple q) ↔ FirstChart q := by
  constructor <;> rintro ⟨hx, hy, hz, hd⟩ <;> exact ⟨hz, hy, hx, hd⟩

/-- Each left call input is the local reversal of the corresponding reflected right call. -/
theorem left_input_reflection (s : State K) (i : Fin 4) :
    leftInputs s i = reverseTriple
      (HirotaThirdCompanionEntwining.rightInputs (reflectState s) i) := by
  have h : leftInputsFor (reflect original) (reflect third) s i = reverseTriple
      (HirotaThirdCompanionEntwining.rightInputs (reflectState s) i) := by
    fin_cases i <;>
      simp [leftInputsFor, HirotaThirdCompanionEntwining.rightInputs, reflectState,
        reflect, reverseTriple, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
        onTriple,
        readTriple, Function.update]
  simpa only [leftInputs, reflect_original, reflect_third] using h

/-- Each right call input is the local reversal of the corresponding reflected left call. -/
theorem right_input_reflection (s : State K) (i : Fin 4) :
    rightInputs s i = reverseTriple
      (HirotaThirdCompanionEntwining.leftInputs (reflectState s) i) := by
  have h : rightInputsFor (reflect original) (reflect third) s i = reverseTriple
      (HirotaThirdCompanionEntwining.leftInputs (reflectState s) i) := by
    fin_cases i <;>
      simp [rightInputsFor, HirotaThirdCompanionEntwining.leftInputs, reflectState,
        reflect, reverseTriple, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
        onTriple,
        readTriple, Function.update]
  simpa only [rightInputs, reflect_original, reflect_third] using h

/-- The entire left first-companion path is the reflected right third-companion path. -/
theorem left_path_reflection (s : State K) :
    EntwiningTetrahedron.leftPath original first first first s =
      reflectState
        (EntwiningTetrahedron.rightPath third third third original (reflectState s)) := by
  have h : EntwiningTetrahedron.leftPath (reflect original) (reflect third)
      (reflect third) (reflect third) s =
      reflectState
        (EntwiningTetrahedron.rightPath third third third original (reflectState s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath, reflectState,
        reflect, reverseTriple, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
        onTriple,
        readTriple, Function.update]
  simpa only [reflect_original, reflect_third] using h

/-- The entire right first-companion path is the reflected left third-companion path. -/
theorem right_path_reflection (s : State K) :
    EntwiningTetrahedron.rightPath original first first first s =
      reflectState (EntwiningTetrahedron.leftPath third third third original (reflectState s)) := by
  have h : EntwiningTetrahedron.rightPath (reflect original) (reflect third)
      (reflect third) (reflect third) s =
      reflectState (EntwiningTetrahedron.leftPath third third third original (reflectState s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath, reflectState,
        reflect, reverseTriple, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
        onTriple,
        readTriple, Function.update]
  simpa only [reflect_original, reflect_third] using h

/-- Source `en1` holds at every state satisfying the explicitly reflected guard. -/
theorem entwining (s : State K) (h : Guard s) :
    EntwiningTetrahedron.leftPath original first first first s =
      EntwiningTetrahedron.rightPath original first first first s := by
  rw [left_path_reflection, right_path_reflection,
    HirotaThirdCompanionEntwining.entwining (reflectState s) h]

/-- Reflection transports the eight actual call charts in both directions. -/
theorem actualCharts_iff_reflected (s : State K) :
    ActualCharts s ↔ HirotaThirdCompanionEntwining.ActualCharts (reflectState s) := by
  constructor <;> intro hc i
  · have hi := (hc i).symm
    fin_cases i <;>
      simpa [left_input_reflection, right_input_reflection, originalChart_reverse,
        firstChart_reverse] using hi
  · have hi := (hc i).symm
    fin_cases i <;>
      simpa [left_input_reflection, right_input_reflection, originalChart_reverse,
        firstChart_reverse] using hi

/-- All eight actual first-companion call charts follow from the reflected guard. -/
theorem actualCharts (s : State K) (h : Guard s) : ActualCharts s :=
  (actualCharts_iff_reflected s).mpr
    (HirotaThirdCompanionEntwining.actualCharts (reflectState s) h)

/-- The reflected regular rational control satisfies the exact first-companion guard. -/
theorem rational_guard : Guard (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) := by
  simpa [Guard, reflectState] using HirotaThirdCompanionEntwining.rational_guard

/-- Every actual call is regular at the reflected rational control. -/
theorem rational_actualCharts :
    ActualCharts (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) :=
  actualCharts _ rational_guard

/-- Both first-companion paths have the reflected explicit rational endpoint. -/
theorem rational_endpoints :
    EntwiningTetrahedron.leftPath original first first first
        (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) =
      ![1 / 2, 2, 1 / 2, 3, 1, 1 / 3] ∧
    EntwiningTetrahedron.rightPath original first first first
        (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) =
      ![1 / 2, 2, 1 / 2, 3, 1, 1 / 3] := by
  have hl : EntwiningTetrahedron.leftPath original first first first
      (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) =
      ![1 / 2, 2, 1 / 2, 3, 1, 1 / 3] := by
    rw [left_path_reflection]
    simpa [reflectState] using
      congrArg reflectState HirotaThirdCompanionEntwining.rational_endpoints.2
  exact ⟨hl, (entwining _ rational_guard).symm.trans hl⟩

end IntegrableSystems.Simplex.TrackT.HirotaFirstCompanionEntwining
