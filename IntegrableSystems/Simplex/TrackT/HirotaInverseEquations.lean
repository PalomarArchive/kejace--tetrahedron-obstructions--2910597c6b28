module

public import IntegrableSystems.Simplex.TrackT.HirotaFirstCompanionEntwining
public import IntegrableSystems.Simplex.TrackT.HirotaCompanionSeven

/-!
# The three literal inverse Hirota companion equations

Kassotakis, arXiv:2410.06888, Appendix A `enn1`, `enn2`, and `enn7` are
proved over a commutative field on the previously established pointwise guards.
The inverse formulas equal the corresponding original formulas over a field.
Every actual supported prefix and every local chart is transported explicitly;
the generic total-inverse theorem is not used.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaInverseEquations

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [Field K]

private def leftFor (A B C _D : Triple K → Triple K) (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ A s) 0 3 4,
    readTriple (step₁₂₄ B (step₁₂₃ A s)) 1 3 5,
    readTriple (step₁₃₄ C (step₁₂₄ B (step₁₂₃ A s))) 2 4 5]

private def rightFor (_A B C D : Triple K → Triple K) (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ D s) 1 3 5,
    readTriple (step₁₃₄ C (step₂₃₄ D s)) 0 3 4,
    readTriple (step₁₂₄ B (step₁₃₄ C (step₂₃₄ D s))) 0 1 2]

/-- Actual left inputs for source `enn1`'s literal four inverse formulas. -/
def enn1LeftInputs (s : State K) : Fin 4 → Triple K :=
  leftFor originalInverse firstInverse firstInverse firstInverse s

/-- Actual right inputs for source `enn1`, in chronological order. -/
def enn1RightInputs (s : State K) : Fin 4 → Triple K :=
  rightFor originalInverse firstInverse firstInverse firstInverse s

/-- Actual left inputs for source `enn2`'s literal inverse formulas. -/
def enn2LeftInputs (s : State K) : Fin 4 → Triple K :=
  leftFor thirdInverse thirdInverse thirdInverse originalInverse s

/-- Actual right inputs for source `enn2`, in chronological order. -/
def enn2RightInputs (s : State K) : Fin 4 → Triple K :=
  rightFor thirdInverse thirdInverse thirdInverse originalInverse s

/-- Actual left inputs for source `enn7`, using the inverse first and original third maps. -/
def enn7LeftInputs (s : State K) : Fin 4 → Triple K :=
  leftFor firstInverse firstInverse third third s

/-- Actual right inputs for source `enn7`, in chronological order. -/
def enn7RightInputs (s : State K) : Fin 4 → Triple K :=
  rightFor firstInverse firstInverse third third s

/-- All eight actual source `enn1` calls are in their respective inverse-map charts. -/
def Enn1Charts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i = 0 then OriginalChart (enn1LeftInputs s i) else FirstChart (enn1LeftInputs s i)) ∧
    (if i = 3 then OriginalChart (enn1RightInputs s i) else FirstChart (enn1RightInputs s i))

/-- All eight actual source `enn2` calls are in their respective inverse-map charts. -/
def Enn2Charts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i = 3 then OriginalChart (enn2LeftInputs s i) else ThirdChart (enn2LeftInputs s i)) ∧
    (if i = 0 then OriginalChart (enn2RightInputs s i) else ThirdChart (enn2RightInputs s i))

/-- All eight actual source `enn7` calls are in their first/third map charts. -/
def Enn7Charts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i < 2 then FirstChart (enn7LeftInputs s i) else ThirdChart (enn7LeftInputs s i)) ∧
    (if i < 2 then ThirdChart (enn7RightInputs s i) else FirstChart (enn7RightInputs s i))

private theorem originalInverse_fun : (originalInverse : Triple K → Triple K) = original :=
  funext originalInverse_eq

private theorem firstInverse_fun : (firstInverse : Triple K → Triple K) = first :=
  funext firstInverse_eq

private theorem thirdInverse_fun : (thirdInverse : Triple K → Triple K) = third :=
  funext thirdInverse_eq

/-- Every actual `enn1` prefix input equals the corresponding checked `en1` input. -/
theorem enn1_inputs (s : State K) :
    enn1LeftInputs s = HirotaFirstCompanionEntwining.leftInputs s ∧
      enn1RightInputs s = HirotaFirstCompanionEntwining.rightInputs s := by
  simp only [enn1LeftInputs, enn1RightInputs, originalInverse_fun, firstInverse_fun]
  exact ⟨rfl, rfl⟩

/-- Every actual `enn2` prefix input equals the corresponding checked `en2` input. -/
theorem enn2_inputs (s : State K) :
    enn2LeftInputs s = HirotaThirdCompanionEntwining.leftInputs s ∧
      enn2RightInputs s = HirotaThirdCompanionEntwining.rightInputs s := by
  simp only [enn2LeftInputs, enn2RightInputs, originalInverse_fun, thirdInverse_fun]
  exact ⟨rfl, rfl⟩

/-- Every actual `enn7` prefix input equals the corresponding checked `en7` input. -/
theorem enn7_inputs (s : State K) :
    enn7LeftInputs s = HirotaCompanionSeven.leftInputs s ∧
      enn7RightInputs s = HirotaCompanionSeven.rightInputs s := by
  simp only [enn7LeftInputs, enn7RightInputs, firstInverse_fun,
    HirotaCompanionSeven.leftInputs, HirotaCompanionSeven.rightInputs, thirdInverse_fun]
  exact ⟨rfl, rfl⟩

/-- Exact equality of all eight call-chart requirements for the first inverse equation. -/
theorem enn1_charts_iff (s : State K) :
    Enn1Charts s ↔ HirotaFirstCompanionEntwining.ActualCharts s := by
  simp only [Enn1Charts, (enn1_inputs s).1, (enn1_inputs s).2,
    HirotaFirstCompanionEntwining.ActualCharts]

/-- Exact equality of all eight call-chart requirements for the second inverse equation. -/
theorem enn2_charts_iff (s : State K) :
    Enn2Charts s ↔ HirotaThirdCompanionEntwining.ActualCharts s := by
  simp only [Enn2Charts, (enn2_inputs s).1, (enn2_inputs s).2,
    HirotaThirdCompanionEntwining.ActualCharts]

/-- Exact equality of all eight call-chart requirements for the seventh inverse equation. -/
theorem enn7_charts_iff (s : State K) :
    Enn7Charts s ↔ HirotaCompanionSeven.ActualCharts s := by
  simp only [Enn7Charts, (enn7_inputs s).1, (enn7_inputs s).2,
    HirotaCompanionSeven.ActualCharts]

/-- Source `enn1` on exactly the existing reflected first-companion seed guard. -/
theorem enn1 (s : State K) (h : HirotaFirstCompanionEntwining.Guard s) :
    EntwiningTetrahedron.leftPath originalInverse firstInverse firstInverse firstInverse s =
      EntwiningTetrahedron.rightPath originalInverse firstInverse firstInverse firstInverse s := by
  simpa only [originalInverse_fun, firstInverse_fun] using
    HirotaFirstCompanionEntwining.entwining s h

/-- Source `enn2` on exactly the existing third-companion reconstructed-seed guard. -/
theorem enn2 (s : State K) (h : HirotaThirdCompanionEntwining.Guard s) :
    EntwiningTetrahedron.leftPath thirdInverse thirdInverse thirdInverse originalInverse s =
      EntwiningTetrahedron.rightPath thirdInverse thirdInverse thirdInverse originalInverse s := by
  simpa only [originalInverse_fun, thirdInverse_fun] using
    HirotaThirdCompanionEntwining.entwining s h

/-- Source `enn7` on exactly the existing four-right-call and reconstructed-seed guard. -/
theorem enn7 (s : State K) (h : HirotaCompanionSeven.Guard s) :
    EntwiningTetrahedron.leftPath firstInverse firstInverse third third s =
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third s := by
  simpa only [firstInverse_fun, thirdInverse_fun] using HirotaCompanionSeven.entwining s h

/-- The retained first-companion guard gives all eight actual inverse-call charts. -/
theorem enn1_charts (s : State K) (h : HirotaFirstCompanionEntwining.Guard s) :
    Enn1Charts s :=
  (enn1_charts_iff s).mpr (HirotaFirstCompanionEntwining.actualCharts s h)

/-- The retained third-companion guard gives all eight actual inverse-call charts. -/
theorem enn2_charts (s : State K) (h : HirotaThirdCompanionEntwining.Guard s) :
    Enn2Charts s :=
  (enn2_charts_iff s).mpr (HirotaThirdCompanionEntwining.actualCharts s h)

/-- The retained seventh-equation guard gives all eight actual inverse-call charts. -/
theorem enn7_charts (s : State K) (h : HirotaCompanionSeven.Guard s) : Enn7Charts s :=
  (enn7_charts_iff s).mpr (HirotaCompanionSeven.actualCharts s h)

/-- The first literal inverse equation retains the checked rational guard and endpoint. -/
theorem rational_enn1 :
    HirotaFirstCompanionEntwining.Guard
        (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) ∧
      Enn1Charts (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) ∧
      EntwiningTetrahedron.leftPath originalInverse firstInverse firstInverse firstInverse
          (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) =
        ![1 / 2, 2, 1 / 2, 3, 1, 1 / 3] ∧
      EntwiningTetrahedron.rightPath originalInverse firstInverse firstInverse firstInverse
          (![1 / 2, 2 / 3, 1 / 2, 1, 1, 1] : State ℚ) =
        ![1 / 2, 2, 1 / 2, 3, 1, 1 / 3] := by
  refine ⟨HirotaFirstCompanionEntwining.rational_guard,
    enn1_charts _ HirotaFirstCompanionEntwining.rational_guard, ?_⟩
  simpa only [originalInverse_fun, firstInverse_fun] using
    HirotaFirstCompanionEntwining.rational_endpoints

/-- The second literal inverse equation retains the checked rational guard and endpoint. -/
theorem rational_enn2 :
    HirotaThirdCompanionEntwining.Guard
        (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) ∧
      Enn2Charts (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) ∧
      EntwiningTetrahedron.leftPath thirdInverse thirdInverse thirdInverse originalInverse
          (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) =
        ![1 / 3, 1, 1 / 2, 3, 2, 1 / 2] ∧
      EntwiningTetrahedron.rightPath thirdInverse thirdInverse thirdInverse originalInverse
          (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) =
        ![1 / 3, 1, 1 / 2, 3, 2, 1 / 2] := by
  refine ⟨HirotaThirdCompanionEntwining.rational_guard,
    enn2_charts _ HirotaThirdCompanionEntwining.rational_guard, ?_⟩
  simpa only [originalInverse_fun, thirdInverse_fun] using
    HirotaThirdCompanionEntwining.rational_endpoints

/-- The seventh literal inverse equation retains the checked rational guard and endpoint. -/
theorem rational_enn7 :
    HirotaCompanionSeven.Guard (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) ∧
      Enn7Charts (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) ∧
      EntwiningTetrahedron.leftPath firstInverse firstInverse third third
          (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) =
        ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3] ∧
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third
          (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) =
        ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3] := by
  refine ⟨HirotaCompanionSeven.rational_guard,
    enn7_charts _ HirotaCompanionSeven.rational_guard, ?_⟩
  simpa only [firstInverse_fun, thirdInverse_fun] using HirotaCompanionSeven.rational_endpoints

end IntegrableSystems.Simplex.TrackT.HirotaInverseEquations
