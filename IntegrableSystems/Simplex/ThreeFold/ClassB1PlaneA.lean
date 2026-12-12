module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA2
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA3
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA4

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA

open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA1
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA2
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA3
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA4

universe u

theorem classB1_planeA_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv1 : 0 ≤ v₁) (hv2 : v₂ = v₁) (hv3 : v₃ ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases hneg : v₃ < 0
  · exact classB1_planeAneg_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hneg
  · have hpos : 0 < v₃ := by omega
    by_cases hle : v₃ ≤ v₁
    · exact classB1_planeApos_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 hpos hle
    · rcases lt_trichotomy v₃ (v₁ + 1) with h1l | h1e | h1g
      · omega
      · exact classB1_c2b_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 h1e
      · rcases lt_trichotomy v₃ (2 * v₁ + 2) with h2l | h2e | h2g
        · exact classB1_c2b_mid1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 h1g h2l
        · exact classB1_c2b_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 h2e
        · rcases lt_trichotomy v₃ (3 * v₁ + 3) with h3l | h3e | h3g
          · exact classB1_c2b_mid2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 h2g h3l
          · exact classB1_c2b_eq3_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 h3e
          · exact classB1_c2b_gt3_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2 h3g

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA
