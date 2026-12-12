module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA2
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA3
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA4
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA5a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA5b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA6a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA6b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH2a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH2b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH3a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH3b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH4

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenA

open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA1
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA2
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA3
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA4
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA5a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA5b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA6a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA6b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH1
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH2a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH2b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH3a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH3b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenAH4

universe u

theorem classB1_genA_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (_hnL1 : ¬(v₁ = v₂ ∧ v₃ = 0))
    (hnPA : ¬(v₁ = v₂ ∧ 0 ≤ v₁))
    (hnPB : ¬(v₃ = 0 ∧ v₂ ≤ -2))
    (hd : v₃ ≤ v₁) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases hha : 2 * v₁ - v₂ - v₃ + 1 = 0
  · by_cases hv1ge : 0 ≤ v₁
    · exact classB1_cHA_v1ge0_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1ge (by omega) hd
    · by_cases hv1m1 : v₁ = -1
      · exact classB1_cHA_v1m1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1m1 (by omega) (by omega)
      · have hv1le : v₁ ≤ -2 := by omega
        by_cases hv2m1 : v₂ = -1
        · exact classB1_cHA_B0_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2m1 (by omega)
        · by_cases hv2ge : 0 ≤ v₂
          · rcases lt_trichotomy v₃ (3 * v₁ + 3) with hlt | heq | hgt
            · exact classB1_cHA_Bp_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) hlt
            · exact classB1_cHA_Bp_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) heq
            · exact classB1_cHA_Bp_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) hgt (by omega)
          · have hv2m : 2 * v₁ + 3 ≤ v₃ := by omega
            rcases lt_trichotomy (3 * v₁ - 2 * v₃ + 3) 0 with h1l | h1e | h1g
            · exact classB1_cHA_Bm_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) hv2m hd h1l
            · set k : ℤ := v₂ + 1
              have hk1 : v₁ = 2 * k - 1 := by omega
              have hk2 : v₂ = k - 1 := by omega
              have hk3 : v₃ = 3 * k := by omega
              have hkle : k ≤ -1 := by omega
              rw [hk1] at hF₁; rw [hk2] at hF₂; rw [hk3] at hF₃
              exact classB1_cHA_Bm_eq1_norm (v₂ := v₂) (v₃ := v₃) hc1 hc2 hF₀ hF₁ hF₂ hF₃ hkle
            · rcases lt_trichotomy (5 * v₁ - 3 * v₃ + 5) 0 with h2l | h2e | h2g
              · exact classB1_cHA_Bm_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) hv2m hd h1g h2l
              · set k : ℤ := v₂ + 1
                have hk1 : v₁ = 3 * k - 1 := by omega
                have hk2 : v₂ = k - 1 := by omega
                have hk3 : v₃ = 5 * k := by omega
                have hkle : k ≤ -1 := by omega
                rw [hk1] at hF₁; rw [hk2] at hF₂; rw [hk3] at hF₃
                exact classB1_cHA_Bm_eq2_norm (v₂ := v₂) (v₃ := v₃) hc1 hc2 hF₀ hF₁ hF₂ hF₃ hkle
              · exact classB1_cHA_Bm_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) hv2m hd h2g
  · by_cases hv2ge : 0 ≤ v₂
    · have hneq : v₁ ≠ v₂ := fun h ↦ hnPA ⟨h, by omega⟩
      rcases lt_trichotomy (v₁ - v₃) v₂ with h1l | h1e | h1g
      · exact classB1_c1a_Bp_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge hd h1l hneq hha
      · exact classB1_c1a_Bp_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2ge (by omega) (by omega)
      · rcases lt_trichotomy (v₁ - v₃) (2 * v₂ + 1) with h2l | h2e | h2g
        · exact classB1_c1a_Bp_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge h1g h2l hneq hha
        · exact classB1_c1a_Bp_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2ge (by omega) (by omega)
        · exact classB1_c1a_Bp_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge h2g hneq hha
    · by_cases hv2m1 : v₂ = -1
      · exact classB1_c1a_B0_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2m1 hd (by omega)
      · have hv2le : v₂ ≤ -2 := by omega
        have hv3ne : v₃ ≠ 0 := fun h ↦ hnPB ⟨h, hv2le⟩
        rcases lt_trichotomy (v₁ - v₃) (-v₂ - 2) with h1l | h1e | h1g
        · exact classB1_c1a_Bm_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hv3ne hd h1l hha
        · exact classB1_c1a_Bm_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2le hv3ne (by omega)
        · rcases lt_trichotomy (v₁ - v₃) (-2 * v₂ - 3) with h2l | h2e | h2g
          · exact classB1_c1a_Bm_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hv3ne h1g h2l hha
          · exact classB1_c1a_Bm_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2le hv3ne (by omega)
          · exact classB1_c1a_Bm_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hv3ne h2g hha

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenA
