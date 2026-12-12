module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1a1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1a2
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD2
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD3a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD3b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD4
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD5a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD5b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD6a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD6b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD7a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD7b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH1a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH1b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH2a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH2b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH3a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH3b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH4
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH5a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH5b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH7a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH7b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH8

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1GenD

open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1a1
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1a2
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD1b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD2
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD3a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD3b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD4
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD5a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD5b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD6a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD6b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD7a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD7b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH1a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH1b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH2a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH2b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH3a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH3b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH4
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH5a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH5b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH6b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH7a
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH7b
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenDH8

universe u

theorem classB1_genD_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hnL1 : ¬(v₁ = v₂ ∧ v₃ = 0))
    (hnPA : ¬(v₁ = v₂ ∧ 0 ≤ v₁))
    (hnPB : ¬(v₃ = 0 ∧ v₂ ≤ -2))
    (hd : v₁ < v₃) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases hD1 : v₃ = v₁ + 1
  · by_cases hv2ge : 0 ≤ v₂
    · exact classB1_c1b_D1_Bp_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge hD1 (fun h ↦ hnPA ⟨h, by omega⟩)
    · by_cases hv2m1 : v₂ = -1
      · have hv1ne : v₁ ≠ -1 := fun h ↦ hnL1 ⟨by omega, by omega⟩
        exact classB1_c1b_D1_B0_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2m1 hD1 hv1ne
      · have hv2le : v₂ ≤ -2 := by omega
        have hv1ne : v₁ ≠ -1 := fun h ↦ hnPB ⟨by omega, hv2le⟩
        by_cases hsub : v₁ + v₂ + 2 = 0
        · exact classB1_c1b_D1_Bm_sub_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2le (by omega)
        · exact classB1_c1b_D1_Bm_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hD1 hv1ne hsub
  · have hd2 : v₁ + 2 ≤ v₃ := by omega
    by_cases hHD1 : v₁ = -1 ∧ 0 ≤ v₂
    · rcases hHD1 with ⟨hv1, hv2ge⟩
      have hv3p : 1 ≤ v₃ := by omega
      rcases lt_trichotomy v₃ (v₂ + 1) with h1l | h1e | h1g
      · exact classB1_cHD1_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2ge hv3p h1l
      · exact classB1_cHD1_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2ge h1e
      · rcases lt_trichotomy v₃ (2 * v₂ + 2) with h2l | h2e | h2g
        · exact classB1_cHD1_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2ge h1g h2l
        · exact classB1_cHD1_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2ge h2e
        · exact classB1_cHD1_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1 hv2ge h2g
    · by_cases hHD2 : v₃ = 0
      · have hv1le : v₁ ≤ -2 := by omega
        by_cases hv2m1 : v₂ = -1
        · exact classB1_cHD2_B0_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2m1 hHD2
        · have hv2ge : 0 ≤ v₂ := by
            by_contra hlt; exact hnPB ⟨hHD2, by omega⟩
          rcases lt_trichotomy (v₁ + v₂ + 2) 0 with h1l | h1e | h1g
          · rcases lt_trichotomy (v₁ + 2 * v₂ + 3) 0 with h2l | h2e | h2g
            · exact classB1_cHD2_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2ge hHD2 h2l
            · exact classB1_cHD2_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2ge hHD2
            · exact classB1_cHD2_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2ge hHD2 h1l h2g
          · exact classB1_cHD2_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2ge hHD2
          · exact classB1_cHD2_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2ge hHD2 h1g
      · by_cases hHD3 : v₁ - 2 * v₃ + 1 = 0
        · have hv1eq : v₁ = 2 * v₃ - 1 := by omega
          have hv3le : v₃ ≤ -1 := by omega
          by_cases hv2ge : 0 ≤ v₂
          · rcases lt_trichotomy (v₂ + v₃ + 1) 0 with h1l | h1e | h1g
            · rcases lt_trichotomy (2 * v₂ + v₃ + 2) 0 with h2l | h2e | h2g
              · exact classB1_cHD3_Bp_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq hv2ge hv3le h2l
              · exact classB1_cHD3_Bp_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2ge (by omega)
              · exact classB1_cHD3_Bp_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq hv2ge hv3le h1l h2g
            · exact classB1_cHD3_Bp_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq (by omega) hv3le
            · exact classB1_cHD3_Bp_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq hv2ge hv3le h1g
          · by_cases hv2m1 : v₂ = -1
            · exact classB1_cHD3_B0_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq hv2m1 hv3le
            · have hv2le : v₂ ≤ -2 := by omega
              rcases lt_trichotomy (v₂ - v₃ + 1) 0 with h1l | h1e | h1g
              · exact classB1_cHD3_Bm_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq hv2le hv3le h1l
              · exact classB1_cHD3_Bm_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq (by omega) hv3le
              · rcases lt_trichotomy (2 * v₂ - v₃ + 2) 0 with h2l | h2e | h2g
                · exact classB1_cHD3_Bm_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq hv2le hv3le h1g h2l
                · exact classB1_cHD3_Bm_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ (by omega) hv2le (by omega)
                · exact classB1_cHD3_Bm_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1eq hv2le hv3le h2g
        · by_cases hv2ge : 0 ≤ v₂
          · have hneq : v₁ ≠ v₂ := fun h ↦ hnPA ⟨h, by omega⟩
            have hv1ne : v₁ ≠ -1 := fun h ↦ hHD1 ⟨h, hv2ge⟩
            rcases lt_trichotomy (v₃ - v₁) (v₂ + 2) with h1l | h1e | h1g
            · exact classB1_c1b_Bp_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge hd2 h1l hneq hv1ne hHD2
            · exact classB1_c1b_Bp_eq1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge (by omega) hneq hv1ne (by omega) (by omega)
            · rcases lt_trichotomy (v₃ - v₁) (2 * v₂ + 3) with h2l | h2e | h2g
              · exact classB1_c1b_Bp_mid_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge h1g h2l hneq hv1ne hHD2 hHD3
              · exact classB1_c1b_Bp_eq2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge (by omega) hneq hv1ne (by omega) (by omega)
              · exact classB1_c1b_Bp_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2ge h2g hneq hv1ne hHD2 hHD3
          · by_cases hv2m1 : v₂ = -1
            · by_cases h1 : v₁ ≠ -1 ∧ 6 * v₁ - 11 * v₃ + 6 ≠ 0
              · exact classB1_c1b_B0_s1b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2m1 hd2 h1.1 hHD3 h1.2
              · exact classB1_c1b_B0_s2b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2m1 hd2 hHD3 (by omega) (by omega)
            · have hv2le : v₂ ≤ -2 := by omega
              rcases lt_trichotomy (v₃ - v₁) (-v₂) with h1l | h1e | h1g
              · by_cases hv1ne : v₁ ≠ -1
                · exact classB1_c1b_Bm_lt1_s1b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hHD2 hd2 h1l hHD3 hv1ne
                · exact classB1_c1b_Bm_lt1_s0b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hHD2 hd2 h1l hHD3 (by omega)
              · have hneq : v₁ ≠ v₂ := by omega
                by_cases hv1ne : v₁ ≠ -1
                · exact classB1_c1b_Bm_eq1_s1b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le (by omega) hneq (by omega) hv1ne
                · exact classB1_c1b_Bm_eq1_s0b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le (by omega) hneq (by omega) (by omega)
              · rcases lt_trichotomy (v₃ - v₁) (-2 * v₂ - 1) with h2l | h2e | h2g
                · by_cases hv1ne : v₁ ≠ -1
                  · exact classB1_c1b_Bm_mid_s1b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hHD2 h1g h2l hHD3 hv1ne
                  · exact classB1_c1b_Bm_mid_s0b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hHD2 h1g h2l hHD3 (by omega)
                · by_cases hacc : 2 * v₁ - 3 * v₂ - 1 ≠ 0
                  · exact classB1_c1b_Bm_eq2_s0b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le (by omega) (by omega) (by omega) hacc
                  · exact classB1_c1b_Bm_eq2_s2b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le (by omega) (by omega) (by omega) (by omega)
                · by_cases hv1ne : v₁ ≠ -1
                  · exact classB1_c1b_Bm_gt2_s1b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hHD2 h2g hHD3 hv1ne
                  · exact classB1_c1b_Bm_gt2_s0b_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv2le hHD2 h2g hHD3 (by omega)

end IntegrableSystems.Simplex.ThreeFold.ClassB1GenD
