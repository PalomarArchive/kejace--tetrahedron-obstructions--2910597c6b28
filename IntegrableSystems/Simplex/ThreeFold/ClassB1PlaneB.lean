module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2a1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2a2
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2c
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB3a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB3b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB4

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB

open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB1
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2a1
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2a2
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2c
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB2b
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB3a
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB3b
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB4

universe u

theorem classB1_planeB_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ ≤ -2) (hv3 : v₃ = 0) (hneq : v₁ ≠ v₂) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases h1 : 0 ≤ v₁
  · exact classB1_planeBpos_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ h1 hv2 hv3
  · by_cases hm1 : v₁ = -1
    · exact classB1_c3c_ray_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hm1 hv2 hv3
    · have hv1le : v₁ ≤ -2 := by omega
      by_cases hlt : v₁ < v₂
      · by_cases h2 : v₁ ≤ 2 * v₂
        · exact classB1_c3a_lt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2 hv3 h2
        · exact classB1_c3a_lt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2 hv3 (by omega) hlt
      · have hgt : v₂ < v₁ := by omega
        rcases lt_trichotomy (3 * v₁ - 2 * v₂ - 2) 0 with h3lt | h3eq | h3gt
        · exact classB1_c3a_gt1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2 hv3 hgt h3lt
        · set k : ℤ := v₁ / 2
          have hk1 : v₁ = 2 * k := by omega
          have hk2 : v₂ = 3 * k - 1 := by omega
          have hkle : k ≤ -1 := by omega
          rw [hk1] at hF₁; rw [hk2] at hF₂
          exact classB1_c3a_eq32_norm (v₂ := v₂) hc1 hc2 hF₀ hF₁ hF₂ hF₃ hkle hv3
        · rcases lt_trichotomy (2 * v₁ - v₂ - 1) 0 with h2lt | h2eq | h2gt
          · exact classB1_c3a_gt2_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2 hv3 h3gt h2lt
          · exact classB1_c3a_eq21_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) hv3
          · rcases lt_trichotomy (2 * v₁ - v₂ - 2) 0 with hdl | hde | hdg
            · omega
            · exact classB1_c3a_deep_eq_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le (by omega) hv3
            · exact classB1_c3a_deep_lt_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hv1le hv2 hv3 hdg

end IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB
