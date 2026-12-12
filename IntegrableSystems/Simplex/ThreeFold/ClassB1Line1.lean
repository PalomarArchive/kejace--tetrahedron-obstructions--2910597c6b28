module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1M1M10a
public import IntegrableSystems.Simplex.ThreeFold.ClassB1M1M10b
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Pa
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Pb
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Ma
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Mb

/-!
# Complete Line 1 Elimination (`v₁ = v₂, v₃ = 0, v₁ ≠ 0`) for Arbitrary-Degree Class `B₁` Three-Folds

Combines:
- `ClassB1M1M10a.classB1_m1m10_ne_norm` and `ClassB1M1M10b.classB1_m1m10_eq_norm` (`v₁ = -1, v₂ = -1, v₃ = 0`),
- `ClassB1Line1Pa.classB1_L1p_ne_norm` and `ClassB1Line1Pb.classB1_L1p_eq_norm` (`1 ≤ v₁`),
- `ClassB1Line1Ma.classB1_L1m_ne_norm` and `ClassB1Line1Mb.classB1_L1m_eq_norm` (`v₁ ≤ -2`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Line1

open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1M1M10a
open IntegrableSystems.Simplex.ThreeFold.ClassB1M1M10b
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Pa
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Pb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Ma
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Mb

universe u

/-- Exhaustive elimination of Line 1 (`v₂ = v₁, v₃ = 0, v₁ ≠ 0`) for all `c₁ ≠ 0, c₂ ≠ 0`. -/
theorem classB1_line1_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hv2 : v₂ = v₁) (hv3 : v₃ = 0) (hv1ne : v₁ ≠ 0) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases hpos : 1 ≤ v₁
  · by_cases hceq : c₁ = c₂
    · exact classB1_L1p_eq_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hpos hv2 hv3 hceq.symm
    · exact classB1_L1p_ne_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hpos hv2 hv3 hceq
  · by_cases hm1 : v₁ = -1
    · by_cases hceq : c₁ = c₂
      · exact classB1_m1m10_eq_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hm1 hv2 hv3 hceq.symm
      · exact classB1_m1m10_ne_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hm1 hv2 hv3 hceq
    · have hle : v₁ ≤ -2 := by omega
      by_cases hceq : c₁ = c₂
      · exact classB1_L1m_eq_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hle hv2 hv3 hceq.symm
      · exact classB1_L1m_ne_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hle hv2 hv3 hceq

end IntegrableSystems.Simplex.ThreeFold.ClassB1Line1
