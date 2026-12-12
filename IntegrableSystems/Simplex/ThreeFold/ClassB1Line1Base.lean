module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

/-!
# 1-Variable `HasJet` Step Engine and Exact Row/Column Scaling Identities for Line 1 (`ClassB1Line1Base`)

Provides:
1. 1-variable `HasJP` block realization (`BlkHasJP`), curve constructors (`mkB1CurveBlockA_jp`,
   `mkB1CurveBlockD_jp`), and staged step lemmas (`b1_step_jp_full`, `b1_step_jp_noX1n`,
   `b1_step_jp_noX3n`) directly over `RatFunc K` using `hasJet_eval_ratFunc` (valid up to
   precision `p ≤ m`, 100% independent of higher-order Taylor perturbations of `F₀, F₁, F₂, F₃`).
2. Exact algebraic identities (`l2_x1n_scale_id` and `r2_x3n_scale_id`) for left-diagonal
   scaling `w' = diag(μ, 2) * w` and right-diagonal scaling `u' = u * diag(2, ν)`, which
   cancel the perturbation-dependent `L2.x1n(1)` / `R2.x3n(1)` identically by `ring`.
3. Universal 3-way `by_cases` finishers (`finish_line1p_of_scale`, `finish_line1m_of_scale`)
   producing `B1NormGoal F₀ F₁ F₂ F₃` directly over `RatFunc K`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Base

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
open IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

universe u

section JP1Var

variable {K : Type u} [Field K]

/-- 1-variable `HasJP` realization of a `2 × 2` block over `RatFunc K`. -/
def BlkHasJP (M : Matrix (Fin 2) (Fin 2) (RatFunc K)) (j : BlkJet K) : Prop :=
  HasJP (M 0 0) j.a ∧ HasJP (M 0 1) j.b ∧ HasJP (M 1 0) j.c ∧ HasJP (M 1 1) j.d

theorem hasJP_ne_zero {f : RatFunc K} {j : JetPair K} (h : HasJP f j)
    (hp : 1 ≤ j.p) (hc : listCoeff j.cs 0 ≠ 0) : f ≠ 0 :=
  hasJet_ne_zero hp h hc

theorem hasJP_to_hasOrdVal {f : RatFunc K} {j : JetPair K} (h : HasJP f j)
    (hp : 1 ≤ j.p) (hc : listCoeff j.cs 0 ≠ 0) : HasOrdVal f j.tv (listCoeff j.cs 0) :=
  hasJet_to_hasOrdVal hp h hc

theorem hasJP_C (p : ℕ) (c : K) : HasJP (RatFunc.C c) ⟨p, 0, [c]⟩ :=
  hasJet_C p c

theorem hasJet_X_zpow_k (p : ℕ) (k : ℤ) :
    HasJet p ((RatFunc.X : RatFunc K) ^ k) k [1] :=
  ⟨0, ⟨0, hasVal0_zero⟩, by
    simp only [polyOfList_singleton, rfPoly, map_one, mul_zero, add_zero]
    exact div_self (zpow_ne_zero k (RatFunc.X_ne_zero (K := K)))⟩

theorem hasJP_X_zpow_mul_C (p : ℕ) (k : ℤ) (c : K) :
    HasJP (RatFunc.C c * (RatFunc.X : RatFunc K) ^ k) ⟨p, k, [c]⟩ := by
  have h := hasJet_mul (hasJet_C p c) (hasJet_X_zpow_k p k)
  simp only [zero_add] at h
  refine hasJet_of_mod h ?_
  obtain ⟨q, hq⟩ := polyOfList_mulTrunc_mod p [c] [1]
  refine ⟨-q, ?_⟩
  have h1 : polyOfList [c] * polyOfList [1] = polyOfList [c] := by simp [polyOfList]
  linear_combination h1 - hq

/-- Transfer `HasJet` between two lists representing the same element at order `0`. -/
private theorem hasJet_transfer {p : ℕ} {f g : RatFunc K} {k : ℤ} {a b : List K}
    (ha : HasJet p f 0 a) (hb : HasJet p f 0 b) (hg : HasJet p g k a) :
    HasJet p g k b := by
  obtain ⟨ra, ⟨ca, hca⟩, eq_a⟩ := ha
  obtain ⟨rb, ⟨cb, hcb⟩, eq_b⟩ := hb
  obtain ⟨rg, ⟨cg, hcg⟩, eq_g⟩ := hg
  simp only [zpow_zero, div_one] at eq_a eq_b
  refine ⟨rg + rb - ra, ⟨cg + cb - ca, hasVal0_sub (hasVal0_add hcg hcb) hca⟩, ?_⟩
  linear_combination eq_g + eq_b - eq_a

/-- Exact `HasJP` evaluation of `F : RatFunc K` at `X^m` (`1 ≤ p ≤ m`). -/
theorem hasJP_eval_X_pow [CharZero K] {F : RatFunc K} {v : ℤ} {c : K}
    (hF : HasOrdVal F v c) {p m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let r : RatFunc K := RatFunc.X ^ (m : ℤ)
    F.denom.eval₂ ι r ≠ 0 ∧ HasJP (RatFunc.eval ι r F) ⟨p, v * (m : ℤ), [c]⟩ := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set r : RatFunc K := RatFunc.X ^ (m : ℤ)
  have hr : HasJet p r (m : ℤ) (1 :: []) := hasJet_X_zpow_k p (m : ℤ)
  obtain ⟨hden, hjet⟩ := hasJet_eval_ratFunc (RingHom.id K) hF hp hpm hr
  refine ⟨hden, ?_⟩
  have h1z : HasJet p (1 : RatFunc K) 0 (listZpow p v [1]) := by
    simpa only [one_zpow] using hasJet_zpow_one hp (hasJet_one (L := K) p) v
  have hcz : HasJet p (RatFunc.C c) 0 (listScale c (listZpow p v [1])) := by
    have hm := hasJet_mul (hasJet_C p c) h1z
    simp only [mul_one, zero_add] at hm
    refine hasJet_of_mod hm ?_
    obtain ⟨qm, hqm⟩ := polyOfList_mulTrunc_mod p [c] (listZpow p v [1])
    refine ⟨-qm, ?_⟩
    have h1 : polyOfList [c] * polyOfList (listZpow p v [1]) =
        polyOfList (listScale c (listZpow p v [1])) := by
      rw [polyOfList_singleton, polyOfList_scale]
    linear_combination h1 - hqm
  exact hasJet_transfer hcz (hasJet_C p c) hjet

/-- Staged `HasJP` division via `JPDivOK` (no `listInv`). -/
theorem hasJP_div_ok {f g : RatFunc K} {jn jd jq : JetPair K}
    (hf : HasJP f jn) (hg : HasJP g jd) (hok : JPDivOK jn jd jq) :
    HasJP (f / g) jq ∧ g ≠ 0 :=
  ⟨hasJP_div_of_mul hf hg hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2,
   hasJP_ne_zero hg hok.1 hok.2.1⟩

theorem hasJP_add_q {f g : RatFunc K} {jx jy : JetPair K} {tm : TSumMode}
    (hf : HasJP f jx) (hg : HasJP g jy) (hc : TSumCondQ tm jx jy) :
    HasJP (f + g) (jpAdd tm jx jy) ∧ f + g ≠ 0 :=
  hasJP_add hf hg (tSumCond_of_Q hc)

theorem hasJP_sub_q {f g : RatFunc K} {jx jy : JetPair K} {tm : TSumMode}
    (hf : HasJP f jx) (hg : HasJP g jy) (hc : TSumCondQ tm jx (jpNeg jy)) :
    HasJP (f - g) (jpAdd tm jx (jpNeg jy)) ∧ f - g ≠ 0 :=
  hasJP_sub hf hg (tSumCond_of_Q hc)

/-- Staged `HasJP` evaluation of `F : RatFunc K` at `r : RatFunc K` up to precision `p ≤ m`. -/
def JPEval1OK (m : ℕ) (v : ℤ) (c : K) (jr jf : JetPair K) : Prop :=
  1 ≤ jr.p ∧ jr.p ≤ m ∧ jr.tv = (m : ℤ) ∧ (∃ rest, jr.cs = 1 :: rest) ∧
  jf.p ≤ jr.p ∧ v * (m : ℤ) = jf.tv ∧
  listEqTo jf.p (listScale c (listZpow jr.p v jr.cs)) jf.cs

theorem hasJP_eval_ratFunc_ok [CharZero K] {F : RatFunc K} {v : ℤ} {c : K}
    (hF : HasOrdVal F v c) {r : RatFunc K} {m : ℕ} {jr jf : JetPair K}
    (hr : HasJP r jr) (hok : JPEval1OK m v c jr jf) :
    let ι := RatFunc.C.comp (RingHom.id K)
    F.denom.eval₂ ι r ≠ 0 ∧ HasJP (RatFunc.eval ι r F) jf := by
  obtain ⟨hp1, hpm, htv, ⟨rest, hcs⟩, hple, hftv, hfeq⟩ := hok
  have hr' : HasJet jr.p r (m : ℤ) (1 :: rest) := by
    change HasJet jr.p r jr.tv jr.cs at hr
    rwa [htv, hcs] at hr
  obtain ⟨hden, hjet⟩ := hasJet_eval_ratFunc (RingHom.id K) hF hp1 hpm hr'
  refine ⟨hden, hasJP_cast' (j := ⟨jr.p, v * (m : ℤ), listScale c (listZpow jr.p v (1 :: rest))⟩)
    hjet hple hftv ?_⟩
  simpa [hcs] using hfeq

theorem hasJP_cast_q {f : RatFunc K} {j j' : JetPair K} (h : HasJP f j)
    (hok : JPEq j j') : HasJP f j' :=
  hasJP_cast' h hok.1 hok.2.1 hok.2.2

/-- Curve block `mkB1CurveBlockA` with `HasJP` certification directly over `RatFunc K`. -/
theorem mkB1CurveBlockA_jp [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (m p : ℕ) (hp : 1 ≤ p) (hpm : p ≤ m) (ga de : ℤ)
    {C_c D_c : K} (_hCc : C_c ≠ 0) (hDc : D_c ≠ 0)
    (tm01 tm012 : TSumMode)
    (h01 : TSumCondQ tm01 (jpMul ⟨p, 0, [1]⟩ ⟨p, de, [D_c]⟩)
      (jpMul ⟨p, v₁ * (m : ℤ), [c₁]⟩ ⟨p, ga, [C_c]⟩))
    (h012 : TSumCondQ tm012
      (jpAdd tm01 (jpMul ⟨p, 0, [1]⟩ ⟨p, de, [D_c]⟩) (jpMul ⟨p, v₁ * (m : ℤ), [c₁]⟩ ⟨p, ga, [C_c]⟩))
      (jpMul (jpMul ⟨p, v₂ * (m : ℤ), [c₂]⟩ ⟨p, ga, [C_c]⟩) ⟨p, de, [D_c]⟩))
    (jA jB : JetPair K)
    (hAok : JPDivOK (jpNeg (jpAdd tm012
      (jpAdd tm01 (jpMul ⟨p, 0, [1]⟩ ⟨p, de, [D_c]⟩) (jpMul ⟨p, v₁ * (m : ℤ), [c₁]⟩ ⟨p, ga, [C_c]⟩))
      (jpMul (jpMul ⟨p, v₂ * (m : ℤ), [c₂]⟩ ⟨p, ga, [C_c]⟩) ⟨p, de, [D_c]⟩)))
      (jpMul ⟨p, v₃ * (m : ℤ), [1]⟩ ⟨p, de, [D_c]⟩) jA)
    (hBok : JPDivOK (jpMul (jpMul ⟨p, (m : ℤ), [1]⟩ jA) ⟨p, de, [D_c]⟩) ⟨p, ga, [C_c]⟩ jB)
    (hAp : 1 ≤ jA.p) (hA0 : listCoeff jA.cs 0 ≠ 0) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de (m : ℤ) C_c D_c
    OnB1 ι F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasJP M ⟨jA, jB, ⟨p, ga, [C_c]⟩, ⟨p, de, [D_c]⟩⟩ := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set r : RatFunc K := RatFunc.X ^ (m : ℤ)
  set c : RatFunc K := RatFunc.C C_c * RatFunc.X ^ ga
  set d : RatFunc K := RatFunc.C D_c * RatFunc.X ^ de
  have hr : HasJP r ⟨p, (m : ℤ), [1]⟩ := by simpa [r] using hasJP_X_zpow_mul_C p (m : ℤ) (1 : K)
  have hc : HasJP c ⟨p, ga, [C_c]⟩ := hasJP_X_zpow_mul_C p ga C_c
  have hd : HasJP d ⟨p, de, [D_c]⟩ := hasJP_X_zpow_mul_C p de D_c
  obtain ⟨hd0, hf0⟩ := hasJP_eval_X_pow hF₀ hp hpm
  obtain ⟨hd1, hf1⟩ := hasJP_eval_X_pow hF₁ hp hpm
  obtain ⟨hd2, hf2⟩ := hasJP_eval_X_pow hF₂ hp hpm
  obtain ⟨hd3, hf3⟩ := hasJP_eval_X_pow hF₃ hp hpm
  simp only [zero_mul] at hf0
  have hsum1 := hasJP_add_q (hasJP_mul hf0 hd) (hasJP_mul hf1 hc) h01
  have hsum2 := hasJP_add_q hsum1.1 (hasJP_mul (hasJP_mul hf2 hc) hd) h012
  obtain ⟨ha, hden_nz⟩ := hasJP_div_ok (hasJP_neg hsum2.1) (hasJP_mul hf3 hd) hAok
  obtain ⟨hb, hc_nz⟩ := hasJP_div_ok (hasJP_mul (hasJP_mul hr ha) hd) hc hBok
  set a := -(RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
      RatFunc.eval ι r F₂ * c * d) / (RatFunc.eval ι r F₃ * d)
  set b := r * a * d / c
  have ha_nz : a ≠ 0 := hasJP_ne_zero ha hAp hA0
  have hd_nz : d ≠ 0 := hasJP_ne_zero hd hp (by simpa [listCoeff] using hDc)
  have hr_nz : r ≠ 0 := hasJP_ne_zero hr hp (by simp [listCoeff])
  have hMcr : crossRatio (mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de (m : ℤ) C_c D_c) = r := by
    simp only [mkB1CurveBlockA, crossRatio, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change b * c / (a * d) = r
    dsimp only [b]; field_simp [ha_nz, hc_nz, hd_nz]
  have hdet_nz : (mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de (m : ℤ) C_c D_c).det ≠ 0 := by
    simp only [mkB1CurveBlockA, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change a * d - b * c ≠ 0
    have hbc_eq : b * c = r * (a * d) := by dsimp only [b]; field_simp [hc_nz]
    rw [hbc_eq]
    have h1 := hasOrdVal_mul (hasJP_to_hasOrdVal ha hAp hA0) (hasJP_to_hasOrdVal hd hp (by simpa [listCoeff] using hDc))
    have h2 := hasOrdVal_mul (hasOrdVal_X_zpow (L := K) (m : ℤ)) h1
    rw [sub_eq_add_neg]
    exact hasOrdVal_ne_zero (hasOrdVal_add_lt h1 (hasOrdVal_neg h2) (by omega))
  refine ⟨⟨hdet_nz, ha_nz, hd_nz, hMcr.symm ▸ hd0, hMcr.symm ▸ hd1, hMcr.symm ▸ hd2, hMcr.symm ▸ hd3, ?_⟩,
    hMcr.symm ▸ hr_nz, ha, hb, hc, hd⟩
  simp only [evalB1]; rw [hMcr]
  simp only [mkB1CurveBlockA, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
    RatFunc.eval ι r F₂ * c * d + RatFunc.eval ι r F₃ * a * d = 0
  have hF3_nz : RatFunc.eval ι r F₃ ≠ 0 := fun h0 ↦ hden_nz (by rw [h0, zero_mul])
  dsimp only [a]; field_simp [hF3_nz, hd_nz]; ring

/-- Curve block `mkB1CurveBlockD` with `HasJP` certification directly over `RatFunc K`. -/
theorem mkB1CurveBlockD_jp [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (m p : ℕ) (hp : 1 ≤ p) (hpm : p ≤ m) (ga al : ℤ)
    {C_c A_c : K} (_hCc : C_c ≠ 0) (hAc : A_c ≠ 0)
    (tm02 tm023 : TSumMode)
    (h02 : TSumCondQ tm02 ⟨p, 0, [1]⟩ (jpMul ⟨p, v₂ * (m : ℤ), [c₂]⟩ ⟨p, ga, [C_c]⟩))
    (h023 : TSumCondQ tm023
      (jpAdd tm02 ⟨p, 0, [1]⟩ (jpMul ⟨p, v₂ * (m : ℤ), [c₂]⟩ ⟨p, ga, [C_c]⟩))
      (jpMul ⟨p, v₃ * (m : ℤ), [1]⟩ ⟨p, al, [A_c]⟩))
    (jD jB : JetPair K)
    (hDok : JPDivOK (jpNeg (jpMul ⟨p, v₁ * (m : ℤ), [c₁]⟩ ⟨p, ga, [C_c]⟩))
      (jpAdd tm023 (jpAdd tm02 ⟨p, 0, [1]⟩ (jpMul ⟨p, v₂ * (m : ℤ), [c₂]⟩ ⟨p, ga, [C_c]⟩))
        (jpMul ⟨p, v₃ * (m : ℤ), [1]⟩ ⟨p, al, [A_c]⟩)) jD)
    (hBok : JPDivOK (jpMul (jpMul ⟨p, (m : ℤ), [1]⟩ ⟨p, al, [A_c]⟩) jD) ⟨p, ga, [C_c]⟩ jB)
    (hDp : 1 ≤ jD.p) (hD0 : listCoeff jD.cs 0 ≠ 0) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al (m : ℤ) C_c A_c
    OnB1 ι F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasJP M ⟨⟨p, al, [A_c]⟩, jB, ⟨p, ga, [C_c]⟩, jD⟩ := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set r : RatFunc K := RatFunc.X ^ (m : ℤ)
  set c : RatFunc K := RatFunc.C C_c * RatFunc.X ^ ga
  set a : RatFunc K := RatFunc.C A_c * RatFunc.X ^ al
  have hr : HasJP r ⟨p, (m : ℤ), [1]⟩ := by simpa [r] using hasJP_X_zpow_mul_C p (m : ℤ) (1 : K)
  have hc : HasJP c ⟨p, ga, [C_c]⟩ := hasJP_X_zpow_mul_C p ga C_c
  have ha : HasJP a ⟨p, al, [A_c]⟩ := hasJP_X_zpow_mul_C p al A_c
  obtain ⟨hd0, hf0⟩ := hasJP_eval_X_pow hF₀ hp hpm
  obtain ⟨hd1, hf1⟩ := hasJP_eval_X_pow hF₁ hp hpm
  obtain ⟨hd2, hf2⟩ := hasJP_eval_X_pow hF₂ hp hpm
  obtain ⟨hd3, hf3⟩ := hasJP_eval_X_pow hF₃ hp hpm
  simp only [zero_mul] at hf0
  have hden1 := hasJP_add_q hf0 (hasJP_mul hf2 hc) h02
  have hden2 := hasJP_add_q hden1.1 (hasJP_mul hf3 ha) h023
  obtain ⟨hd, hden_nz⟩ := hasJP_div_ok (hasJP_neg (hasJP_mul hf1 hc)) hden2.1 hDok
  obtain ⟨hb, hc_nz⟩ := hasJP_div_ok (hasJP_mul (hasJP_mul hr ha) hd) hc hBok
  set d := -(RatFunc.eval ι r F₁ * c) /
      (RatFunc.eval ι r F₀ + RatFunc.eval ι r F₂ * c + RatFunc.eval ι r F₃ * a)
  set b := r * a * d / c
  have ha_nz : a ≠ 0 := hasJP_ne_zero ha hp (by simpa [listCoeff] using hAc)
  have hd_nz : d ≠ 0 := hasJP_ne_zero hd hDp hD0
  have hr_nz : r ≠ 0 := hasJP_ne_zero hr hp (by simp [listCoeff])
  have hMcr : crossRatio (mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al (m : ℤ) C_c A_c) = r := by
    simp only [mkB1CurveBlockD, crossRatio, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change b * c / (a * d) = r
    dsimp only [b]; field_simp [ha_nz, hc_nz, hd_nz]
  have hdet_nz : (mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al (m : ℤ) C_c A_c).det ≠ 0 := by
    simp only [mkB1CurveBlockD, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change a * d - b * c ≠ 0
    have hbc_eq : b * c = r * (a * d) := by dsimp only [b]; field_simp [hc_nz]
    rw [hbc_eq]
    have h1 := hasOrdVal_mul (hasJP_to_hasOrdVal ha hp (by simpa [listCoeff] using hAc))
      (hasJP_to_hasOrdVal hd hDp hD0)
    have h2 := hasOrdVal_mul (hasOrdVal_X_zpow (L := K) (m : ℤ)) h1
    rw [sub_eq_add_neg]
    exact hasOrdVal_ne_zero (hasOrdVal_add_lt h1 (hasOrdVal_neg h2) (by omega))
  refine ⟨⟨hdet_nz, ha_nz, hd_nz, hMcr.symm ▸ hd0, hMcr.symm ▸ hd1, hMcr.symm ▸ hd2, hMcr.symm ▸ hd3, ?_⟩,
    hMcr.symm ▸ hr_nz, ha, hb, hc, hd⟩
  simp only [evalB1]; rw [hMcr]
  simp only [mkB1CurveBlockD, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change RatFunc.eval ι r F₀ * d + RatFunc.eval ι r F₁ * c +
    RatFunc.eval ι r F₂ * c * d + RatFunc.eval ι r F₃ * a * d = 0
  set den := RatFunc.eval ι r F₀ + RatFunc.eval ι r F₂ * c + RatFunc.eval ι r F₃ * a
  have hden_nz' : den ≠ 0 := hden_nz
  have hd_eq : d = -(RatFunc.eval ι r F₁ * c) / den := rfl
  rw [hd_eq]; field_simp [hden_nz']; dsimp only [den]; ring

end JP1Var

/-! ## Section 2: 1-Variable `HasJP` Step Engine (Full, No-`x1n`, No-`x3n`) -/

section StepJP

variable {K : Type u} [Field K] [CharZero K]

/-- 1-variable `TSumMode` bundle for all 19 binary sums in `solveB1` (including `du, dv, dw`). -/
structure B1StepJPModes where
  du  : TSumMode
  dv  : TSumMode
  dw  : TSumMode
  m10 : TSumMode
  m20 : TSumMode
  m21 : TSumMode
  N   : TSumMode
  T   : TSumMode
  P   : TSumMode
  E   : TSumMode
  b1  : TSumMode
  b2  : TSumMode
  b3  : TSumMode
  t23 : TSumMode
  det : TSumMode
  x1n : TSumMode
  x2n : TSumMode
  x3a : TSumMode
  x3b : TSumMode

/-- Pre-simplified intermediate `JetPair` targets for one 1-variable `HasJP` step. -/
structure B1StepJPData (K : Type u) where
  p0 : ℕ
  j_u0b : JetPair K
  j_u0d : JetPair K
  j_v0b : JetPair K
  j_w0b : JetPair K
  j_ru : JetPair K
  j_rv : JetPair K
  j_rw : JetPair K
  j_f0u : JetPair K
  j_f1u : JetPair K
  j_f2u : JetPair K
  j_f3u : JetPair K
  j_f0v : JetPair K
  j_f1v : JetPair K
  j_f2v : JetPair K
  j_f3v : JetPair K
  j_f0w : JetPair K
  j_f1w : JetPair K
  j_f2w : JetPair K
  j_f3w : JetPair K
  j_det : JetPair K
  j_x1n : JetPair K
  j_x2n : JetPair K
  j_x3n : JetPair K
  j_x1 : JetPair K
  j_x2 : JetPair K
  j_x3 : JetPair K
  j_e1 : JetPair K
  j_e2 : JetPair K
  j_f : JetPair K
  j_uOut : BlkJet K
  j_vOut : BlkJet K
  j_wOut : BlkJet K

/-- Common side conditions for a 1-variable `HasJP` step up through `det` and `x2n`
(used by all 3 variants: full, no-`x1n`, and no-`x3n`). -/
def B1StepJPBaseCond (m : ℕ) (md : B1StepJPModes) (v₁ v₂ v₃ : ℤ) (c₁ c₂ : K)
    (ju jv jw : BlkJet K) (D : B1StepJPData K) : Prop :=
  let j_du := jpAdd md.du (jpMul ju.a ju.d) (jpNeg (jpMul ju.b ju.c))
  let j_dv := jpAdd md.dv (jpMul jv.a jv.d) (jpNeg (jpMul jv.b jv.c))
  let j_dw := jpAdd md.dw (jpMul jw.a jw.d) (jpNeg (jpMul jw.b jw.c))
  let j_m00 := jpMul jv.a ju.a
  let j_m10 := jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)
  let j_m20 := jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)
  let j_m21 := jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)
  let j_m22 := jpMul jw.d jv.d
  let j_K := jpMul (jpMul jv.a jw.a) j_du
  let j_D := jpMul (jpMul jv.d ju.d) j_dw
  let j_N := jpAdd md.N (jpMul (jpMul ju.b jw.d) j_dv) (jpNeg (jpMul (jpMul jv.b jw.c) ju.d))
  let j_T := jpAdd md.T (jpMul (jpMul ju.a jw.b) j_dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.c))
  let j_P := jpAdd md.P (jpMul (jpMul ju.b jw.b) j_dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.d))
  let j_E := jpAdd md.E (jpMul (jpMul j_du j_dv) j_dw) (jpNeg (jpMul j_m20 j_P))
  let j_a11 := jpMul D.j_f0u D.j_u0d
  let j_a12 := jpMul D.j_f1u j_m10
  let j_b1 := jpMul (jpNeg (jpAdd md.b1 (jpMul D.j_f2u j_m10) (jpMul D.j_f3u j_m00))) D.j_u0d
  let j_a21 := D.j_f3v
  let j_a23 := jpMul D.j_f1v j_m20
  let j_b2 := jpNeg (jpAdd md.b2 D.j_f0v (jpMul D.j_f2v j_m20))
  let j_a32 := jpMul D.j_f3w j_m22
  let j_a33 := jpMul (jpMul D.j_f2w j_m21) j_m22
  let j_b3 := jpNeg (jpAdd md.b3 (jpMul D.j_f0w j_m22) (jpMul D.j_f1w j_m21))
  let j_t23 := jpAdd md.t23 (jpMul j_b2 j_a33) (jpNeg (jpMul j_a23 j_b3))
  let j_det_raw := jpNeg (jpAdd md.det (jpMul (jpMul j_a11 j_a23) j_a32) (jpMul (jpMul j_a12 j_a21) j_a33))
  let j_x2n_raw := jpAdd md.x2n (jpMul j_a11 j_t23) (jpNeg (jpMul (jpMul j_b1 j_a21) j_a33))
  TSumCondQ md.du (jpMul ju.a ju.d) (jpNeg (jpMul ju.b ju.c)) ∧
  TSumCondQ md.dv (jpMul jv.a jv.d) (jpNeg (jpMul jv.b jv.c)) ∧
  TSumCondQ md.dw (jpMul jw.a jw.d) (jpNeg (jpMul jw.b jw.c)) ∧
  TSumCondQ md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a) ∧
  TSumCondQ md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a) ∧
  TSumCondQ md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b) ∧
  TSumCondQ md.N (jpMul (jpMul ju.b jw.d) j_dv) (jpNeg (jpMul (jpMul jv.b jw.c) ju.d)) ∧
  TSumCondQ md.T (jpMul (jpMul ju.a jw.b) j_dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.c)) ∧
  TSumCondQ md.P (jpMul (jpMul ju.b jw.b) j_dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.d)) ∧
  TSumCondQ md.E (jpMul (jpMul j_du j_dv) j_dw) (jpNeg (jpMul j_m20 j_P)) ∧
  (1 ≤ j_m00.p ∧ listCoeff j_m00.cs 0 ≠ 0) ∧
  (1 ≤ j_m22.p ∧ listCoeff j_m22.cs 0 ≠ 0) ∧
  (1 ≤ j_D.p ∧ listCoeff j_D.cs 0 ≠ 0) ∧
  JPDivOK (jpMul j_K j_N) j_E D.j_u0b ∧
  JPDivOK (jpMul j_K j_D) j_E D.j_u0d ∧
  JPDivOK (jpNeg j_P) j_E D.j_v0b ∧
  JPDivOK j_T j_K D.j_w0b ∧
  JPDivOK (jpMul D.j_u0b j_m10) (jpMul j_m00 D.j_u0d) D.j_ru ∧
  JPEq (jpMul D.j_v0b j_m20) D.j_rv ∧
  JPDivOK (jpMul D.j_w0b j_m21) j_m22 D.j_rw ∧
  JPEval1OK m 0 1 D.j_ru D.j_f0u ∧ JPEval1OK m v₁ c₁ D.j_ru D.j_f1u ∧
  JPEval1OK m v₂ c₂ D.j_ru D.j_f2u ∧ JPEval1OK m v₃ 1 D.j_ru D.j_f3u ∧
  JPEval1OK m 0 1 D.j_rv D.j_f0v ∧ JPEval1OK m v₁ c₁ D.j_rv D.j_f1v ∧
  JPEval1OK m v₂ c₂ D.j_rv D.j_f2v ∧ JPEval1OK m v₃ 1 D.j_rv D.j_f3v ∧
  JPEval1OK m 0 1 D.j_rw D.j_f0w ∧ JPEval1OK m v₁ c₁ D.j_rw D.j_f1w ∧
  JPEval1OK m v₂ c₂ D.j_rw D.j_f2w ∧ JPEval1OK m v₃ 1 D.j_rw D.j_f3w ∧
  TSumCondQ md.b1 (jpMul D.j_f2u j_m10) (jpMul D.j_f3u j_m00) ∧
  TSumCondQ md.b2 D.j_f0v (jpMul D.j_f2v j_m20) ∧
  TSumCondQ md.b3 (jpMul D.j_f0w j_m22) (jpMul D.j_f1w j_m21) ∧
  TSumCondQ md.t23 (jpMul j_b2 j_a33) (jpNeg (jpMul j_a23 j_b3)) ∧
  TSumCondQ md.det (jpMul (jpMul j_a11 j_a23) j_a32) (jpMul (jpMul j_a12 j_a21) j_a33) ∧
  TSumCondQ md.x2n (jpMul j_a11 j_t23) (jpNeg (jpMul (jpMul j_b1 j_a21) j_a33)) ∧
  JPEq j_det_raw D.j_det ∧
  JPEq j_x2n_raw D.j_x2n ∧
  JPDivOK D.j_x2n D.j_det D.j_x2 ∧
  JPDivOK (jpOne D.p0) D.j_x2 D.j_e2 ∧
  JPEq (jpMul D.j_u0b D.j_e2) D.j_uOut.b ∧
  JPEq (jpMul D.j_u0d D.j_e2) D.j_uOut.d ∧
  JPEq j_m20 D.j_vOut.c ∧
  JPEq D.j_x2 D.j_wOut.a ∧
  JPEq (jpMul D.j_x2 D.j_w0b) D.j_wOut.b

/-- Extra side conditions for `x1n` (omitted only in `b1_step_jp_noX1n`). -/
def B1StepJPX1Cond (md : B1StepJPModes) (ju jv jw : BlkJet K) (D : B1StepJPData K) : Prop :=
  let j_m00 := jpMul jv.a ju.a
  let j_m10 := jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)
  let j_m20 := jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)
  let j_m21 := jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)
  let j_m22 := jpMul jw.d jv.d
  let j_a12 := jpMul D.j_f1u j_m10
  let j_b1 := jpMul (jpNeg (jpAdd md.b1 (jpMul D.j_f2u j_m10) (jpMul D.j_f3u j_m00))) D.j_u0d
  let j_a23 := jpMul D.j_f1v j_m20
  let j_b2 := jpNeg (jpAdd md.b2 D.j_f0v (jpMul D.j_f2v j_m20))
  let j_a32 := jpMul D.j_f3w j_m22
  let j_a33 := jpMul (jpMul D.j_f2w j_m21) j_m22
  let j_b3 := jpNeg (jpAdd md.b3 (jpMul D.j_f0w j_m22) (jpMul D.j_f1w j_m21))
  let j_t23 := jpAdd md.t23 (jpMul j_b2 j_a33) (jpNeg (jpMul j_a23 j_b3))
  let j_x1n_raw := jpAdd md.x1n (jpMul (jpMul (jpNeg j_b1) j_a23) j_a32) (jpNeg (jpMul j_a12 j_t23))
  TSumCondQ md.x1n (jpMul (jpMul (jpNeg j_b1) j_a23) j_a32) (jpNeg (jpMul j_a12 j_t23)) ∧
  JPEq j_x1n_raw D.j_x1n ∧
  JPDivOK D.j_x1n D.j_det D.j_x1 ∧
  JPDivOK (jpOne D.p0) D.j_x1 D.j_e1 ∧
  JPEq (jpMul j_m00 D.j_e1) D.j_uOut.a ∧
  JPEq (jpMul j_m10 D.j_e1) D.j_uOut.c ∧
  JPEq D.j_x1 D.j_vOut.a

/-- Extra side conditions for `x3n` (omitted only in `b1_step_jp_noX3n`). -/
def B1StepJPX3Cond (md : B1StepJPModes) (ju jv jw : BlkJet K) (D : B1StepJPData K) : Prop :=
  let j_m00 := jpMul jv.a ju.a
  let j_m10 := jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)
  let j_m20 := jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)
  let j_m21 := jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)
  let j_m22 := jpMul jw.d jv.d
  let j_a11 := jpMul D.j_f0u D.j_u0d
  let j_a12 := jpMul D.j_f1u j_m10
  let j_b1 := jpMul (jpNeg (jpAdd md.b1 (jpMul D.j_f2u j_m10) (jpMul D.j_f3u j_m00))) D.j_u0d
  let j_a21 := D.j_f3v
  let j_b2 := jpNeg (jpAdd md.b2 D.j_f0v (jpMul D.j_f2v j_m20))
  let j_a32 := jpMul D.j_f3w j_m22
  let j_b3 := jpNeg (jpAdd md.b3 (jpMul D.j_f0w j_m22) (jpMul D.j_f1w j_m21))
  let j_x3_1 := jpMul (jpMul (jpNeg j_a11) j_b2) j_a32
  let j_x3_2 := jpNeg (jpMul (jpMul j_a12 j_a21) j_b3)
  let j_x3_3 := jpMul (jpMul j_b1 j_a21) j_a32
  let j_x3a := jpAdd md.x3a j_x3_1 j_x3_2
  let j_x3n_raw := jpAdd md.x3b j_x3a j_x3_3
  TSumCondQ md.x3a j_x3_1 j_x3_2 ∧
  TSumCondQ md.x3b j_x3a j_x3_3 ∧
  JPEq j_x3n_raw D.j_x3n ∧
  JPDivOK D.j_x3n D.j_det D.j_x3 ∧
  JPDivOK (jpOne D.p0) D.j_x3 D.j_f ∧
  JPEq D.j_f D.j_vOut.d ∧
  JPEq (jpMul D.j_x3 j_m21) D.j_wOut.c ∧
  JPEq (jpMul D.j_x3 j_m22) D.j_wOut.d

omit [CharZero K] in
/-- Helper: entry identities for `revProd (u, v, w)`. -/
private theorem revProd_entries_k (u v w : Matrix (Fin 2) (Fin 2) (RatFunc K)) :
    let M := revProd (u, v, w)
    M 0 0 = v 0 0 * u 0 0 ∧
    M 1 0 = w 0 0 * u 1 0 + w 0 1 * v 1 0 * u 0 0 ∧
    M 2 0 = w 1 0 * u 1 0 + w 1 1 * v 1 0 * u 0 0 ∧
    M 2 1 = w 1 0 * u 1 1 + w 1 1 * v 1 0 * u 0 1 ∧
    M 2 2 = w 1 1 * v 1 1 ∧
    M.det = w.det * v.det * u.det := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [revProd, emb12, emb13, emb23]
  · simp [revProd, emb12, emb13, emb23]; ring
  · simp [revProd, emb12, emb13, emb23]; ring
  · simp [revProd, emb12, emb13, emb23]; ring
  · simp [revProd, emb12, emb13, emb23]
  · simp only [revProd, Matrix.det_mul]
    have h1 : (emb12 u).det = u.det := by simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]
    have h2 : (emb13 v).det = v.det := by simp [emb13, Matrix.det_fin_three, Matrix.det_fin_two]
    have h3 : (emb23 w).det = w.det := by simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]
    rw [h1, h2, h3]

/-- Core step result bundled so `full`, `noX1n`, and `noX3n` share 100% of the work. -/
private theorem b1_step_jp_core {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc K)} {ju jv jw : BlkJet K}
    (hu : BlkHasJP u ju) (hv : BlkHasJP v jv) (hw : BlkHasJP w jw)
    (m : ℕ) (md : B1StepJPModes) (D : B1StepJPData K)
    (hB : B1StepJPBaseCond m md v₁ v₂ v₃ c₁ c₂ ju jv jw D) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := revProd (u, v, w)
    let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
    let ru := crossRatio u₀; let rv := crossRatio v₀; let rw_ := crossRatio w₀
    let a11 := evalB1 ι F₀ u₀ * u₀ 1 1; let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    let a21 := evalB1 ι F₃ v₀; let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
    let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    let a32 := evalB1 ι F₃ w₀ * w₀ 1 1; let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
    let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    let t23 := b2 * a33 - a23 * b3
    let det := -(a11 * a23 * a32 + a12 * a21 * a33)
    let x2n := a11 * t23 - b1 * a21 * a33
    let out := localMapB1 ι F₀ F₁ F₂ F₃ (u, v, w)
    (M 0 0 ≠ 0 ∧ M 2 2 ≠ 0 ∧ baseE M ≠ 0 ∧ baseK M ≠ 0 ∧ M.det ≠ 0 ∧ baseΔ M ≠ 0 ∧
      F₀.denom.eval₂ ι ru ≠ 0 ∧ F₁.denom.eval₂ ι ru ≠ 0 ∧ F₂.denom.eval₂ ι ru ≠ 0 ∧ F₃.denom.eval₂ ι ru ≠ 0 ∧
      F₀.denom.eval₂ ι rv ≠ 0 ∧ F₁.denom.eval₂ ι rv ≠ 0 ∧ F₂.denom.eval₂ ι rv ≠ 0 ∧ F₃.denom.eval₂ ι rv ≠ 0 ∧
      F₀.denom.eval₂ ι rw_ ≠ 0 ∧ F₁.denom.eval₂ ι rw_ ≠ 0 ∧ F₂.denom.eval₂ ι rw_ ≠ 0 ∧ F₃.denom.eval₂ ι rw_ ≠ 0 ∧
      det ≠ 0 ∧ x2n ≠ 0 ∧ ru ≠ 0 ∧ rv ≠ 0 ∧ rw_ ≠ 0) ∧
    (HasJP (u₀ 0 0) (jpMul jv.a ju.a) ∧
     HasJP (u₀ 0 1) D.j_u0b ∧
     HasJP (u₀ 1 0) (jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)) ∧
     HasJP (u₀ 1 1) D.j_u0d ∧
     HasJP (v₀ 0 1) D.j_v0b ∧
     HasJP (v₀ 1 0) (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)) ∧
     HasJP (w₀ 0 1) D.j_w0b ∧
     HasJP (w₀ 1 0) (jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)) ∧
     HasJP (w₀ 1 1) (jpMul jw.d jv.d) ∧
     HasJP (evalB1 ι F₂ u₀) D.j_f2u ∧ HasJP (evalB1 ι F₀ v₀) D.j_f0v ∧
     HasJP (evalB1 ι F₂ v₀) D.j_f2v ∧ HasJP (evalB1 ι F₀ w₀) D.j_f0w ∧
     HasJP a11 (jpMul D.j_f0u D.j_u0d) ∧
     HasJP a12 (jpMul D.j_f1u (jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a))) ∧
     HasJP b1 (jpMul (jpNeg (jpAdd md.b1 (jpMul D.j_f2u (jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a))) (jpMul D.j_f3u (jpMul jv.a ju.a)))) D.j_u0d) ∧
     HasJP a21 D.j_f3v ∧
     HasJP a23 (jpMul D.j_f1v (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a))) ∧
     HasJP b2 (jpNeg (jpAdd md.b2 D.j_f0v (jpMul D.j_f2v (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a))))) ∧
     HasJP a32 (jpMul D.j_f3w (jpMul jw.d jv.d)) ∧
     HasJP a33 (jpMul (jpMul D.j_f2w (jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b))) (jpMul jw.d jv.d)) ∧
     HasJP b3 (jpNeg (jpAdd md.b3 (jpMul D.j_f0w (jpMul jw.d jv.d)) (jpMul D.j_f1w (jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b))))) ∧
     HasJP t23 (jpAdd md.t23 (jpMul (jpNeg (jpAdd md.b2 D.j_f0v (jpMul D.j_f2v (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a))))) (jpMul (jpMul D.j_f2w (jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b))) (jpMul jw.d jv.d))) (jpNeg (jpMul (jpMul D.j_f1v (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a))) (jpNeg (jpAdd md.b3 (jpMul D.j_f0w (jpMul jw.d jv.d)) (jpMul D.j_f1w (jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)))))))) ∧
     HasJP det D.j_det ∧ HasJP x2n D.j_x2n ∧
     HasJP (out.1 0 1) D.j_uOut.b ∧ HasJP (out.1 1 1) D.j_uOut.d ∧
     HasJP (out.2.1 1 0) D.j_vOut.c ∧
     HasJP (out.2.2 0 0) D.j_wOut.a ∧ HasJP (out.2.2 0 1) D.j_wOut.b) := by
  obtain ⟨hdu, hdv, hdw, hm10, hm20, hm21, hN, hT, hP, hE,
    hm00nz, hm22nz, hDnz, hu0b_ok, hu0d_ok, hv0b_ok, hw0b_ok,
    hru_ok, hrv_ok, hrw_ok,
    hf0u_ok, hf1u_ok, hf2u_ok, hf3u_ok,
    hf0v_ok, hf1v_ok, hf2v_ok, hf3v_ok,
    hf0w_ok, hf1w_ok, hf2w_ok, hf3w_ok,
    hb1_c, hb2_c, hb3_c, ht23_c, hdet_c, hx2n_c,
    hdet_cast, hx2n_cast, hx2_ok, he2_ok, huOb, huOd, hvOc, hwOa, hwOb⟩ := hB
  set ι := RatFunc.C.comp (RingHom.id K)
  set M := revProd (u, v, w)
  have hent := revProd_entries_k u v w
  obtain ⟨hdu_jp, hdu_nz⟩ := hasJP_sub_q (hasJP_mul hu.1 hu.2.2.2) (hasJP_mul hu.2.1 hu.2.2.1) hdu
  obtain ⟨hdv_jp, hdv_nz⟩ := hasJP_sub_q (hasJP_mul hv.1 hv.2.2.2) (hasJP_mul hv.2.1 hv.2.2.1) hdv
  obtain ⟨hdw_jp, hdw_nz⟩ := hasJP_sub_q (hasJP_mul hw.1 hw.2.2.2) (hasJP_mul hw.2.1 hw.2.2.1) hdw
  rw [← Matrix.det_fin_two] at hdu_jp hdu_nz hdv_jp hdv_nz hdw_jp hdw_nz
  have hm00_jp : HasJP (M 0 0) (jpMul jv.a ju.a) := by
    change HasJP (revProd (u, v, w) 0 0) _; rw [hent.1]; exact hasJP_mul hv.1 hu.1
  have hm00_nz : M 0 0 ≠ 0 := hasJP_ne_zero hm00_jp hm00nz.1 hm00nz.2
  obtain ⟨hm10_jp, _⟩ := hasJP_add_q (hasJP_mul hw.1 hu.2.2.1) (hasJP_mul (hasJP_mul hw.2.1 hv.2.2.1) hu.1) hm10
  rw [← hent.2.1] at hm10_jp
  obtain ⟨hm20_jp, _⟩ := hasJP_add_q (hasJP_mul hw.2.2.1 hu.2.2.1) (hasJP_mul (hasJP_mul hw.2.2.2 hv.2.2.1) hu.1) hm20
  rw [← hent.2.2.1] at hm20_jp
  obtain ⟨hm21_jp, _⟩ := hasJP_add_q (hasJP_mul hw.2.2.1 hu.2.2.2) (hasJP_mul (hasJP_mul hw.2.2.2 hv.2.2.1) hu.2.1) hm21
  rw [← hent.2.2.2.1] at hm21_jp
  have hm22_jp : HasJP (M 2 2) (jpMul jw.d jv.d) := by
    change HasJP (revProd (u, v, w) 2 2) _; rw [hent.2.2.2.2.1]; exact hasJP_mul hw.2.2.2 hv.2.2.2
  have hm22_nz : M 2 2 ≠ 0 := hasJP_ne_zero hm22_jp hm22nz.1 hm22nz.2
  have hMdet_nz : M.det ≠ 0 := by rw [hent.2.2.2.2.2]; exact mul_ne_zero (mul_ne_zero hdw_nz hdv_nz) hdu_nz
  have hK_jp : HasJP (baseK M) (jpMul (jpMul jv.a jw.a) _) := (baseK_revProd u v w).symm ▸ hasJP_mul (hasJP_mul hv.1 hw.1) hdu_jp
  have hD_jp : HasJP (baseΔ M) (jpMul (jpMul jv.d ju.d) _) := (baseΔ_revProd u v w).symm ▸ hasJP_mul (hasJP_mul hv.2.2.2 hu.2.2.2) hdw_jp
  have hD_nz : baseΔ M ≠ 0 := hasJP_ne_zero hD_jp hDnz.1 hDnz.2
  obtain ⟨hN_jp, _⟩ := hasJP_sub_q (hasJP_mul (hasJP_mul hu.2.1 hw.2.2.2) hdv_jp) (hasJP_mul (hasJP_mul hv.2.1 hw.2.2.1) hu.2.2.2) hN
  rw [← baseN_revProd u v w] at hN_jp
  obtain ⟨hT_jp, _⟩ := hasJP_sub_q (hasJP_mul (hasJP_mul hu.1 hw.2.1) hdv_jp) (hasJP_mul (hasJP_mul hv.2.1 hw.1) hu.2.2.1) hT
  rw [← baseT_revProd u v w] at hT_jp
  obtain ⟨hP_jp, _⟩ := hasJP_sub_q (hasJP_mul (hasJP_mul hu.2.1 hw.2.1) hdv_jp) (hasJP_mul (hasJP_mul hv.2.1 hw.1) hu.2.2.2) hP
  rw [← baseP_revProd u v w] at hP_jp
  obtain ⟨hE_jp, hE_nz⟩ := hasJP_sub_q (hasJP_mul (hasJP_mul hdu_jp hdv_jp) hdw_jp) (hasJP_mul hm20_jp hP_jp) hE
  rw [← baseE_revProd u v w] at hE_jp hE_nz
  obtain ⟨hu0b_jp, _⟩ := hasJP_div_ok (hasJP_mul hK_jp hN_jp) hE_jp hu0b_ok
  obtain ⟨hu0d_jp, _⟩ := hasJP_div_ok (hasJP_mul hK_jp hD_jp) hE_jp hu0d_ok
  obtain ⟨hv0b_jp, _⟩ := hasJP_div_ok (hasJP_neg hP_jp) hE_jp hv0b_ok
  obtain ⟨hw0b_jp, hK_nz⟩ := hasJP_div_ok hT_jp hK_jp hw0b_ok
  have hru_eq : crossRatio (baseU M) = (baseK M * baseN M / baseE M * M 1 0) / (M 0 0 * (baseK M * baseΔ M / baseE M)) := by
    simp [crossRatio, baseU]
  have hrv_eq : crossRatio (baseV M) = (-baseP M / baseE M) * M 2 0 := by
    simp [crossRatio, baseV]
  have hrw_eq : crossRatio (baseW M) = (baseT M / baseK M * M 2 1) / M 2 2 := by
    simp [crossRatio, baseW]
  obtain ⟨hru_jp, _⟩ := hasJP_div_ok (hasJP_mul hu0b_jp hm10_jp) (hasJP_mul hm00_jp hu0d_jp) hru_ok
  rw [← hru_eq] at hru_jp
  have hrv_jp : HasJP (crossRatio (baseV M)) D.j_rv := hrv_eq.symm ▸ hasJP_cast_q (hasJP_mul hv0b_jp hm20_jp) hrv_ok
  obtain ⟨hrw_jp, _⟩ := hasJP_div_ok (hasJP_mul hw0b_jp hm21_jp) hm22_jp hrw_ok
  rw [← hrw_eq] at hrw_jp
  have hru_nz : crossRatio (baseU M) ≠ 0 := by
    have ⟨hp0, _, _, ⟨rest, hcs⟩, _⟩ := hf0u_ok
    exact hasJP_ne_zero hru_jp hp0 (by simp [hcs, listCoeff])
  have hrv_nz : crossRatio (baseV M) ≠ 0 := by
    have ⟨hp0, _, _, ⟨rest, hcs⟩, _⟩ := hf0v_ok
    exact hasJP_ne_zero hrv_jp hp0 (by simp [hcs, listCoeff])
  have hrw_nz : crossRatio (baseW M) ≠ 0 := by
    have ⟨hp0, _, _, ⟨rest, hcs⟩, _⟩ := hf0w_ok
    exact hasJP_ne_zero hrw_jp hp0 (by simp [hcs, listCoeff])
  obtain ⟨hu0d_ev, hf0u⟩ := hasJP_eval_ratFunc_ok hF₀ hru_jp hf0u_ok
  obtain ⟨hu1d_ev, hf1u⟩ := hasJP_eval_ratFunc_ok hF₁ hru_jp hf1u_ok
  obtain ⟨hu2d_ev, hf2u⟩ := hasJP_eval_ratFunc_ok hF₂ hru_jp hf2u_ok
  obtain ⟨hu3d_ev, hf3u⟩ := hasJP_eval_ratFunc_ok hF₃ hru_jp hf3u_ok
  obtain ⟨hv0d_ev, hf0v⟩ := hasJP_eval_ratFunc_ok hF₀ hrv_jp hf0v_ok
  obtain ⟨hv1d_ev, hf1v⟩ := hasJP_eval_ratFunc_ok hF₁ hrv_jp hf1v_ok
  obtain ⟨hv2d_ev, hf2v⟩ := hasJP_eval_ratFunc_ok hF₂ hrv_jp hf2v_ok
  obtain ⟨hv3d_ev, hf3v⟩ := hasJP_eval_ratFunc_ok hF₃ hrv_jp hf3v_ok
  obtain ⟨hw0d_ev, hf0w⟩ := hasJP_eval_ratFunc_ok hF₀ hrw_jp hf0w_ok
  obtain ⟨hw1d_ev, hf1w⟩ := hasJP_eval_ratFunc_ok hF₁ hrw_jp hf1w_ok
  obtain ⟨hw2d_ev, hf2w⟩ := hasJP_eval_ratFunc_ok hF₂ hrw_jp hf2w_ok
  obtain ⟨hw3d_ev, hf3w⟩ := hasJP_eval_ratFunc_ok hF₃ hrw_jp hf3w_ok
  have hu0a_j : HasJP (baseU M 0 0) (jpMul jv.a ju.a) := by simpa [baseU] using hm00_jp
  have hu0b_j : HasJP (baseU M 0 1) D.j_u0b := by simpa [baseU] using hu0b_jp
  have hu0c_j : HasJP (baseU M 1 0) (jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)) := by
    simpa [baseU] using hm10_jp
  have hu0d_j : HasJP (baseU M 1 1) D.j_u0d := by simpa [baseU] using hu0d_jp
  have hv0b_j : HasJP (baseV M 0 1) D.j_v0b := by simpa [baseV] using hv0b_jp
  have hv0c_j : HasJP (baseV M 1 0) (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)) := by
    simpa [baseV] using hm20_jp
  have hw0b_j : HasJP (baseW M 0 1) D.j_w0b := by simpa [baseW] using hw0b_jp
  have hw0c_j : HasJP (baseW M 1 0) (jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)) := by
    simpa [baseW] using hm21_jp
  have hw0d_j : HasJP (baseW M 1 1) (jpMul jw.d jv.d) := by simpa [baseW] using hm22_jp
  change HasJP (evalB1 ι F₀ (baseU M)) D.j_f0u at hf0u
  change HasJP (evalB1 ι F₁ (baseU M)) D.j_f1u at hf1u
  change HasJP (evalB1 ι F₂ (baseU M)) D.j_f2u at hf2u
  change HasJP (evalB1 ι F₃ (baseU M)) D.j_f3u at hf3u
  change HasJP (evalB1 ι F₀ (baseV M)) D.j_f0v at hf0v
  change HasJP (evalB1 ι F₁ (baseV M)) D.j_f1v at hf1v
  change HasJP (evalB1 ι F₂ (baseV M)) D.j_f2v at hf2v
  change HasJP (evalB1 ι F₃ (baseV M)) D.j_f3v at hf3v
  change HasJP (evalB1 ι F₀ (baseW M)) D.j_f0w at hf0w
  change HasJP (evalB1 ι F₁ (baseW M)) D.j_f1w at hf1w
  change HasJP (evalB1 ι F₂ (baseW M)) D.j_f2w at hf2w
  change HasJP (evalB1 ι F₃ (baseW M)) D.j_f3w at hf3w
  have ha11_jp := hasJP_mul hf0u hu0d_j
  have ha12_jp := hasJP_mul hf1u hu0c_j
  have hb1_jp := hasJP_mul (hasJP_neg (hasJP_add_q (hasJP_mul hf2u hu0c_j) (hasJP_mul hf3u hu0a_j) hb1_c).1) hu0d_j
  have ha21_jp := hf3v
  have ha23_jp := hasJP_mul hf1v hv0c_j
  have hb2_jp := hasJP_neg (hasJP_add_q hf0v (hasJP_mul hf2v hv0c_j) hb2_c).1
  have ha32_jp := hasJP_mul hf3w hw0d_j
  have ha33_jp := hasJP_mul (hasJP_mul hf2w hw0c_j) hw0d_j
  have hb3_jp := hasJP_neg (hasJP_add_q (hasJP_mul hf0w hw0d_j) (hasJP_mul hf1w hw0c_j) hb3_c).1
  have ht23_jp := (hasJP_sub_q (hasJP_mul hb2_jp ha33_jp) (hasJP_mul ha23_jp hb3_jp) ht23_c).1
  obtain ⟨hdet_s, hdet_s_nz⟩ := hasJP_add_q (hasJP_mul (hasJP_mul ha11_jp ha23_jp) ha32_jp)
    (hasJP_mul (hasJP_mul ha12_jp ha21_jp) ha33_jp) hdet_c
  have hdet_nz : -((evalB1 ι F₀ (baseU M) * baseU M 1 1) * (evalB1 ι F₁ (baseV M) * baseV M 1 0) * (evalB1 ι F₃ (baseW M) * baseW M 1 1) +
      (evalB1 ι F₁ (baseU M) * baseU M 1 0) * evalB1 ι F₃ (baseV M) * (evalB1 ι F₂ (baseW M) * baseW M 1 0 * baseW M 1 1)) ≠ 0 :=
    neg_ne_zero.mpr hdet_s_nz
  have hdet_jp : HasJP _ D.j_det := hasJP_cast_q (hasJP_neg hdet_s) hdet_cast
  obtain ⟨hx2n_raw_jp, hx2n_nz⟩ := hasJP_sub_q (hasJP_mul ha11_jp ht23_jp)
    (hasJP_mul (hasJP_mul hb1_jp ha21_jp) ha33_jp) hx2n_c
  have hx2n_jp : HasJP _ D.j_x2n := hasJP_cast_q hx2n_raw_jp hx2n_cast
  obtain ⟨hx2_jp, _⟩ := hasJP_div_ok hx2n_jp hdet_jp hx2_ok
  obtain ⟨he2_jp, _⟩ := hasJP_div_ok (hasJP_one D.p0) hx2_jp he2_ok
  have huOb_jp := hasJP_cast_q (hasJP_mul hu0b_j he2_jp) huOb
  have huOd_jp := hasJP_cast_q (hasJP_mul hu0d_j he2_jp) huOd
  have hvOc_jp := hasJP_cast_q hv0c_j hvOc
  have hwOa_jp := hasJP_cast_q hx2_jp hwOa
  have hwOb_jp := hasJP_cast_q (hasJP_mul hx2_jp hw0b_j) hwOb
  refine ⟨⟨hm00_nz, hm22_nz, hE_nz, hK_nz, hMdet_nz, hD_nz,
      hu0d_ev, hu1d_ev, hu2d_ev, hu3d_ev, hv0d_ev, hv1d_ev, hv2d_ev, hv3d_ev,
      hw0d_ev, hw1d_ev, hw2d_ev, hw3d_ev, hdet_nz, hx2n_nz, hru_nz, hrv_nz, hrw_nz⟩,
      hu0a_j, hu0b_j, hu0c_j, hu0d_j, hv0b_j, hv0c_j, hw0b_j, hw0c_j, hw0d_j,
      hf2u, hf0v, hf2v, hf0w, ha11_jp, ha12_jp, hb1_jp, ha21_jp, ha23_jp, hb2_jp,
      ha32_jp, ha33_jp, hb3_jp, ht23_jp, hdet_jp, hx2n_jp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [localMapB1, solveB1, scaleTriple, dg, one_div, Matrix.mul_apply, Fin.sum_univ_two, M] using huOb_jp
  · simpa [localMapB1, solveB1, scaleTriple, dg, one_div, Matrix.mul_apply, Fin.sum_univ_two, M] using huOd_jp
  · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, M] using hvOc_jp
  · simpa [localMapB1, solveB1, scaleTriple, dg, baseW, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, M] using hwOa_jp
  · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, M] using hwOb_jp

/-- Full 1-variable `HasJP` step: certifies `B1DomainNZ` and all 3 output blocks. -/
theorem b1_step_jp_full {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc K)} {ju jv jw : BlkJet K}
    (hu : BlkHasJP u ju) (hv : BlkHasJP v jv) (hw : BlkHasJP w jw)
    (m : ℕ) (md : B1StepJPModes) (D : B1StepJPData K)
    (hB : B1StepJPBaseCond m md v₁ v₂ v₃ c₁ c₂ ju jv jw D)
    (h1 : B1StepJPX1Cond md ju jv jw D)
    (h3 : B1StepJPX3Cond md ju jv jw D)
    (hvOb : JPEq (jpMul (jpMul D.j_x1 D.j_v0b) D.j_f) D.j_vOut.b) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let out := localMapB1 ι F₀ F₁ F₂ F₃ (u, v, w)
    B1DomainNZ F₀ F₁ F₂ F₃ (u, v, w) ∧
    BlkHasJP out.1 D.j_uOut ∧ BlkHasJP out.2.1 D.j_vOut ∧ BlkHasJP out.2.2 D.j_wOut := by
  have hc := b1_step_jp_core hF₀ hF₁ hF₂ hF₃ hu hv hw m md D hB
  obtain ⟨⟨hm00, hm22, hE, hK, hMdet, hD, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
    hw0, hw1, hw2, hw3, hdet_nz, hx2n_nz, hru, hrv, hrw⟩,
    hu0a, _, hu0c, _, hv0b, _, _, hw0c, hw0d,
    _, _, _, _, ha11, ha12, hb1, ha21, ha23, hb2, ha32, _, hb3, ht23,
    hdet, _, huOb, huOd, hvOc, hwOa, hwOb⟩ := hc
  obtain ⟨hx1n_c, hx1n_cast, hx1_ok, he1_ok, huOa, huOc, hvOa⟩ := h1
  obtain ⟨hx3a_c, hx3b_c, hx3n_cast, hx3_ok, hf_ok, hvOd, hwOc, hwOd⟩ := h3
  obtain ⟨hx1n_raw, hx1n_nz⟩ := hasJP_sub_q (hasJP_mul (hasJP_mul (hasJP_neg hb1) ha23) ha32)
    (hasJP_mul ha12 ht23) hx1n_c
  have hx1n_jp := hasJP_cast_q hx1n_raw hx1n_cast
  obtain ⟨hx1_jp, _⟩ := hasJP_div_ok hx1n_jp hdet hx1_ok
  obtain ⟨he1_jp, _⟩ := hasJP_div_ok (hasJP_one D.p0) hx1_jp he1_ok
  obtain ⟨hx3a_jp, _⟩ := hasJP_add_q (hasJP_mul (hasJP_mul (hasJP_neg ha11) hb2) ha32)
    (hasJP_neg (hasJP_mul (hasJP_mul ha12 ha21) hb3)) hx3a_c
  obtain ⟨hx3n_raw, hx3n_nz⟩ := hasJP_add_q hx3a_jp (hasJP_mul (hasJP_mul hb1 ha21) ha32) hx3b_c
  have hx3n_eq : -((evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 1)) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseV (revProd (u, v, w))) + evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseV (revProd (u, v, w))) * baseV (revProd (u, v, w)) 1 0)) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) +
      -((evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0) *
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 0))) +
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 0 0) *
      baseU (revProd (u, v, w)) 1 1) * evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) =
      -((evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 1)) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseV (revProd (u, v, w))) + evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseV (revProd (u, v, w))) * baseV (revProd (u, v, w)) 1 0)) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) -
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0) *
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 0)) +
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 0 0) *
      baseU (revProd (u, v, w)) 1 1) * evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) := by ring
  rw [hx3n_eq] at hx3n_raw hx3n_nz
  have hx3n_jp := hasJP_cast_q hx3n_raw hx3n_cast
  obtain ⟨hx3_jp, _⟩ := hasJP_div_ok hx3n_jp hdet hx3_ok
  obtain ⟨hf_jp, _⟩ := hasJP_div_ok (hasJP_one D.p0) hx3_jp hf_ok
  refine ⟨⟨⟨hm00, hm22, hE, hK, hMdet, hD, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
      hw0, hw1, hw2, hw3, hdet_nz, hx1n_nz, hx2n_nz, hx3n_nz⟩, hru, hrv, hrw⟩,
      ⟨?_, huOb, ?_, huOd⟩, ⟨?_, ?_, hvOc, ?_⟩, ⟨hwOa, hwOb, ?_, ?_⟩⟩
  · simpa [localMapB1, solveB1, scaleTriple, dg, one_div, Matrix.mul_apply, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hu0a he1_jp) huOa
  · simpa [localMapB1, solveB1, scaleTriple, dg, one_div, Matrix.mul_apply, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hu0c he1_jp) huOc
  · simpa [localMapB1, solveB1, scaleTriple, dg, baseV, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      hasJP_cast_q hx1_jp hvOa
  · simpa [localMapB1, solveB1, scaleTriple, dg, one_div, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_assoc] using
      hasJP_cast_q (hasJP_mul (hasJP_mul hx1_jp hv0b) hf_jp) hvOb
  · simpa [localMapB1, solveB1, scaleTriple, dg, baseV, one_div, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      hasJP_cast_q hf_jp hvOd
  · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hx3_jp hw0c) hwOc
  · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hx3_jp hw0d) hwOd

/-- No-`x1n` step (for `L2` on Line 1+): certifies `B1DomainNZ` given `hx1n : x1n ≠ 0`,
plus `BlkHasJP` for `out.2.2` (slot 5, independent of `x1n`!) and all jets needed for `T1, T2, E`. -/
theorem b1_step_jp_noX1n {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc K)} {ju jv jw : BlkJet K}
    (hu : BlkHasJP u ju) (hv : BlkHasJP v jv) (hw : BlkHasJP w jw)
    (m : ℕ) (md : B1StepJPModes) (D : B1StepJPData K)
    (hB : B1StepJPBaseCond m md v₁ v₂ v₃ c₁ c₂ ju jv jw D)
    (h3 : B1StepJPX3Cond md ju jv jw D) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := revProd (u, v, w)
    let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
    let a11 := evalB1 ι F₀ u₀ * u₀ 1 1; let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    let a21 := evalB1 ι F₃ v₀; let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
    let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    let a32 := evalB1 ι F₃ w₀ * w₀ 1 1; let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
    let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    let t23 := b2 * a33 - a23 * b3
    let det := -(a11 * a23 * a32 + a12 * a21 * a33)
    let x1n := -b1 * a23 * a32 - a12 * t23
    let x2n := a11 * t23 - b1 * a21 * a33
    let out := localMapB1 ι F₀ F₁ F₂ F₃ (u, v, w)
    (x1n ≠ 0 → B1DomainNZ F₀ F₁ F₂ F₃ (u, v, w)) ∧
    BlkHasJP out.2.2 D.j_wOut ∧
    (M 0 0 ≠ 0 ∧ M 2 2 ≠ 0 ∧ baseE M ≠ 0 ∧ baseK M ≠ 0 ∧ baseΔ M ≠ 0 ∧
      det ≠ 0 ∧ x2n ≠ 0 ∧ u₀ 0 1 ≠ 0 ∧ u₀ 0 0 ≠ 0) ∧
    (HasJP (u₀ 0 0) (jpMul jv.a ju.a) ∧ HasJP (u₀ 0 1) D.j_u0b ∧
     HasJP (u₀ 1 0) (jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)) ∧
     HasJP (u₀ 1 1) D.j_u0d ∧
     HasJP (v₀ 1 0) (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)) ∧
     HasJP (evalB1 ι F₂ u₀) D.j_f2u ∧ HasJP (evalB1 ι F₂ v₀) D.j_f2v ∧
     HasJP a12 (jpMul D.j_f1u (jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a))) ∧
     HasJP a23 (jpMul D.j_f1v (jpAdd md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a))) ∧
     HasJP a32 (jpMul D.j_f3w (jpMul jw.d jv.d)) ∧
     HasJP a33 (jpMul (jpMul D.j_f2w (jpAdd md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b))) (jpMul jw.d jv.d)) ∧
     HasJP x2n D.j_x2n) := by
  have hc := b1_step_jp_core hF₀ hF₁ hF₂ hF₃ hu hv hw m md D hB
  obtain ⟨⟨hm00, hm22, hE, hK, hMdet, hD, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
    hw0, hw1, hw2, hw3, hdet_nz, hx2n_nz, hru, hrv, hrw⟩,
    hu0a, hu0b, hu0c, hu0d, _, hv0c, _, hw0c, hw0d,
    hf2u, _, hf2v, _, ha11, ha12, hb1, ha21, ha23, hb2, ha32, ha33, hb3, _,
    hdet, hx2n, _, _, _, hwOa, hwOb⟩ := hc
  obtain ⟨hx3a_c, hx3b_c, hx3n_cast, hx3_ok, _, _, hwOc, hwOd⟩ := h3
  obtain ⟨hx3a_jp, _⟩ := hasJP_add_q (hasJP_mul (hasJP_mul (hasJP_neg ha11) hb2) ha32)
    (hasJP_neg (hasJP_mul (hasJP_mul ha12 ha21) hb3)) hx3a_c
  obtain ⟨hx3n_raw, hx3n_nz⟩ := hasJP_add_q hx3a_jp (hasJP_mul (hasJP_mul hb1 ha21) ha32) hx3b_c
  have hx3n_eq : -((evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 1)) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseV (revProd (u, v, w))) + evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseV (revProd (u, v, w))) * baseV (revProd (u, v, w)) 1 0)) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) +
      -((evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0) *
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 0))) +
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 0 0) *
      baseU (revProd (u, v, w)) 1 1) * evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) =
      -((evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 1)) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseV (revProd (u, v, w))) + evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseV (revProd (u, v, w))) * baseV (revProd (u, v, w)) 1 0)) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) -
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0) *
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₀ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₁ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 0)) +
      (-(evalB1 (RatFunc.C.comp (RingHom.id K)) F₂ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 1 0 +
      evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseU (revProd (u, v, w))) * baseU (revProd (u, v, w)) 0 0) *
      baseU (revProd (u, v, w)) 1 1) * evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseV (revProd (u, v, w))) *
      (evalB1 (RatFunc.C.comp (RingHom.id K)) F₃ (baseW (revProd (u, v, w))) * baseW (revProd (u, v, w)) 1 1) := by ring
  rw [hx3n_eq] at hx3n_raw hx3n_nz
  have hx3n_jp := hasJP_cast_q hx3n_raw hx3n_cast
  obtain ⟨hx3_jp, _⟩ := hasJP_div_ok hx3n_jp hdet hx3_ok
  have hu0b_nz : baseU (revProd (u, v, w)) 0 1 ≠ 0 := by
    intro h0; apply hru; simp [crossRatio, h0]
  have hu0a_nz : baseU (revProd (u, v, w)) 0 0 ≠ 0 := by simpa [baseU] using hm00
  refine ⟨fun hx1n ↦ ⟨⟨hm00, hm22, hE, hK, hMdet, hD, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
      hw0, hw1, hw2, hw3, hdet_nz, hx1n, hx2n_nz, hx3n_nz⟩, hru, hrv, hrw⟩,
      ⟨hwOa, hwOb, ?_, ?_⟩, ⟨hm00, hm22, hE, hK, hD, hdet_nz, hx2n_nz, hu0b_nz, hu0a_nz⟩,
      hu0a, hu0b, hu0c, hu0d, hv0c, hf2u, hf2v, ha12, ha23, ha32, ha33, hx2n⟩
  · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hx3_jp hw0c) hwOc
  · simpa [localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hx3_jp hw0d) hwOd

/-- No-`x3n` step (for `R2` on Line 1-): certifies `B1DomainNZ` given `hx3n : x3n ≠ 0`,
plus `BlkHasJP` for `out.1` (slot 0, independent of `x3n`!) and all jets needed for `S1, S2, E`. -/
theorem b1_step_jp_noX3n {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc K)} {ju jv jw : BlkJet K}
    (hu : BlkHasJP u ju) (hv : BlkHasJP v jv) (hw : BlkHasJP w jw)
    (m : ℕ) (md : B1StepJPModes) (D : B1StepJPData K)
    (hB : B1StepJPBaseCond m md v₁ v₂ v₃ c₁ c₂ ju jv jw D)
    (h1 : B1StepJPX1Cond md ju jv jw D) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := revProd (u, v, w)
    let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
    let a11 := evalB1 ι F₀ u₀ * u₀ 1 1; let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    let a21 := evalB1 ι F₃ v₀; let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
    let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    let a32 := evalB1 ι F₃ w₀ * w₀ 1 1; let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
    let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    let det := -(a11 * a23 * a32 + a12 * a21 * a33)
    let x1n := -b1 * a23 * a32 - a12 * (b2 * a33 - a23 * b3)
    let x3n := -a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32
    let out := localMapB1 ι F₀ F₁ F₂ F₃ (u, v, w)
    (x3n ≠ 0 → B1DomainNZ F₀ F₁ F₂ F₃ (u, v, w)) ∧
    BlkHasJP out.1 D.j_uOut ∧
    (M 0 0 ≠ 0 ∧ M 2 2 ≠ 0 ∧ baseE M ≠ 0 ∧ baseK M ≠ 0 ∧ baseΔ M ≠ 0 ∧
      det ≠ 0 ∧ x1n ≠ 0 ∧ v₀ 0 1 ≠ 0) ∧
    (HasJP (v₀ 0 1) D.j_v0b ∧ HasJP (w₀ 1 1) (jpMul jw.d jv.d) ∧
     HasJP (evalB1 ι F₀ v₀) D.j_f0v ∧ HasJP (evalB1 ι F₀ w₀) D.j_f0w ∧
     HasJP a11 (jpMul D.j_f0u D.j_u0d) ∧
     HasJP a12 (jpMul D.j_f1u (jpAdd md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a))) ∧
     HasJP a21 D.j_f3v ∧ HasJP a32 (jpMul D.j_f3w (jpMul jw.d jv.d)) ∧
     HasJP det D.j_det) := by
  have hc := b1_step_jp_core hF₀ hF₁ hF₂ hF₃ hu hv hw m md D hB
  obtain ⟨⟨hm00, hm22, hE, hK, hMdet, hD, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
    hw0, hw1, hw2, hw3, hdet_nz, hx2n_nz, hru, hrv, hrw⟩,
    hu0a, _, hu0c, _, hv0b, _, _, _, hw0d,
    _, hf0v, _, hf0w, ha11, ha12, hb1, ha21, ha23, _, ha32, _, _, ht23,
    hdet, _, huOb, huOd, _, _, _⟩ := hc
  obtain ⟨hx1n_c, hx1n_cast, hx1_ok, he1_ok, huOa, huOc, _⟩ := h1
  obtain ⟨hx1n_raw, hx1n_nz⟩ := hasJP_sub_q (hasJP_mul (hasJP_mul (hasJP_neg hb1) ha23) ha32)
    (hasJP_mul ha12 ht23) hx1n_c
  have hx1n_jp := hasJP_cast_q hx1n_raw hx1n_cast
  obtain ⟨hx1_jp, _⟩ := hasJP_div_ok hx1n_jp hdet hx1_ok
  obtain ⟨he1_jp, _⟩ := hasJP_div_ok (hasJP_one D.p0) hx1_jp he1_ok
  have hv0b_nz : baseV (revProd (u, v, w)) 0 1 ≠ 0 := by
    intro h0; apply hrv; simp [crossRatio, h0]
  refine ⟨fun hx3n ↦ ⟨⟨hm00, hm22, hE, hK, hMdet, hD, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
      hw0, hw1, hw2, hw3, hdet_nz, hx1n_nz, hx2n_nz, hx3n⟩, hru, hrv, hrw⟩,
      ⟨?_, huOb, ?_, huOd⟩, ⟨hm00, hm22, hE, hK, hD, hdet_nz, hx1n_nz, hv0b_nz⟩,
      hv0b, hw0d, hf0v, hf0w, ha11, ha12, ha21, ha32, hdet⟩
  · simpa [localMapB1, solveB1, scaleTriple, dg, one_div, Matrix.mul_apply, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hu0a he1_jp) huOa
  · simpa [localMapB1, solveB1, scaleTriple, dg, one_div, Matrix.mul_apply, Fin.sum_univ_two] using
      hasJP_cast_q (hasJP_mul hu0c he1_jp) huOc

end StepJP

/-! ## Section 3: Exact Row/Column Diagonal Scaling Identities & 3-Way `by_cases` Finishers -/

section ScalingIdentities

variable {K : Type u} [Field K]

/-- **Exact Left-Diagonal Scaling Identity (`w' = diag(μ, 2) * w`) for `L2.x1n` on Line 1+.** -/
theorem l2_x1n_scale_id [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K}
    {u v w w' : Matrix (Fin 2) (Fin 2) (RatFunc K)} {μ : RatFunc K}
    (hμ : μ ≠ 0) (hE : baseE (revProd (u, v, w)) ≠ 0) (hK : baseK (revProd (u, v, w)) ≠ 0)
    (hm00 : revProd (u, v, w) 0 0 ≠ 0) (hm22 : revProd (u, v, w) 2 2 ≠ 0)
    (hD : baseΔ (revProd (u, v, w)) ≠ 0)
    (hw00 : w' 0 0 = μ * w 0 0) (hw01 : w' 0 1 = μ * w 0 1)
    (hw10 : w' 1 0 = 2 * w 1 0) (hw11 : w' 1 1 = 2 * w 1 1) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := revProd (u, v, w); let M' := revProd (u, v, w')
    let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
    let u₀' := baseU M'; let v₀' := baseV M'; let w₀' := baseW M'
    let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
    let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    let a32 := evalB1 ι F₃ w₀ * w₀ 1 1; let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
    let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    let x1n := -b1 * a23 * a32 - a12 * (b2 * a33 - a23 * b3)
    let a12' := evalB1 ι F₁ u₀' * u₀' 1 0
    let b1'  := -(evalB1 ι F₂ u₀' * u₀' 1 0 + evalB1 ι F₃ u₀' * u₀' 0 0) * u₀' 1 1
    let a23' := evalB1 ι F₁ v₀' * v₀' 1 0
    let b2'  := -(evalB1 ι F₀ v₀' + evalB1 ι F₂ v₀' * v₀' 1 0)
    let a32' := evalB1 ι F₃ w₀' * w₀' 1 1; let a33' := evalB1 ι F₂ w₀' * w₀' 1 0 * w₀' 1 1
    let b3'  := -(evalB1 ι F₀ w₀' * w₀' 1 1 + evalB1 ι F₁ w₀' * w₀' 1 0)
    let x1n' := -b1' * a23' * a32' - a12' * (b2' * a33' - a23' * b3')
    x1n' - 4 * μ * x1n = 4 * μ * ((μ - 1) * evalB1 ι F₂ u₀ * u₀ 1 0 * u₀ 1 1 * a23 * a32 +
      a12 * evalB1 ι F₂ v₀ * v₀ 1 0 * a33) := by
  set M := revProd (u, v, w)
  set M' := revProd (u, v, w')
  have h2 : (2 : RatFunc K) ≠ 0 := by norm_num
  have hrow0 : ∀ j, M' 0 j = M 0 j := fun j ↦ by
    fin_cases j <;> simp [M, M', revProd, emb12, emb13, emb23]
  have hrow1 : ∀ j, M' 1 j = μ * M 1 j := fun j ↦ by
    fin_cases j <;> (simp [M, M', revProd, emb12, emb13, emb23, hw00, hw01]; ring)
  have hrow2 : ∀ j, M' 2 j = 2 * M 2 j := fun j ↦ by
    fin_cases j <;> (simp [M, M', revProd, emb12, emb13, emb23, hw10, hw11]; ring)
  have hK' : baseK M' = μ * baseK M := by simp only [baseK, hrow0, hrow1]; ring
  have hT' : baseT M' = μ * baseT M := by simp only [baseT, hrow0, hrow1]; ring
  have hP' : baseP M' = μ * baseP M := by simp only [baseP, hrow0, hrow1]; ring
  have hN' : baseN M' = 2 * baseN M := by simp only [baseN, hrow0, hrow2]; ring
  have hD' : baseΔ M' = 2 * μ * baseΔ M := by simp only [baseΔ, hrow1, hrow2]; ring
  have hE' : baseE M' = 2 * μ * baseE M := by simp only [baseE, hrow0, hrow1, hD', hN']; ring
  have hu00 : baseU M' 0 0 = baseU M 0 0 := by simp [baseU, hrow0]
  have hu01 : baseU M' 0 1 = baseU M 0 1 := by simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hK', hN', hE']; field_simp [hμ, h2, hE]
  have hu10 : baseU M' 1 0 = μ * baseU M 1 0 := by simp [baseU, hrow1]
  have hu11 : baseU M' 1 1 = μ * baseU M 1 1 := by simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hK', hD', hE']; field_simp [hμ, h2, hE]
  have hv01 : baseV M' 0 1 = baseV M 0 1 / 2 := by simp only [baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hP', hE']; field_simp [hμ, h2, hE]
  have hv10 : baseV M' 1 0 = 2 * baseV M 1 0 := by simp [baseV, hrow2]
  have hw01_ : baseW M' 0 1 = baseW M 0 1 := by simp only [baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hT', hK']; field_simp [hμ, hK]
  have hw10_ : baseW M' 1 0 = 2 * baseW M 1 0 := by simp [baseW, hrow2]
  have hw11_ : baseW M' 1 1 = 2 * baseW M 1 1 := by simp [baseW, hrow2]
  have hru : crossRatio (baseU M') = crossRatio (baseU M) := by
    simp only [crossRatio, hu00, hu01, hu10, hu11]
    have hu11_nz : baseU M 1 1 ≠ 0 := by simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; exact div_ne_zero (mul_ne_zero hK hD) hE
    have hu00_nz : baseU M 0 0 ≠ 0 := by simpa [baseU] using hm00
    field_simp [hμ, hu00_nz, hu11_nz]
  have hrv : crossRatio (baseV M') = crossRatio (baseV M) := by
    simp only [crossRatio, baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hv01 hv10 ⊢
    rw [hv01, hv10]; field_simp [h2]
  have hrw : crossRatio (baseW M') = crossRatio (baseW M) := by
    simp only [crossRatio, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hw01_ hw10_ hw11_ ⊢
    rw [hw01_, hw10_, hw11_]; field_simp [h2, hm22]
  dsimp only
  simp only [evalB1, hru, hrv, hrw, hu00, hu10, hu11, hv10, hw10_, hw11_]
  ring

/-- **Exact Right-Diagonal Scaling Identity (`u' = u * diag(2, ν)`) for `R2.x3n` on Line 1-.** -/
theorem r2_x3n_scale_id [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K}
    {u u' v w : Matrix (Fin 2) (Fin 2) (RatFunc K)} {ν : RatFunc K}
    (hν : ν ≠ 0) (hE : baseE (revProd (u, v, w)) ≠ 0) (hK : baseK (revProd (u, v, w)) ≠ 0)
    (hm00 : revProd (u, v, w) 0 0 ≠ 0) (hm22 : revProd (u, v, w) 2 2 ≠ 0)
    (hD : baseΔ (revProd (u, v, w)) ≠ 0)
    (hu00 : u' 0 0 = 2 * u 0 0) (hu01 : u' 0 1 = ν * u 0 1)
    (hu10 : u' 1 0 = 2 * u 1 0) (hu11 : u' 1 1 = ν * u 1 1) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := revProd (u, v, w); let M' := revProd (u', v, w)
    let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
    let u₀' := baseU M'; let v₀' := baseV M'; let w₀' := baseW M'
    let a11 := evalB1 ι F₀ u₀ * u₀ 1 1; let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    let a21 := evalB1 ι F₃ v₀
    let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    let a32 := evalB1 ι F₃ w₀ * w₀ 1 1
    let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    let x3n := -a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32
    let a11' := evalB1 ι F₀ u₀' * u₀' 1 1; let a12' := evalB1 ι F₁ u₀' * u₀' 1 0
    let b1'  := -(evalB1 ι F₂ u₀' * u₀' 1 0 + evalB1 ι F₃ u₀' * u₀' 0 0) * u₀' 1 1
    let a21' := evalB1 ι F₃ v₀'
    let b2'  := -(evalB1 ι F₀ v₀' + evalB1 ι F₂ v₀' * v₀' 1 0)
    let a32' := evalB1 ι F₃ w₀' * w₀' 1 1
    let b3'  := -(evalB1 ι F₀ w₀' * w₀' 1 1 + evalB1 ι F₁ w₀' * w₀' 1 0)
    let x3n' := -a11' * b2' * a32' - a12' * a21' * b3' + b1' * a21' * a32'
    x3n' - 2 * ν * x3n = -ν * a11 * evalB1 ι F₀ v₀ * a32 +
      2 * (1 - ν) * a12 * a21 * evalB1 ι F₀ w₀ * w₀ 1 1 := by
  set M := revProd (u, v, w)
  set M' := revProd (u', v, w)
  have h2 : (2 : RatFunc K) ≠ 0 := by norm_num
  have hcol0 : ∀ i, M' i 0 = 2 * M i 0 := fun i ↦ by
    fin_cases i <;> (simp [M, M', revProd, emb12, emb13, emb23, hu00, hu10]; ring)
  have hcol1 : ∀ i, M' i 1 = ν * M i 1 := fun i ↦ by
    fin_cases i <;> (simp [M, M', revProd, emb12, emb13, emb23, hu01, hu11]; ring)
  have hcol2 : ∀ i, M' i 2 = M i 2 := fun i ↦ by
    fin_cases i <;> simp [M, M', revProd, emb12, emb13, emb23]
  have hK' : baseK M' = 2 * ν * baseK M := by simp only [baseK, hcol0, hcol1]; ring
  have hT' : baseT M' = 2 * baseT M := by simp only [baseT, hcol0, hcol2]; ring
  have hP' : baseP M' = ν * baseP M := by simp only [baseP, hcol1, hcol2]; ring
  have hN' : baseN M' = ν * baseN M := by simp only [baseN, hcol1, hcol2]; ring
  have hD' : baseΔ M' = ν * baseΔ M := by simp only [baseΔ, hcol1, hcol2]; ring
  have hE' : baseE M' = 2 * ν * baseE M := by simp only [baseE, hcol0, hD', hN']; ring
  have hu00_ : baseU M' 0 0 = 2 * baseU M 0 0 := by simp [baseU, hcol0]
  have hu01_ : baseU M' 0 1 = ν * baseU M 0 1 := by simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hK', hN', hE']; field_simp [hν, h2, hE]
  have hu10_ : baseU M' 1 0 = 2 * baseU M 1 0 := by simp [baseU, hcol0]
  have hu11_ : baseU M' 1 1 = ν * baseU M 1 1 := by simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hK', hD', hE']; field_simp [hν, h2, hE]
  have hv01 : baseV M' 0 1 = baseV M 0 1 / 2 := by simp only [baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hP', hE']; field_simp [hν, h2, hE]
  have hv10 : baseV M' 1 0 = 2 * baseV M 1 0 := by simp [baseV, hcol0]
  have hw01 : baseW M' 0 1 = baseW M 0 1 / ν := by simp only [baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hT', hK']; field_simp [hν, h2, hK]
  have hw10 : baseW M' 1 0 = ν * baseW M 1 0 := by simp [baseW, hcol1]
  have hw11 : baseW M' 1 1 = baseW M 1 1 := by simp [baseW, hcol2]
  have hru : crossRatio (baseU M') = crossRatio (baseU M) := by
    simp only [crossRatio, hu00_, hu01_, hu10_, hu11_]
    have hu11_nz : baseU M 1 1 ≠ 0 := by simp only [baseU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; exact div_ne_zero (mul_ne_zero hK hD) hE
    have hu00_nz : baseU M 0 0 ≠ 0 := by simpa [baseU] using hm00
    field_simp [hν, h2, hu00_nz, hu11_nz]
  have hrv : crossRatio (baseV M') = crossRatio (baseV M) := by
    simp only [crossRatio, baseV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hv01 hv10 ⊢
    rw [hv01, hv10]; field_simp [h2]
  have hrw : crossRatio (baseW M') = crossRatio (baseW M) := by
    simp only [crossRatio, baseW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hw01 hw10 hw11 ⊢
    rw [hw01, hw10, hw11]; field_simp [hν, hm22]
  dsimp only
  simp only [evalB1, hru, hrv, hrw, hu00_, hu10_, hu11_, hv10, hw10, hw11]
  ring

/-- **3-way `by_cases` finisher for Line 1+ (`v ≥ 1`).** -/
theorem finish_line1p_of_scale [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K}
    (st1 st2 : State (Matrix (Fin 2) (Fin 2) (RatFunc K)))
    (hon1 : ∀ i, OnB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ (st1 i) ∧ crossRatio (st1 i) ≠ 0)
    (hon2 : ∀ i, OnB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ (st2 i) ∧ crossRatio (st2 i) ≠ 0)
    {x1n1 x1n2 μ rhs E1 E2 : RatFunc K}
    (hdom1 : x1n1 ≠ 0 → PathsDomain (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃)
      (B1DomainNZ F₀ F₁ F₂ F₃) st1)
    (hdom2 : x1n2 ≠ 0 → PathsDomain (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃)
      (B1DomainNZ F₀ F₁ F₂ F₃) st2)
    (hscale : x1n2 - 4 * μ * x1n1 = rhs)
    (hwin1 : x1n1 ≠ 0 → x1n1 ≠ E1 →
      let R := localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      rightPath R st1 1 0 1 * leftPath R st1 1 0 0 ≠ rightPath R st1 1 0 0 * leftPath R st1 1 0 1)
    (hwin2 : x1n2 ≠ 0 → x1n2 ≠ E2 →
      let R := localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      rightPath R st2 1 0 1 * leftPath R st2 1 0 0 ≠ rightPath R st2 1 0 0 * leftPath R st2 1 0 1)
    {kE kR kD : ℤ} {cμ cE1 cE2 cR cD : K}
    (hμ : HasOrdVal μ 0 cμ) (hE1 : HasOrdVal E1 kE cE1) (hE2 : HasOrdVal E2 kE cE2)
    (hrhs : HasOrdVal rhs kR cR) (hdiff : HasOrdVal (rhs - (E2 - 4 * μ * E1)) kD cD)
    (hlt : kE < kR) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases hx1 : x1n1 = 0
  · have hx2_eq : x1n2 = rhs := by linear_combination hscale + congrArg (4 * μ * ·) hx1
    have hx2_nz : x1n2 ≠ 0 := hx2_eq ▸ hasOrdVal_ne_zero hrhs
    have hx2_ne : x1n2 ≠ E2 := fun h ↦ by
      have hu := hasOrdVal_unique (hx2_eq ▸ hrhs) (h ▸ hE2); omega
    exact ⟨st2, hon2, hdom2 hx2_nz, 1, 0, 1, hwin2 hx2_nz hx2_ne⟩
  · by_cases hE1_eq : x1n1 = E1
    · have hx2_eq : x1n2 = 4 * μ * E1 + rhs := by linear_combination hscale + congrArg (4 * μ * ·) hE1_eq
      have h4μE1 : HasOrdVal (4 * μ * E1) kE (4 * cμ * cE1) := by
        have h4 : HasOrdVal (4 : RatFunc K) 0 (4 : K) := by
          simpa [map_ofNat] using hasOrdVal_C (by norm_num : (4 : K) ≠ 0)
        simpa [zero_add] using hasOrdVal_mul (hasOrdVal_mul h4 hμ) hE1
      have hx2_ord : HasOrdVal x1n2 kE (4 * cμ * cE1) :=
        hx2_eq ▸ hasOrdVal_add_lt h4μE1 hrhs hlt
      have hx2_nz : x1n2 ≠ 0 := hasOrdVal_ne_zero hx2_ord
      have hx2_ne : x1n2 ≠ E2 := fun h ↦ by
        have h0 : rhs - (E2 - 4 * μ * E1) = 0 := by linear_combination h - hx2_eq
        exact hasOrdVal_ne_zero hdiff h0
      exact ⟨st2, hon2, hdom2 hx2_nz, 1, 0, 1, hwin2 hx2_nz hx2_ne⟩
    · exact ⟨st1, hon1, hdom1 hx1, 1, 0, 1, hwin1 hx1 hE1_eq⟩

/-- **3-way `by_cases` finisher for Line 1- (`v ≤ -2`).** -/
theorem finish_line1m_of_scale [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K}
    (st1 st2 : State (Matrix (Fin 2) (Fin 2) (RatFunc K)))
    (hon1 : ∀ i, OnB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ (st1 i) ∧ crossRatio (st1 i) ≠ 0)
    (hon2 : ∀ i, OnB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ (st2 i) ∧ crossRatio (st2 i) ≠ 0)
    {x3n1 x3n2 ν rhs E1 E2 : RatFunc K}
    (hdom1 : x3n1 ≠ 0 → PathsDomain (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃)
      (B1DomainNZ F₀ F₁ F₂ F₃) st1)
    (hdom2 : x3n2 ≠ 0 → PathsDomain (localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃)
      (B1DomainNZ F₀ F₁ F₂ F₃) st2)
    (hscale : x3n2 - 2 * ν * x3n1 = rhs)
    (hwin1 : x3n1 ≠ 0 → x3n1 ≠ E1 →
      let R := localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      rightPath R st1 3 0 1 * leftPath R st1 3 0 0 ≠ rightPath R st1 3 0 0 * leftPath R st1 3 0 1)
    (hwin2 : x3n2 ≠ 0 → x3n2 ≠ E2 →
      let R := localMapB1 (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      rightPath R st2 3 0 1 * leftPath R st2 3 0 0 ≠ rightPath R st2 3 0 0 * leftPath R st2 3 0 1)
    {kE kR kD : ℤ} {cν cE1 cE2 cR cD : K}
    (hν : HasOrdVal ν 0 cν) (hE1 : HasOrdVal E1 kE cE1) (hE2 : HasOrdVal E2 kE cE2)
    (hrhs : HasOrdVal rhs kR cR) (hdiff : HasOrdVal (rhs - (E2 - 2 * ν * E1)) kD cD)
    (hlt : kE < kR) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases hx1 : x3n1 = 0
  · have hx2_eq : x3n2 = rhs := by linear_combination hscale + congrArg (2 * ν * ·) hx1
    have hx2_nz : x3n2 ≠ 0 := hx2_eq ▸ hasOrdVal_ne_zero hrhs
    have hx2_ne : x3n2 ≠ E2 := fun h ↦ by
      have hu := hasOrdVal_unique (hx2_eq ▸ hrhs) (h ▸ hE2); omega
    exact ⟨st2, hon2, hdom2 hx2_nz, 3, 0, 1, hwin2 hx2_nz hx2_ne⟩
  · by_cases hE1_eq : x3n1 = E1
    · have hx2_eq : x3n2 = 2 * ν * E1 + rhs := by linear_combination hscale + congrArg (2 * ν * ·) hE1_eq
      have h2νE1 : HasOrdVal (2 * ν * E1) kE (2 * cν * cE1) := by
        have h2 : HasOrdVal (2 : RatFunc K) 0 (2 : K) := by
          simpa [map_ofNat] using hasOrdVal_C (by norm_num : (2 : K) ≠ 0)
        simpa [zero_add] using hasOrdVal_mul (hasOrdVal_mul h2 hν) hE1
      have hx2_ord : HasOrdVal x3n2 kE (2 * cν * cE1) :=
        hx2_eq ▸ hasOrdVal_add_lt h2νE1 hrhs hlt
      have hx2_nz : x3n2 ≠ 0 := hasOrdVal_ne_zero hx2_ord
      have hx2_ne : x3n2 ≠ E2 := fun h ↦ by
        have h0 : rhs - (E2 - 2 * ν * E1) = 0 := by linear_combination h - hx2_eq
        exact hasOrdVal_ne_zero hdiff h0
      exact ⟨st2, hon2, hdom2 hx2_nz, 3, 0, 1, hwin2 hx2_nz hx2_ne⟩
    · exact ⟨st1, hon1, hdom1 hx1, 3, 0, 1, hwin1 hx1 hE1_eq⟩

/-- Exact row-scaling relation for `mkB1CurveBlockA` under `(C_c, D_c) ↦ (2*C_c, 2*D_c)`. -/
theorem mkB1CurveBlockA_scale2 [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K}
    (ga de m : ℤ) (C_c D_c : K)
    (ha : mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de m C_c D_c 0 0 ≠ 0)
    (hc : mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de m C_c D_c 1 0 ≠ 0)
    (hd : mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de m C_c D_c 1 1 ≠ 0)
    (hf3 : RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₃ ≠ 0) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de m C_c D_c
    let M' := mkB1CurveBlockA (RingHom.id K) F₀ F₁ F₂ F₃ ga de m (2 * C_c) (2 * D_c)
    let μ := M' 0 0 / M 0 0
    M' 0 0 = μ * M 0 0 ∧ M' 0 1 = μ * M 0 1 ∧
    M' 1 0 = 2 * M 1 0 ∧ M' 1 1 = 2 * M 1 1 ∧
    μ - 1 = -(RatFunc.eval ι (RatFunc.X ^ m) F₂ * M 1 0) /
      (RatFunc.eval ι (RatFunc.X ^ m) F₃ * M 0 0) := by
  have h2 : (2 : RatFunc K) ≠ 0 := by norm_num
  have hC2 : RatFunc.C (2 * C_c) = 2 * RatFunc.C C_c := by simp [map_mul, map_ofNat]
  have hD2 : RatFunc.C (2 * D_c) = 2 * RatFunc.C D_c := by simp [map_mul, map_ofNat]
  simp only [mkB1CurveBlockA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at ha hc hd ⊢
  set e0 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₀
  set e1 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₁
  set e2 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₂
  set e3 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₃
  set cv := RatFunc.C C_c * RatFunc.X ^ ga
  set dv := RatFunc.C D_c * RatFunc.X ^ de
  have hcv2 : RatFunc.C (2 * C_c) * RatFunc.X ^ ga = 2 * cv := by rw [hC2]; dsimp [cv]; ring
  have hdv2 : RatFunc.C (2 * D_c) * RatFunc.X ^ de = 2 * dv := by rw [hD2]; dsimp [dv]; ring
  rw [hcv2, hdv2]
  have hnum_nz : e0 * dv + e1 * cv + e2 * cv * dv ≠ 0 := by
    intro h0; apply ha; rw [h0, neg_zero, zero_div]
  have he3d : e3 * dv ≠ 0 := mul_ne_zero hf3 hd
  have he3d2 : e3 * (2 * dv) ≠ 0 := by
    have : e3 * (2 * dv) = 2 * (e3 * dv) := by ring
    rw [this]; exact mul_ne_zero h2 he3d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (div_mul_cancel₀ _ ha).symm
  · have h1 : RatFunc.X ^ m * (-(e0 * (2 * dv) + e1 * (2 * cv) + e2 * (2 * cv) * (2 * dv)) / (e3 * (2 * dv))) * (2 * dv) / (2 * cv) =
        (-(e0 * (2 * dv) + e1 * (2 * cv) + e2 * (2 * cv) * (2 * dv)) / (e3 * (2 * dv))) * (RatFunc.X ^ m * dv / cv) := by
      field_simp [hc, h2, he3d2]
    have h2' : (-(e0 * (2 * dv) + e1 * (2 * cv) + e2 * (2 * cv) * (2 * dv)) / (e3 * (2 * dv))) /
        (-(e0 * dv + e1 * cv + e2 * cv * dv) / (e3 * dv)) *
        (RatFunc.X ^ m * (-(e0 * dv + e1 * cv + e2 * cv * dv) / (e3 * dv)) * dv / cv) =
        (-(e0 * (2 * dv) + e1 * (2 * cv) + e2 * (2 * cv) * (2 * dv)) / (e3 * (2 * dv))) * (RatFunc.X ^ m * dv / cv) := by
      rw [div_eq_mul_inv, mul_assoc]
      set a1 := -(e0 * dv + e1 * cv + e2 * cv * dv) / (e3 * dv)
      have ha1 : a1 ≠ 0 := ha
      have hfac : RatFunc.X ^ m * a1 * dv / cv = a1 * (RatFunc.X ^ m * dv / cv) := by ring
      rw [hfac, inv_mul_cancel_left₀ ha1]
    rw [h1, h2']
  · ring
  · ring
  · rw [div_sub_one ha, div_eq_div_iff ha (mul_ne_zero hf3 ha)]
    have hdiff : -(e0 * (2 * dv) + e1 * (2 * cv) + e2 * (2 * cv) * (2 * dv)) / (e3 * (2 * dv)) -
        -(e0 * dv + e1 * cv + e2 * cv * dv) / (e3 * dv) = -(e2 * cv) / e3 := by
      rw [div_sub_div _ _ he3d2 he3d, div_eq_div_iff (mul_ne_zero he3d2 he3d) hf3]; ring
    rw [hdiff]; field_simp [hf3]

/-- Exact column-scaling relation for `mkB1CurveBlockD` under `(C_c, A_c) ↦ (2*C_c, 2*A_c)`. -/
theorem mkB1CurveBlockD_scale2 [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K}
    (ga al m : ℤ) (C_c A_c : K)
    (hc : mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m C_c A_c 1 0 ≠ 0)
    (hd : mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m C_c A_c 1 1 ≠ 0)
    (_hden1 : RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₀ +
        RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₂ *
          mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m C_c A_c 1 0 +
        RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₃ *
          mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m C_c A_c 0 0 ≠ 0)
    (hden2 : RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₀ +
        RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₂ *
          mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m (2 * C_c) (2 * A_c) 1 0 +
        RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₃ *
          mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m (2 * C_c) (2 * A_c) 0 0 ≠ 0) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m C_c A_c
    let M' := mkB1CurveBlockD (RingHom.id K) F₀ F₁ F₂ F₃ ga al m (2 * C_c) (2 * A_c)
    let ν := M' 1 1 / M 1 1
    M' 0 0 = 2 * M 0 0 ∧ M' 0 1 = ν * M 0 1 ∧
    M' 1 0 = 2 * M 1 0 ∧ M' 1 1 = ν * M 1 1 ∧
    1 - ν = -RatFunc.eval ι (RatFunc.X ^ m) F₀ /
      (RatFunc.eval ι (RatFunc.X ^ m) F₀ + RatFunc.eval ι (RatFunc.X ^ m) F₂ * M' 1 0 +
        RatFunc.eval ι (RatFunc.X ^ m) F₃ * M' 0 0) := by
  have h2 : (2 : RatFunc K) ≠ 0 := by norm_num
  have hC2 : RatFunc.C (2 * C_c) = 2 * RatFunc.C C_c := by simp [map_mul, map_ofNat]
  have hA2 : RatFunc.C (2 * A_c) = 2 * RatFunc.C A_c := by simp [map_mul, map_ofNat]
  simp only [mkB1CurveBlockD, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at hc hd hden2 ⊢
  set e0 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₀
  set e1 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₁
  set e2 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₂
  set e3 := RatFunc.eval (RatFunc.C.comp (RingHom.id K)) (RatFunc.X ^ m) F₃
  set cv := RatFunc.C C_c * RatFunc.X ^ ga
  set av := RatFunc.C A_c * RatFunc.X ^ al
  have hcv2 : RatFunc.C (2 * C_c) * RatFunc.X ^ ga = 2 * cv := by rw [hC2]; dsimp [cv]; ring
  have hav2 : RatFunc.C (2 * A_c) * RatFunc.X ^ al = 2 * av := by rw [hA2]; dsimp [av]; ring
  rw [hcv2, hav2] at hden2 ⊢
  have hf1c : e1 * cv ≠ 0 := by
    intro h0; apply hd; rw [h0, neg_zero, zero_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ring
  · have h1 : RatFunc.X ^ m * (2 * av) * (-(e1 * (2 * cv)) / (e0 + e2 * (2 * cv) + e3 * (2 * av))) / (2 * cv) =
        (-(e1 * (2 * cv)) / (e0 + e2 * (2 * cv) + e3 * (2 * av))) * (RatFunc.X ^ m * av / cv) := by
      field_simp [hc, h2]
    have h2' : (-(e1 * (2 * cv)) / (e0 + e2 * (2 * cv) + e3 * (2 * av))) /
        (-(e1 * cv) / (e0 + e2 * cv + e3 * av)) *
        (RatFunc.X ^ m * av * (-(e1 * cv) / (e0 + e2 * cv + e3 * av)) / cv) =
        (-(e1 * (2 * cv)) / (e0 + e2 * (2 * cv) + e3 * (2 * av))) * (RatFunc.X ^ m * av / cv) := by
      rw [div_eq_mul_inv, mul_assoc]
      set d1 := -(e1 * cv) / (e0 + e2 * cv + e3 * av)
      have hd1 : d1 ≠ 0 := hd
      have hfac : RatFunc.X ^ m * av * d1 / cv = d1 * (RatFunc.X ^ m * av / cv) := by ring
      rw [hfac, inv_mul_cancel_left₀ hd1]
    rw [h1, h2']
  · ring
  · exact (div_mul_cancel₀ _ hd).symm
  · have hν : (-(e1 * (2 * cv)) / (e0 + e2 * (2 * cv) + e3 * (2 * av))) /
        (-(e1 * cv) / (e0 + e2 * cv + e3 * av)) =
        2 * (e0 + e2 * cv + e3 * av) / (e0 + e2 * (2 * cv) + e3 * (2 * av)) := by
      rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero hden2 (neg_ne_zero.mpr hf1c)) hden2]; ring
    rw [hν, one_sub_div hden2]
    congr 1; ring

/-- Slot 1 `PGL₂` non-proportionality on Line 1+ from `L2.x1n ≠ E`. -/
theorem l2_slot1_pgl2_of_ne_E {F₀ F₁ F₂ F₃ : RatFunc K}
    {u v w R1 : Matrix (Fin 2) (Fin 2) (RatFunc K)} :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := revProd (u, v, w)
    let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
    let a11 := evalB1 ι F₀ u₀ * u₀ 1 1; let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    let a21 := evalB1 ι F₃ v₀; let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
    let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    let a32 := evalB1 ι F₃ w₀ * w₀ 1 1; let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
    let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    let det := -(a11 * a23 * a32 + a12 * a21 * a33)
    let x1n := -b1 * a23 * a32 - a12 * (b2 * a33 - a23 * b3)
    let x2n := a11 * (b2 * a33 - a23 * b3) - b1 * a21 * a33
    let L1 := (localMapB1 ι F₀ F₁ F₂ F₃ (u, v, w)).1
    det ≠ 0 → x1n ≠ 0 → x2n ≠ 0 → u₀ 0 1 ≠ 0 → R1 0 0 ≠ 0 →
    x1n ≠ x2n * (u₀ 0 0 / u₀ 0 1) * (R1 0 1 / R1 0 0) →
    R1 0 1 * L1 0 0 ≠ R1 0 0 * L1 0 1 := by
  intro ι M u₀ v₀ w₀ a11 a12 b1 a21 a23 b2 a32 a33 b3 det x1n x2n L1 hdet hx1n hx2n hu0b hR00 hne heq
  apply hne
  have hL00 : L1 0 0 = u₀ 0 0 * (det / x1n) := by
    simp only [L1, localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, inv_div]
    rfl
  have hL01 : L1 0 1 = u₀ 0 1 * (det / x2n) := by
    simp only [L1, localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, inv_div]
    rfl
  rw [hL00, hL01] at heq
  generalize hD : det = D at hdet heq
  generalize hX1 : x1n = X1 at hx1n hne heq
  generalize hX2 : x2n = X2 at hx2n hne heq
  generalize hU0 : u₀ 0 0 = U0 at hne heq
  generalize hU1 : u₀ 0 1 = U1 at hu0b hne heq
  generalize hR0 : R1 0 0 = R0 at hR00 hne heq
  generalize hR1 : R1 0 1 = R1' at hne heq
  field_simp [hdet, hx1n, hx2n, hu0b, hR00] at heq ⊢
  linear_combination -heq

/-- Slot 3 `PGL₂` non-proportionality on Line 1- from `R2.x3n ≠ E`. -/
theorem r2_slot3_pgl2_of_ne_E {F₀ F₁ F₂ F₃ : RatFunc K}
    {u v w L3 : Matrix (Fin 2) (Fin 2) (RatFunc K)} :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := revProd (u, v, w)
    let u₀ := baseU M; let v₀ := baseV M; let w₀ := baseW M
    let a11 := evalB1 ι F₀ u₀ * u₀ 1 1; let a12 := evalB1 ι F₁ u₀ * u₀ 1 0
    let b1  := -(evalB1 ι F₂ u₀ * u₀ 1 0 + evalB1 ι F₃ u₀ * u₀ 0 0) * u₀ 1 1
    let a21 := evalB1 ι F₃ v₀; let a23 := evalB1 ι F₁ v₀ * v₀ 1 0
    let b2  := -(evalB1 ι F₀ v₀ + evalB1 ι F₂ v₀ * v₀ 1 0)
    let a32 := evalB1 ι F₃ w₀ * w₀ 1 1; let a33 := evalB1 ι F₂ w₀ * w₀ 1 0 * w₀ 1 1
    let b3  := -(evalB1 ι F₀ w₀ * w₀ 1 1 + evalB1 ι F₁ w₀ * w₀ 1 0)
    let det := -(a11 * a23 * a32 + a12 * a21 * a33)
    let x1n := -b1 * a23 * a32 - a12 * (b2 * a33 - a23 * b3)
    let x3n := -a11 * b2 * a32 - a12 * a21 * b3 + b1 * a21 * a32
    let R3 := (localMapB1 ι F₀ F₁ F₂ F₃ (u, v, w)).2.1
    det ≠ 0 → x1n ≠ 0 → x3n ≠ 0 → L3 0 1 ≠ 0 →
    x3n ≠ v₀ 0 1 * det * (L3 0 0 / L3 0 1) →
    R3 0 1 * L3 0 0 ≠ R3 0 0 * L3 0 1 := by
  intro ι M u₀ v₀ w₀ a11 a12 b1 a21 a23 b2 a32 a33 b3 det x1n x3n R3 hdet hx1n hx3n hL01 hne heq
  apply hne
  have hR00 : R3 0 0 = x1n / det := by
    simp only [R3, localMapB1, solveB1, scaleTriple, dg, baseV, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, mul_one, inv_inv]
    rfl
  have hR01 : R3 0 1 = (x1n / det) * v₀ 0 1 * (det / x3n) := by
    simp only [R3, localMapB1, solveB1, scaleTriple, dg, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, inv_div]
    rfl
  rw [hR00, hR01] at heq
  generalize hD : det = D at hdet hne heq
  generalize hX1 : x1n = X1 at hx1n heq
  generalize hX3 : x3n = X3 at hx3n hne heq
  generalize hV1 : v₀ 0 1 = V1 at hne heq
  generalize hL0 : L3 0 0 = L0 at hne heq
  generalize hL1 : L3 0 1 = L1 at hL01 hne heq
  field_simp [hdet, hx1n, hx3n, hL01] at heq ⊢
  linear_combination -heq

/-- Pad or truncate a coefficient list to exact length `p` with trailing zeros. -/
def listPad : ℕ → List K → List K
  | 0, _ => []
  | p + 1, [] => 0 :: listPad p []
  | p + 1, x :: xs => x :: listPad p xs

private theorem take_listShift_zero {b : List K} :
    ∀ {p d : ℕ}, p ≤ d → (listShift d b).take p = listPad p [] := by
  intro p
  induction p with
  | zero => intro d _; rfl
  | succ p ih =>
    intro d hpd
    cases d with
    | zero => omega
    | succ d =>
      simp only [listShift, List.take_succ_cons, listPad]
      exact congrArg (0 :: ·) (ih (by omega))

theorem take_listAdd_listShift_right {a b : List K} :
    ∀ {p d : ℕ}, p ≤ d → (listAdd a (listShift d b)).take p = listPad p a := by
  induction a with
  | nil =>
    intro p d hpd
    simp only [listAdd]
    exact take_listShift_zero hpd
  | cons x xs ih =>
    intro p d hpd
    cases p with
    | zero => rfl
    | succ p =>
      cases d with
      | zero => omega
      | succ d =>
        simp only [listShift, listAdd, List.take_succ_cons, add_zero, listPad]
        exact congrArg (x :: ·) (ih (by omega))

theorem take_listAdd_listShift_left {a b : List K} :
    ∀ {p d : ℕ}, p ≤ d → (listAdd (listShift d a) b).take p = listPad p b := by
  induction b with
  | nil =>
    intro p d hpd
    have hadd : listAdd (listShift d a) ([] : List K) = listShift d a := by
      cases listShift d a <;> rfl
    rw [hadd]
    exact take_listShift_zero hpd
  | cons y ys ih =>
    intro p d hpd
    cases p with
    | zero => rfl
    | succ p =>
      cases d with
      | zero => omega
      | succ d =>
        simp only [listShift, listAdd, List.take_succ_cons, zero_add, listPad]
        exact congrArg (y :: ·) (ih (by omega))

/-- Zero-duplication wrapper for padding a `JetPair` to its precision `x.p`. -/
def jpPad (x : JetPair K) : JetPair K := ⟨x.p, x.tv, listPad x.p x.cs⟩

theorem jpPad_p (x : JetPair K) : (jpPad x).p = x.p := rfl
theorem jpPad_tv (x : JetPair K) : (jpPad x).tv = x.tv := rfl
theorem jpPad_mk (p : ℕ) (tv : ℤ) (cs : List K) :
    jpPad ⟨p, tv, cs⟩ = ⟨p, tv, listPad p cs⟩ := rfl

/-- Collapse `jpAdd .TL x y` to `⟨x.p, x.tv, listPad x.p x.cs⟩` whenever `x.p ≤ (y.tv - x.tv).toNat`. -/
theorem jpAdd_TL_pad {x y : JetPair K} (hd : x.p ≤ (y.tv - x.tv).toNat) :
    jpAdd .TL x y = ⟨x.p, x.tv, listPad x.p x.cs⟩ := by
  have hmin : min x.p (y.p + (y.tv - x.tv).toNat) = x.p := by omega
  simp only [jpAdd, hmin, take_listAdd_listShift_right hd]

/-- Collapse `jpAdd .TR x y` to `⟨y.p, y.tv, listPad y.p y.cs⟩` whenever `y.p ≤ (x.tv - y.tv).toNat`. -/
theorem jpAdd_TR_pad {x y : JetPair K} (hd : y.p ≤ (x.tv - y.tv).toNat) :
    jpAdd .TR x y = ⟨y.p, y.tv, listPad y.p y.cs⟩ := by
  have hmin : min (x.p + (x.tv - y.tv).toNat) y.p = y.p := by omega
  simp only [jpAdd, hmin, take_listAdd_listShift_left hd]

/-- Non-duplicating collapse of `jpAdd .TL x y` to `jpPad x`. -/
theorem jpAdd_TL_jpPad {x y : JetPair K} (hd : x.p ≤ (y.tv - x.tv).toNat) :
    jpAdd .TL x y = jpPad x := jpAdd_TL_pad hd

/-- Non-duplicating collapse of `jpAdd .TR x y` to `jpPad y`. -/
theorem jpAdd_TR_jpPad {x y : JetPair K} (hd : y.p ≤ (x.tv - y.tv).toNat) :
    jpAdd .TR x y = jpPad y := jpAdd_TR_pad hd

theorem toNat_eq_zero {z : ℤ} (h : z = 0) : z.toNat = 0 := by omega
theorem toNat_eq_one {z : ℤ} (h : z = 1) : z.toNat = 1 := by omega
theorem toNat_eq_two {z : ℤ} (h : z = 2) : z.toNat = 2 := by omega
theorem min_add_right' (a b : ℕ) : min a (a + b) = a := Nat.min_eq_left (Nat.le_add_right a b)
theorem min_add_left' (a b : ℕ) : min (a + b) a = a := Nat.min_eq_right (Nat.le_add_right a b)

end ScalingIdentities

end IntegrableSystems.Simplex.ThreeFold.ClassB1Line1Base
