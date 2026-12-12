module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT

/-!
# Staged, Depth-1 `OrdX + TJet` Step Engine (`ClassB1Staged`)

Wraps `ClassB1OrdXT` with:
1. `BlkHasOrdJetK M k j` — hides `BlkSpec (RatFunc K)` existentially so chamber proofs track ONLY
   4 integer `X`-orders (`BlkOrdK`) and 4 short `T`-jet lists (`BlkJet K`), with zero expression
   growth across the 8 tetrahedron steps.
2. `hasJP_div_of_mul` / `hasJP_inv_of_mul` — certifies `T`-jet quotients by a single polynomial
   multiplication (zero recursive `listInv` unfolding!).
3. `listEqTo` — quantifier-free prefix equality on `List K`, discharged by `field_simp; ring`.
4. `b1_step_ord_xt_staged` — depth-1 staged step theorem where every intermediate `JetPair K` is
   immediately replaced by its simplified certificate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Staged

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
open IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT

universe u

section StagedOps

variable {K : Type u} [Field K]

/-- Quantifier-free prefix equality of two coefficient lists up to index `< p`. -/
def listEqTo : ℕ → List K → List K → Prop
  | 0, _, _ => True
  | p + 1, a, b => listCoeff a p = listCoeff b p ∧ listEqTo p a b

theorem listEqTo_iff {p : ℕ} {a b : List K} :
    listEqTo p a b ↔ ∀ i < p, listCoeff a i = listCoeff b i := by
  induction p with
  | zero => simp [listEqTo]
  | succ p ih =>
    constructor
    · rintro ⟨hp, hrest⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih.mp hrest i hlt
      · exact hp
    · intro h
      exact ⟨h p (Nat.lt_succ_self p), ih.mpr fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩

/-- Quantifier-free zero prefix check: `listCoeff a i = 0` for all `i < d`. -/
def listZeroTo : ℕ → List K → Prop
  | 0, _ => True
  | d + 1, a => listCoeff a d = 0 ∧ listZeroTo d a

theorem listZeroTo_iff {d : ℕ} {a : List K} :
    listZeroTo d a ↔ ∀ i < d, listCoeff a i = 0 := by
  induction d with
  | zero => simp [listZeroTo]
  | succ d ih =>
    constructor
    · rintro ⟨hd, hrest⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih.mp hrest i hlt
      · exact hd
    · intro h
      exact ⟨h d (Nat.lt_succ_self d), ih.mpr fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩

theorem hasJP_cast' {f : RatFunc K} {j j' : JetPair K} (h : HasJP f j)
    (hp : j'.p ≤ j.p) (htv : j.tv = j'.tv) (hcs : listEqTo j'.p j.cs j'.cs) : HasJP f j' :=
  hasJP_cast h hp htv (listEqTo_iff.mp hcs)

/-- Certify `HasJP (f / g) jq` by a single multiplication `jq * jg = jf` (no `listInv`!). -/
theorem hasJP_div_of_mul {f g : RatFunc K} {jf jg jq : JetPair K}
    (hf : HasJP f jf) (hg : HasJP g jg) (hgp : 1 ≤ jg.p) (hg0 : listCoeff jg.cs 0 ≠ 0)
    (hp : jq.p ≤ min jf.p jg.p) (htv : jq.tv + jg.tv = jf.tv)
    (hmul : listEqTo jq.p (listMulTrunc jq.p jq.cs jg.cs) jf.cs) :
    HasJP (f / g) jq := by
  have hord_g : HasOrdVal g jg.tv (listCoeff jg.cs 0) := hasJet_to_hasOrdVal hgp hg hg0
  have hg_val0 : HasVal0 (g / (RatFunc.X : RatFunc K) ^ jg.tv) (listCoeff jg.cs 0) := hord_g.2
  have hg_inv_val0 : HasVal0 ((g / (RatFunc.X : RatFunc K) ^ jg.tv)⁻¹) (listCoeff jg.cs 0)⁻¹ :=
    hasVal0_inv hg_val0 hg0
  have hXne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hgne : g / (RatFunc.X : RatFunc K) ^ jg.tv ≠ 0 := by
    have hg0' : g ≠ 0 := hasOrdVal_ne_zero hord_g
    exact div_ne_zero hg0' (zpow_ne_zero jg.tv hXne)
  have hf' : HasJet jq.p f jf.tv jf.cs := hasJet_weaken (le_trans hp (Nat.min_le_left _ _)) hf
  have hg' : HasJet jq.p g jg.tv jg.cs := hasJet_weaken (le_trans hp (Nat.min_le_right _ _)) hg
  obtain ⟨rf, ⟨crf, hcrf⟩, heqf⟩ := hf'
  obtain ⟨rg, ⟨crg, hcrg⟩, heqg⟩ := hg'
  obtain ⟨qm, hqm⟩ := polyOfList_mulTrunc_mod jq.p jq.cs jg.cs
  have htake : polyOfList ((listMulTrunc jq.p jq.cs jg.cs).take jq.p) = polyOfList (jf.cs.take jq.p) := by
    ext n
    rw [polyOfList_coeff, polyOfList_coeff]
    by_cases hn : n < jq.p
    · simp only [listCoeff, List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte]
      exact listEqTo_iff.mp hmul n hn
    · simp only [listCoeff, List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte]
  have hmod : ∃ q : Polynomial K,
      polyOfList jq.cs * polyOfList jg.cs = polyOfList jf.cs + Polynomial.X ^ jq.p * q := by
    refine ⟨qm + polyOfList ((listMulTrunc jq.p jq.cs jg.cs).drop jq.p) - polyOfList (jf.cs.drop jq.p), ?_⟩
    have h1 := polyOfList_take_add_drop jq.p (listMulTrunc jq.p jq.cs jg.cs)
    have h2 := polyOfList_take_add_drop jq.p jf.cs
    rw [hqm, h1, htake, h2]; ring
  obtain ⟨q, hq⟩ := hmod
  have hq' : rfPoly (polyOfList jq.cs) * rfPoly (polyOfList jg.cs) =
      rfPoly (polyOfList jf.cs) + (RatFunc.X : RatFunc K) ^ jq.p * rfPoly q := by
    rw [← map_mul, hq]
    simp only [rfPoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X]
  have hdiv_eq : (f / g) / (RatFunc.X : RatFunc K) ^ jq.tv =
      (f / (RatFunc.X : RatFunc K) ^ jf.tv) / (g / (RatFunc.X : RatFunc K) ^ jg.tv) := by
    rw [← htv, zpow_add₀ hXne]
    have h1 : (RatFunc.X : RatFunc K) ^ jq.tv ≠ 0 := zpow_ne_zero jq.tv hXne
    have h2 : (RatFunc.X : RatFunc K) ^ jg.tv ≠ 0 := zpow_ne_zero jg.tv hXne
    have hg0' : g ≠ 0 := hasOrdVal_ne_zero hord_g
    field_simp [h1, h2, hg0']
  have hrem : (f / g) / (RatFunc.X : RatFunc K) ^ jq.tv =
      rfPoly (polyOfList jq.cs) + (RatFunc.X : RatFunc K) ^ jq.p *
        ((rf - rfPoly q - rfPoly (polyOfList jq.cs) * rg) * (g / (RatFunc.X : RatFunc K) ^ jg.tv)⁻¹) := by
    rw [hdiv_eq, div_eq_mul_inv]
    have hnum : f / (RatFunc.X : RatFunc K) ^ jf.tv -
        rfPoly (polyOfList jq.cs) * (g / (RatFunc.X : RatFunc K) ^ jg.tv) =
        (RatFunc.X : RatFunc K) ^ jq.p * (rf - rfPoly q - rfPoly (polyOfList jq.cs) * rg) := by
      rw [heqf, heqg, mul_add, hq']; ring
    calc (f / (RatFunc.X : RatFunc K) ^ jf.tv) * (g / (RatFunc.X : RatFunc K) ^ jg.tv)⁻¹
        = rfPoly (polyOfList jq.cs) * ((g / (RatFunc.X : RatFunc K) ^ jg.tv) *
            (g / (RatFunc.X : RatFunc K) ^ jg.tv)⁻¹) +
          (f / (RatFunc.X : RatFunc K) ^ jf.tv -
            rfPoly (polyOfList jq.cs) * (g / (RatFunc.X : RatFunc K) ^ jg.tv)) *
            (g / (RatFunc.X : RatFunc K) ^ jg.tv)⁻¹ := by ring
      _ = rfPoly (polyOfList jq.cs) + (RatFunc.X : RatFunc K) ^ jq.p *
            ((rf - rfPoly q - rfPoly (polyOfList jq.cs) * rg) *
              (g / (RatFunc.X : RatFunc K) ^ jg.tv)⁻¹) := by
          rw [mul_inv_cancel₀ hgne, mul_one, hnum]; ring
  refine ⟨_, ⟨_, hasVal0_mul (hasVal0_sub (hasVal0_sub hcrf (hasVal0_rfPoly q))
    (hasVal0_mul (hasVal0_rfPoly _) hcrg)) hg_inv_val0⟩, hrem⟩

theorem hasJP_inv_of_mul {g : RatFunc K} {jg jq : JetPair K}
    (hg : HasJP g jg) (hgp : 1 ≤ jg.p) (hg0 : listCoeff jg.cs 0 ≠ 0)
    (hp : jq.p ≤ jg.p) (htv : jq.tv + jg.tv = 0)
    (hmul : listEqTo jq.p (listMulTrunc jq.p jq.cs jg.cs) [1]) :
    HasJP g⁻¹ jq := by
  rw [← one_div]
  exact hasJP_div_of_mul (hasJP_one jq.p) hg hgp hg0 (le_min le_rfl hp) htv hmul

theorem hasJP_mul_eq {f g : RatFunc K} {jf jg jq : JetPair K}
    (hf : HasJP f jf) (hg : HasJP g jg)
    (hp : jq.p ≤ min jf.p jg.p) (htv : jf.tv + jg.tv = jq.tv)
    (hcs : listEqTo jq.p (listMulTrunc (min jf.p jg.p) jf.cs jg.cs) jq.cs) :
    HasJP (f * g) jq :=
  hasJP_cast' (hasJP_mul hf hg) hp htv hcs

theorem hasJP_evalF_eq [CharZero K] {r : RatFunc K} {jr jq : JetPair K}
    (hr : HasJP r jr) (hp1 : 1 ≤ jr.p) (htv0 : jr.tv = 0) (hr1 : ∃ rest, jr.cs = 1 :: rest)
    (v : ℤ) (c : K) (hp : jq.p ≤ jr.p) (htvq : jq.tv = 0)
    (hcs : listEqTo jq.p (listScale c (listZpow jr.p v jr.cs)) jq.cs) :
    HasJP (RatFunc.C c * r ^ v) jq :=
  hasJP_cast' (hasJP_evalF hr hp1 htv0 hr1 v c) hp htvq.symm hcs

/-- Quantifier-free version of `TSumCond`. -/
def TSumCondQ (tm : TSumMode) (x y : JetPair K) : Prop :=
  match tm with
  | .TL => x.tv < y.tv ∧ 1 ≤ min x.p (y.p + (y.tv - x.tv).toNat) ∧ listCoeff x.cs 0 ≠ 0
  | .TR => y.tv < x.tv ∧ 1 ≤ min (x.p + (x.tv - y.tv).toNat) y.p ∧ listCoeff y.cs 0 ≠ 0
  | .TE drop =>
    x.tv = y.tv ∧ drop + 1 ≤ min x.p y.p ∧
    listZeroTo drop (listAdd x.cs y.cs) ∧
    listCoeff (listAdd x.cs y.cs) drop ≠ 0

theorem tSumCond_of_Q {tm : TSumMode} {x y : JetPair K} (h : TSumCondQ tm x y) :
    TSumCond tm x y := by
  cases tm with
  | TL => exact h
  | TR => exact h
  | TE drop => exact ⟨h.1, h.2.1, listZeroTo_iff.mp h.2.2.1, h.2.2.2⟩

/-- Quantifier-free `XTCond`. -/
def XTCondQ (m : XTMode) (kx ky : ℤ) (jx jy : JetPair K) : Prop :=
  match m with
  | .XL => kx < ky
  | .XR => ky < kx
  | .XE tm => kx = ky ∧ TSumCondQ tm jx jy

theorem xtCond_of_Q {m : XTMode} {kx ky : ℤ} {jx jy : JetPair K} (h : XTCondQ m kx ky jx jy) :
    XTCond m kx ky jx jy := by
  cases m with
  | XL => exact h
  | XR => exact h
  | XE tm => exact ⟨h.1, tSumCond_of_Q h.2⟩

/-- Depth-1 check that `jq` equals `xtAddJ m jx jy` (truncated to `jq.p`). -/
def JPEq (j jq : JetPair K) : Prop :=
  jq.p ≤ j.p ∧ j.tv = jq.tv ∧ listEqTo jq.p j.cs jq.cs

/-- Depth-1 check that `jq` equals `jpDiv jf jg` via multiplication `jq * jg = jf`. -/
def JPDivOK (jf jg jq : JetPair K) : Prop :=
  1 ≤ jg.p ∧ listCoeff jg.cs 0 ≠ 0 ∧ jq.p ≤ min jf.p jg.p ∧
  jq.tv + jg.tv = jf.tv ∧ listEqTo jq.p (listMulTrunc jq.p jq.cs jg.cs) jf.cs

/-- Depth-1 check that `jq` equals `jpInv jg` via multiplication `jq * jg = [1]`. -/
def JPInvOK (jg jq : JetPair K) : Prop :=
  1 ≤ jg.p ∧ listCoeff jg.cs 0 ≠ 0 ∧ jq.p ≤ jg.p ∧
  jq.tv + jg.tv = 0 ∧ listEqTo jq.p (listMulTrunc jq.p jq.cs jg.cs) [1]

/-- Depth-1 check that `jq` equals `jpEvalF v c jr`. -/
def JPEvalOK (v : ℤ) (c : K) (jr jq : JetPair K) : Prop :=
  1 ≤ jr.p ∧ jr.tv = 0 ∧ (∃ rest, jr.cs = 1 :: rest) ∧
  jq.p ≤ jr.p ∧ jq.tv = 0 ∧ listEqTo jq.p (listScale c (listZpow jr.p v jr.cs)) jq.cs

private theorem hasJP_xtAdd_stg (x y : OrdPair (RatFunc K)) {jx jy jq : JetPair K} {m : XTMode}
    {kx ky : ℤ} (hx : HasJP x.c jx) (hy : HasJP y.c jy)
    (hkx : kx = x.k) (hky : ky = y.k)
    (hC : XTCondQ m kx ky jx jy) (heq : JPEq (xtAddJ m jx jy) jq) :
    SumCond (xtToX m) x y ∧ HasJP (opAdd (xtToX m) x y).c jq := by
  have h1 : SumCond (xtToX m) x y ∧ HasJP (opAdd (xtToX m) x y).c (xtAddJ m jx jy) := by
    have hC' : XTCond m x.k y.k jx jy := hkx ▸ hky ▸ xtCond_of_Q hC
    cases m with
    | XL => exact ⟨hC', hx⟩
    | XR => exact ⟨hC', hy⟩
    | XE tm =>
      obtain ⟨hk, htm⟩ := hC'
      obtain ⟨hjp, hne⟩ := hasJP_add hx hy htm
      exact ⟨⟨hk, hne⟩, hjp⟩
  exact ⟨h1.1, hasJP_cast' h1.2 heq.1 heq.2.1 heq.2.2⟩

private theorem hasJP_xtSub_stg (x y : OrdPair (RatFunc K)) {jx jy jq : JetPair K} {m : XTMode}
    {kx ky : ℤ} (hx : HasJP x.c jx) (hy : HasJP y.c jy)
    (hkx : kx = x.k) (hky : ky = y.k)
    (hC : XTCondQ m kx ky jx (jpNeg jy)) (heq : JPEq (xtAddJ m jx (jpNeg jy)) jq) :
    SumCond (xtToX m) x (opNeg y) ∧ HasJP (opAdd (xtToX m) x (opNeg y)).c jq :=
  hasJP_xtAdd_stg x (opNeg y) hx (hasJP_neg hy) hkx hky hC heq

/-! ### Existential `BlkHasOrdJetK` Wrapper -/

/-- `BlkHasOrdJetK M k j` hides `BlkSpec (RatFunc K)` existentially, exposing ONLY the 4 integer
`X`-orders `k : BlkOrdK` and the 4 `T`-jets `j : BlkJet K`. -/
def BlkHasOrdJetK (M : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K)))
    (k : BlkOrdK) (j : BlkJet K) : Prop :=
  ∃ s : BlkSpec (RatFunc K), blkOrdK s = k ∧ BlkHasOrdJet M s j

theorem blkHasOrdJetK_cast {M : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {k k' : BlkOrdK} {j j' : BlkJet K} (h : BlkHasOrdJetK M k j)
    (hk : k = k') (ha : JPEq j.a j'.a) (hb : JPEq j.b j'.b)
    (hc : JPEq j.c j'.c) (hd : JPEq j.d j'.d) : BlkHasOrdJetK M k' j' := by
  obtain ⟨s, hs, hord⟩ := h
  exact ⟨s, hs.trans hk, hord.1,
    hasJP_cast' hord.2.1 ha.1 ha.2.1 ha.2.2,
    hasJP_cast' hord.2.2.1 hb.1 hb.2.1 hb.2.2,
    hasJP_cast' hord.2.2.2.1 hc.1 hc.2.1 hc.2.2,
    hasJP_cast' hord.2.2.2.2 hd.1 hd.2.1 hd.2.2⟩

theorem mkB1CurveBlockA_xtK {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (p : ℕ) (hp : 1 ≤ p) (ga de m : ℤ) (hm : 0 < m)
    (tc td : ℤ) {C_k D_k : K} (hCk : C_k ≠ 0) (hDk : D_k ≠ 0)
    (m01 m012 : XTMode)
    (h01 : XTCondQ m01 de (v₁ * m + ga) ⟨p, td, [D_k]⟩ ⟨p, tc, [c₁ * C_k]⟩)
    (h012 : XTCondQ m012 (match m01 with | .XL => de | .XR => v₁ * m + ga | .XE _ => de)
      (v₂ * m + ga + de) (xtAddJ m01 ⟨p, td, [D_k]⟩ ⟨p, tc, [c₁ * C_k]⟩)
      ⟨p, tc + td, [c₂ * C_k * D_k]⟩)
    (ka kb : ℤ) (ja jb : JetPair K)
    (hka : (match m012 with
      | .XL => (match m01 with | .XL => de | .XR => v₁ * m + ga | .XE _ => de)
      | .XR => v₂ * m + ga + de
      | .XE _ => (match m01 with | .XL => de | .XR => v₁ * m + ga | .XE _ => de)) - (v₃ * m + de) = ka)
    (hkb : m + ka + de - ga = kb)
    (hja : JPDivOK (jpNeg (xtAddJ m012 (xtAddJ m01 ⟨p, td, [D_k]⟩ ⟨p, tc, [c₁ * C_k]⟩)
      ⟨p, tc + td, [c₂ * C_k * D_k]⟩)) ⟨p, td, [D_k]⟩ ja)
    (hjb : JPDivOK (jpMul ja ⟨p, td, [D_k]⟩) ⟨p, tc, [C_k]⟩ jb) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := mkB1CurveBlockA ι F₀ F₁ F₂ F₃ ga de m
      ((RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k)
      ((RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k)
    OnB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasOrdJetK M ⟨ka, kb, ga, de⟩ ⟨ja, jb, ⟨p, tc, [C_k]⟩, ⟨p, td, [D_k]⟩⟩ := by
  have h1 := mkB1CurveBlockA_xt hF₀ hF₁ hF₂ hF₃ p hp ga de m hm tc td hCk hDk m01 m012
    (xtCond_of_Q h01) (by cases m01 <;> exact xtCond_of_Q h012)
  refine ⟨h1.1, h1.2.1, _, ?_, h1.2.2.1, ?_, ?_, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩
  · have hka' : (opDiv (opNeg (opAdd (xtToX m012)
        (opAdd (xtToX m01) ⟨de, (RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k⟩
          ⟨v₁ * m + ga, (RatFunc.C.comp (RingHom.id K)) c₁ *
            ((RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k)⟩)
        ⟨v₂ * m + ga + de, (RatFunc.C.comp (RingHom.id K)) c₂ *
          ((RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k) *
          ((RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k)⟩))
        ⟨v₃ * m + de, (RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k⟩).k = ka := by
      cases m01 <;> cases m012 <;> simpa [opDiv, opNeg, opAdd, xtToX] using hka
    simp only [blkOrdK, hka', hkb]
  · set ι := RatFunc.C.comp (RingHom.id K)
    set C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
    set D_c : RatFunc K := (RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k
    have hjD : HasJP D_c ⟨p, td, [D_k]⟩ := hasJet_X_zpow_mul_C p td D_k
    have hjC : HasJP C_c ⟨p, tc, [C_k]⟩ := hasJet_X_zpow_mul_C p tc C_k
    have hjt1 : HasJP (ι c₁ * C_c) ⟨p, tc, [c₁ * C_k]⟩ := by
      have hEq : ι c₁ * C_c = (RatFunc.X : RatFunc K) ^ tc * RatFunc.C (c₁ * C_k) := by
        simp only [ι, C_c, RingHom.comp_apply, RingHom.id_apply, map_mul]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p tc (c₁ * C_k)
    have hjt2 : HasJP (ι c₂ * C_c * D_c) ⟨p, tc + td, [c₂ * C_k * D_k]⟩ := by
      have hEq : ι c₂ * C_c * D_c = (RatFunc.X : RatFunc K) ^ (tc + td) * RatFunc.C (c₂ * C_k * D_k) := by
        simp only [ι, C_c, D_c, RingHom.comp_apply, RingHom.id_apply, map_mul,
          zpow_add₀ (RatFunc.X_ne_zero (K := K))]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p (tc + td) (c₂ * C_k * D_k)
    have ha1 := hasJP_xtAdd_stg ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩ hjD hjt1 rfl rfl h01
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    have ha2 := hasJP_xtAdd_stg (opAdd (xtToX m01) ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
      ⟨v₂ * m + ga + de, ι c₂ * C_c * D_c⟩ ha1.2 hjt2 (by cases m01 <;> rfl) rfl h012
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    exact hasJP_div_of_mul (hasJP_neg ha2.2) hjD hja.1 hja.2.1 hja.2.2.1 hja.2.2.2.1 hja.2.2.2.2
  · set ι := RatFunc.C.comp (RingHom.id K)
    set C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
    set D_c : RatFunc K := (RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k
    have hjD : HasJP D_c ⟨p, td, [D_k]⟩ := hasJet_X_zpow_mul_C p td D_k
    have hjC : HasJP C_c ⟨p, tc, [C_k]⟩ := hasJet_X_zpow_mul_C p tc C_k
    have hjt1 : HasJP (ι c₁ * C_c) ⟨p, tc, [c₁ * C_k]⟩ := by
      have hEq : ι c₁ * C_c = (RatFunc.X : RatFunc K) ^ tc * RatFunc.C (c₁ * C_k) := by
        simp only [ι, C_c, RingHom.comp_apply, RingHom.id_apply, map_mul]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p tc (c₁ * C_k)
    have hjt2 : HasJP (ι c₂ * C_c * D_c) ⟨p, tc + td, [c₂ * C_k * D_k]⟩ := by
      have hEq : ι c₂ * C_c * D_c = (RatFunc.X : RatFunc K) ^ (tc + td) * RatFunc.C (c₂ * C_k * D_k) := by
        simp only [ι, C_c, D_c, RingHom.comp_apply, RingHom.id_apply, map_mul,
          zpow_add₀ (RatFunc.X_ne_zero (K := K))]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p (tc + td) (c₂ * C_k * D_k)
    have ha1 := hasJP_xtAdd_stg ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩ hjD hjt1 rfl rfl h01
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    have ha2 := hasJP_xtAdd_stg (opAdd (xtToX m01) ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
      ⟨v₂ * m + ga + de, ι c₂ * C_c * D_c⟩ ha1.2 hjt2 (by cases m01 <;> rfl) rfl h012
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    have hja' := hasJP_div_of_mul (hasJP_neg ha2.2) hjD hja.1 hja.2.1 hja.2.2.1 hja.2.2.2.1 hja.2.2.2.2
    exact hasJP_div_of_mul (hasJP_mul hja' hjD) hjC hjb.1 hjb.2.1 hjb.2.2.1 hjb.2.2.2.1 hjb.2.2.2.2

theorem mkB1CurveBlockD_xtK {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (p : ℕ) (hp : 1 ≤ p) (ga al m : ℤ) (hm : 0 < m)
    (tc ta : ℤ) {C_k A_k : K} (hCk : C_k ≠ 0) (hAk : A_k ≠ 0)
    (m02 m023 : XTMode)
    (h02 : XTCondQ m02 0 (v₂ * m + ga) ⟨p, 0, [1]⟩ ⟨p, tc, [c₂ * C_k]⟩)
    (h023 : XTCondQ m023 (match m02 with | .XL => 0 | .XR => v₂ * m + ga | .XE _ => 0)
      (v₃ * m + al) (xtAddJ m02 ⟨p, 0, [1]⟩ ⟨p, tc, [c₂ * C_k]⟩) ⟨p, ta, [A_k]⟩)
    (kd kb : ℤ) (jd jb : JetPair K)
    (hkd : v₁ * m + ga - (match m023 with
      | .XL => (match m02 with | .XL => 0 | .XR => v₂ * m + ga | .XE _ => 0)
      | .XR => v₃ * m + al
      | .XE _ => (match m02 with | .XL => 0 | .XR => v₂ * m + ga | .XE _ => 0)) = kd)
    (hkb : m + al + kd - ga = kb)
    (hjd : JPDivOK ⟨p, tc, [-(c₁ * C_k)]⟩
      (xtAddJ m023 (xtAddJ m02 ⟨p, 0, [1]⟩ ⟨p, tc, [c₂ * C_k]⟩) ⟨p, ta, [A_k]⟩) jd)
    (hjb : JPDivOK (jpMul ⟨p, ta, [A_k]⟩ jd) ⟨p, tc, [C_k]⟩ jb) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let M := mkB1CurveBlockD ι F₀ F₁ F₂ F₃ ga al m
      ((RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k)
      ((RatFunc.X : RatFunc K) ^ ta * RatFunc.C A_k)
    OnB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasOrdJetK M ⟨al, kb, ga, kd⟩ ⟨⟨p, ta, [A_k]⟩, jb, ⟨p, tc, [C_k]⟩, jd⟩ := by
  have h1 := mkB1CurveBlockD_xt hF₀ hF₁ hF₂ hF₃ p hp ga al m hm tc ta hCk hAk m02 m023
    (xtCond_of_Q h02) (by cases m02 <;> exact xtCond_of_Q h023) ⟨hjd.1, hjd.2.1⟩
  refine ⟨h1.1, h1.2.1, _, ?_, h1.2.2.1, h1.2.2.2.1, ?_, h1.2.2.2.2.2.1, ?_⟩
  · have hkd' : (opDiv ⟨v₁ * m + ga, -((RatFunc.C.comp (RingHom.id K)) c₁ *
        ((RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k))⟩
        (opAdd (xtToX m023)
          (opAdd (xtToX m02) ⟨0, 1⟩
            ⟨v₂ * m + ga, (RatFunc.C.comp (RingHom.id K)) c₂ *
              ((RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k)⟩)
          ⟨v₃ * m + al, (RatFunc.X : RatFunc K) ^ ta * RatFunc.C A_k⟩)).k = kd := by
      cases m02 <;> cases m023 <;> simpa [opDiv, opAdd, xtToX] using hkd
    simp only [blkOrdK, hkd', hkb]
  · set ι := RatFunc.C.comp (RingHom.id K)
    set C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
    set A_c : RatFunc K := (RatFunc.X : RatFunc K) ^ ta * RatFunc.C A_k
    have hjC : HasJP C_c ⟨p, tc, [C_k]⟩ := hasJet_X_zpow_mul_C p tc C_k
    have hjA : HasJP A_c ⟨p, ta, [A_k]⟩ := hasJet_X_zpow_mul_C p ta A_k
    have hjt2 : HasJP (ι c₂ * C_c) ⟨p, tc, [c₂ * C_k]⟩ := by
      have hEq : ι c₂ * C_c = (RatFunc.X : RatFunc K) ^ tc * RatFunc.C (c₂ * C_k) := by
        simp only [ι, C_c, RingHom.comp_apply, RingHom.id_apply, map_mul]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p tc (c₂ * C_k)
    have hjnum : HasJP (-(ι c₁ * C_c)) ⟨p, tc, [-(c₁ * C_k)]⟩ := by
      have hEq : -(ι c₁ * C_c) = (RatFunc.X : RatFunc K) ^ tc * RatFunc.C (-(c₁ * C_k)) := by
        simp only [ι, C_c, RingHom.comp_apply, RingHom.id_apply, map_neg, map_mul]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p tc (-(c₁ * C_k))
    have ha1 := hasJP_xtAdd_stg ⟨0, (1 : RatFunc K)⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩ (hasJP_one p) hjt2 rfl rfl h02
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    have ha2 := hasJP_xtAdd_stg (opAdd (xtToX m02) ⟨0, (1 : RatFunc K)⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩)
      ⟨v₃ * m + al, A_c⟩ ha1.2 hjA (by cases m02 <;> rfl) rfl h023
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    have hjd' := hasJP_div_of_mul hjnum ha2.2 hjd.1 hjd.2.1 hjd.2.2.1 hjd.2.2.2.1 hjd.2.2.2.2
    exact hasJP_div_of_mul (hasJP_mul hjA hjd') hjC hjb.1 hjb.2.1 hjb.2.2.1 hjb.2.2.2.1 hjb.2.2.2.2
  · set ι := RatFunc.C.comp (RingHom.id K)
    set C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
    set A_c : RatFunc K := (RatFunc.X : RatFunc K) ^ ta * RatFunc.C A_k
    have hjA : HasJP A_c ⟨p, ta, [A_k]⟩ := hasJet_X_zpow_mul_C p ta A_k
    have hjt2 : HasJP (ι c₂ * C_c) ⟨p, tc, [c₂ * C_k]⟩ := by
      have hEq : ι c₂ * C_c = (RatFunc.X : RatFunc K) ^ tc * RatFunc.C (c₂ * C_k) := by
        simp only [ι, C_c, RingHom.comp_apply, RingHom.id_apply, map_mul]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p tc (c₂ * C_k)
    have hjnum : HasJP (-(ι c₁ * C_c)) ⟨p, tc, [-(c₁ * C_k)]⟩ := by
      have hEq : -(ι c₁ * C_c) = (RatFunc.X : RatFunc K) ^ tc * RatFunc.C (-(c₁ * C_k)) := by
        simp only [ι, C_c, RingHom.comp_apply, RingHom.id_apply, map_neg, map_mul]; ring
      rw [hEq]; exact hasJet_X_zpow_mul_C p tc (-(c₁ * C_k))
    have ha1 := hasJP_xtAdd_stg ⟨0, (1 : RatFunc K)⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩ (hasJP_one p) hjt2 rfl rfl h02
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    have ha2 := hasJP_xtAdd_stg (opAdd (xtToX m02) ⟨0, (1 : RatFunc K)⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩)
      ⟨v₃ * m + al, A_c⟩ ha1.2 hjA (by cases m02 <;> rfl) rfl h023
      ⟨le_rfl, rfl, listEqTo_iff.mpr fun _ _ ↦ rfl⟩
    exact hasJP_div_of_mul hjnum ha2.2 hjd.1 hjd.2.1 hjd.2.2.1 hjd.2.2.2.1 hjd.2.2.2.2

/-! ### Staged Depth-1 `B1StepStg` Certificate & Step Theorem -/

/-- Pre-simplified intermediate `T`-jets for one `localMapB1` step so EVERY check is depth 1! -/
structure B1StepStg (K : Type u) where
  du  : JetPair K
  dv  : JetPair K
  dw  : JetPair K
  m00 : JetPair K
  m10 : JetPair K
  m20 : JetPair K
  m21 : JetPair K
  m22 : JetPair K
  Km  : JetPair K
  D   : JetPair K
  N   : JetPair K
  T   : JetPair K
  P   : JetPair K
  E   : JetPair K
  ub  : JetPair K
  ud  : JetPair K
  vb  : JetPair K
  wb  : JetPair K
  ru  : JetPair K
  rv  : JetPair K
  rw  : JetPair K
  f1u : JetPair K
  f2u : JetPair K
  f3u : JetPair K
  f1v : JetPair K
  f2v : JetPair K
  f3v : JetPair K
  f1w : JetPair K
  f2w : JetPair K
  f3w : JetPair K
  a12 : JetPair K
  b1s : JetPair K
  b1  : JetPair K
  a23 : JetPair K
  b2s : JetPair K
  a32 : JetPair K
  a33 : JetPair K
  b3s : JetPair K
  t23 : JetPair K
  dets : JetPair K
  x1n : JetPair K
  x2n : JetPair K
  x3a : JetPair K
  x3n : JetPair K
  x1  : JetPair K
  x2  : JetPair K
  x3  : JetPair K
  e1  : JetPair K
  e2  : JetPair K
  f   : JetPair K
  o1  : BlkJet K
  o2  : BlkJet K
  o3  : BlkJet K

/-- Pure depth-1 verification conditions for `B1StepStg` + simplified output `X`-orders `ko1, ko2, ko3`. -/
def B1StepStgCond (md : B1StepModesXT) (v₁ v₂ v₃ : ℤ) (c₁ c₂ : K)
    (ku kv kw : BlkOrdK) (ju jv jw : BlkJet K)
    (ko1 ko2 ko3 : BlkOrdK) (s : B1StepStg K) : Prop :=
  let kAdd : XTMode → ℤ → ℤ → ℤ := fun m x y ↦ match m with | .XL => x | .XR => y | .XE _ => x
  let kdu := ku.a + ku.d; let kdv := kv.a + kv.d; let kdw := kw.a + kw.d
  let km00 := kv.a + ku.a
  let km10 := kAdd md.m10 (kw.a + ku.c) (kw.b + kv.c + ku.a)
  let km20 := kAdd md.m20 (kw.c + ku.c) (kw.d + kv.c + ku.a)
  let km21 := kAdd md.m21 (kw.c + ku.d) (kw.d + kv.c + ku.b)
  let km22 := kw.d + kv.d
  let kKm  := kv.a + kw.a + kdu
  let kD   := kv.d + ku.d + kdw
  let kN   := kAdd md.N (ku.b + kw.d + kdv) (kv.b + kw.c + ku.d)
  let kT   := kAdd md.T (ku.a + kw.b + kdv) (kv.b + kw.a + ku.c)
  let kP   := kAdd md.P (ku.b + kw.b + kdv) (kv.b + kw.a + ku.d)
  let kE   := kAdd md.E (kdu + kdv + kdw) (km20 + kP)
  let kua  := km00; let kub := kKm + kN - kE; let kuc := km10; let kud := kKm + kD - kE
  let kvb  := kP - kE; let kvc := km20
  let kwb  := kT - kKm; let kwc := km21; let kwd := km22
  let kru  := kub + kuc - (kua + kud); let krv := kvb + kvc; let krw := kwb + kwc - kwd
  let ka11 := kud; let ka12 := v₁ * kru + kuc
  let kb1  := kAdd md.b1 (v₂ * kru + kuc) (v₃ * kru + kua) + kud
  let ka21 := v₃ * krv; let ka23 := v₁ * krv + kvc
  let kb2  := kAdd md.b2 0 (v₂ * krv + kvc)
  let ka32 := v₃ * krw + kwd; let ka33 := v₂ * krw + kwc + kwd
  let kb3  := kAdd md.b3 kwd (v₁ * krw + kwc)
  let kt23 := kAdd md.t23 (kb2 + ka33) (ka23 + kb3)
  let kdet := kAdd md.det (ka11 + ka23 + ka32) (ka12 + ka21 + ka33)
  let kx1n := kAdd md.x1n (kb1 + ka23 + ka32) (ka12 + kt23)
  let kx2n := kAdd md.x2n (ka11 + kt23) (kb1 + ka21 + ka33)
  let kx3a := kAdd md.x3a (ka11 + kb2 + ka32) (ka12 + ka21 + kb3)
  let kx3n := kAdd md.x3b kx3a (kb1 + ka21 + ka32)
  let kx1 := kx1n - kdet; let kx2 := kx2n - kdet; let kx3 := kx3n - kdet
  let f0u := jpOne s.ru.p; let f0v := jpOne s.rv.p; let f0w := jpOne s.rw.p
  let a11 := jpMul f0u s.ud
  let b2  := jpNeg s.b2s
  let b3  := jpNeg s.b3s
  let det := jpNeg s.dets
  -- Part 1: X-order inequalities & output X-orders
  (ku.a + ku.d < ku.b + ku.c ∧ kv.a + kv.d < kv.b + kv.c ∧ kw.a + kw.d < kw.b + kw.c ∧
   0 < kru ∧ 0 < krv ∧ 0 < krw ∧
   kua - kx1 = ko1.a ∧ kub - kx2 = ko1.b ∧ kuc - kx1 = ko1.c ∧ kud - kx2 = ko1.d ∧
   kx1 = ko2.a ∧ kx1 + kvb - kx3 = ko2.b ∧ kvc = ko2.c ∧ -kx3 = ko2.d ∧
   kx2 = ko3.a ∧ kx2 + kwb = ko3.b ∧ kx3 + kwc = ko3.c ∧ kx3 + kwd = ko3.d) ∧
  -- Part 2: Factorized base blocks (depth-1 products & sums)
  (JPEq (jpMul ju.a ju.d) s.du ∧ JPEq (jpMul jv.a jv.d) s.dv ∧ JPEq (jpMul jw.a jw.d) s.dw ∧
   JPEq (jpMul jv.a ju.a) s.m00 ∧
   XTCondQ md.m10 (kw.a + ku.c) (kw.b + kv.c + ku.a) (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a) ∧
   JPEq (xtAddJ md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)) s.m10 ∧
   XTCondQ md.m20 (kw.c + ku.c) (kw.d + kv.c + ku.a) (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a) ∧
   JPEq (xtAddJ md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)) s.m20 ∧
   XTCondQ md.m21 (kw.c + ku.d) (kw.d + kv.c + ku.b) (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b) ∧
   JPEq (xtAddJ md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)) s.m21 ∧
   JPEq (jpMul jw.d jv.d) s.m22 ∧
   JPEq (jpMul (jpMul jv.a jw.a) s.du) s.Km ∧
   JPEq (jpMul (jpMul jv.d ju.d) s.dw) s.D ∧
   XTCondQ md.N (ku.b + kw.d + kdv) (kv.b + kw.c + ku.d)
     (jpMul (jpMul ju.b jw.d) s.dv) (jpNeg (jpMul (jpMul jv.b jw.c) ju.d)) ∧
   JPEq (xtAddJ md.N (jpMul (jpMul ju.b jw.d) s.dv) (jpNeg (jpMul (jpMul jv.b jw.c) ju.d))) s.N ∧
   XTCondQ md.T (ku.a + kw.b + kdv) (kv.b + kw.a + ku.c)
     (jpMul (jpMul ju.a jw.b) s.dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.c)) ∧
   JPEq (xtAddJ md.T (jpMul (jpMul ju.a jw.b) s.dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.c))) s.T ∧
   XTCondQ md.P (ku.b + kw.b + kdv) (kv.b + kw.a + ku.d)
     (jpMul (jpMul ju.b jw.b) s.dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.d)) ∧
   JPEq (xtAddJ md.P (jpMul (jpMul ju.b jw.b) s.dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.d))) s.P ∧
   XTCondQ md.E (kdu + kdv + kdw) (km20 + kP)
     (jpMul (jpMul s.du s.dv) s.dw) (jpNeg (jpMul s.m20 s.P)) ∧
   JPEq (xtAddJ md.E (jpMul (jpMul s.du s.dv) s.dw) (jpNeg (jpMul s.m20 s.P))) s.E) ∧
  -- Part 3: Quotients ub, ud, vb, wb and cross-ratios ru, rv, rw
  (JPDivOK (jpMul s.Km s.N) s.E s.ub ∧
   JPDivOK (jpMul s.Km s.D) s.E s.ud ∧
   JPDivOK (jpNeg s.P) s.E s.vb ∧
   JPDivOK s.T s.Km s.wb ∧
   JPDivOK (jpMul s.ub s.m10) (jpMul s.m00 s.ud) s.ru ∧
   JPEq (jpMul s.vb s.m20) s.rv ∧
   JPDivOK (jpMul s.wb s.m21) s.m22 s.rw) ∧
  -- Part 4: Curve evaluations f1..f3 on ru, rv, rw
  (JPEvalOK v₁ c₁ s.ru s.f1u ∧ JPEvalOK v₂ c₂ s.ru s.f2u ∧ JPEvalOK v₃ 1 s.ru s.f3u ∧
   JPEvalOK v₁ c₁ s.rv s.f1v ∧ JPEvalOK v₂ c₂ s.rv s.f2v ∧ JPEvalOK v₃ 1 s.rv s.f3v ∧
   JPEvalOK v₁ c₁ s.rw s.f1w ∧ JPEvalOK v₂ c₂ s.rw s.f2w ∧ JPEvalOK v₃ 1 s.rw s.f3w) ∧
  -- Part 5: Cramer linear system & numerators
  (JPEq (jpMul s.f1u s.m10) s.a12 ∧
   XTCondQ md.b1 (v₂ * kru + kuc) (v₃ * kru + kua) (jpMul s.f2u s.m10) (jpMul s.f3u s.m00) ∧
   JPEq (xtAddJ md.b1 (jpMul s.f2u s.m10) (jpMul s.f3u s.m00)) s.b1s ∧
   JPEq (jpMul (jpNeg s.b1s) s.ud) s.b1 ∧
   JPEq (jpMul s.f1v s.m20) s.a23 ∧
   XTCondQ md.b2 0 (v₂ * krv + kvc) f0v (jpMul s.f2v s.m20) ∧
   JPEq (xtAddJ md.b2 f0v (jpMul s.f2v s.m20)) s.b2s ∧
   JPEq (jpMul s.f3w s.m22) s.a32 ∧
   JPEq (jpMul (jpMul s.f2w s.m21) s.m22) s.a33 ∧
   XTCondQ md.b3 kwd (v₁ * krw + kwc) (jpMul f0w s.m22) (jpMul s.f1w s.m21) ∧
   JPEq (xtAddJ md.b3 (jpMul f0w s.m22) (jpMul s.f1w s.m21)) s.b3s ∧
   XTCondQ md.t23 (kb2 + ka33) (ka23 + kb3) (jpMul b2 s.a33) (jpNeg (jpMul s.a23 b3)) ∧
   JPEq (xtAddJ md.t23 (jpMul b2 s.a33) (jpNeg (jpMul s.a23 b3))) s.t23 ∧
   XTCondQ md.det (ka11 + ka23 + ka32) (ka12 + ka21 + ka33)
     (jpMul (jpMul a11 s.a23) s.a32) (jpMul (jpMul s.a12 s.f3v) s.a33) ∧
   JPEq (xtAddJ md.det (jpMul (jpMul a11 s.a23) s.a32) (jpMul (jpMul s.a12 s.f3v) s.a33)) s.dets ∧
   XTCondQ md.x1n (kb1 + ka23 + ka32) (ka12 + kt23)
     (jpMul (jpMul (jpNeg s.b1) s.a23) s.a32) (jpNeg (jpMul s.a12 s.t23)) ∧
   JPEq (xtAddJ md.x1n (jpMul (jpMul (jpNeg s.b1) s.a23) s.a32) (jpNeg (jpMul s.a12 s.t23))) s.x1n ∧
   XTCondQ md.x2n (ka11 + kt23) (kb1 + ka21 + ka33)
     (jpMul a11 s.t23) (jpNeg (jpMul (jpMul s.b1 s.f3v) s.a33)) ∧
   JPEq (xtAddJ md.x2n (jpMul a11 s.t23) (jpNeg (jpMul (jpMul s.b1 s.f3v) s.a33))) s.x2n ∧
   XTCondQ md.x3a (ka11 + kb2 + ka32) (ka12 + ka21 + kb3)
     (jpMul (jpMul (jpNeg a11) b2) s.a32) (jpNeg (jpMul (jpMul s.a12 s.f3v) b3)) ∧
   JPEq (xtAddJ md.x3a (jpMul (jpMul (jpNeg a11) b2) s.a32) (jpNeg (jpMul (jpMul s.a12 s.f3v) b3))) s.x3a ∧
   XTCondQ md.x3b kx3a (kb1 + ka21 + ka32) s.x3a (jpMul (jpMul s.b1 s.f3v) s.a32) ∧
   JPEq (xtAddJ md.x3b s.x3a (jpMul (jpMul s.b1 s.f3v) s.a32)) s.x3n) ∧
  -- Part 6: Scalings x1, x2, x3, e1, e2, f & output blocks o1, o2, o3
  (JPDivOK s.x1n det s.x1 ∧ JPDivOK s.x2n det s.x2 ∧ JPDivOK s.x3n det s.x3 ∧
   JPInvOK s.x1 s.e1 ∧ JPInvOK s.x2 s.e2 ∧ JPInvOK s.x3 s.f ∧
   JPEq (jpMul s.m00 s.e1) s.o1.a ∧ JPEq (jpMul s.ub s.e2) s.o1.b ∧
   JPEq (jpMul s.m10 s.e1) s.o1.c ∧ JPEq (jpMul s.ud s.e2) s.o1.d ∧
   JPEq s.x1 s.o2.a ∧ JPEq (jpMul (jpMul s.x1 s.vb) s.f) s.o2.b ∧
   JPEq s.m20 s.o2.c ∧ JPEq s.f s.o2.d ∧
   JPEq s.x2 s.o3.a ∧ JPEq (jpMul s.x2 s.wb) s.o3.b ∧
   JPEq (jpMul s.x3 s.m21) s.o3.c ∧ JPEq (jpMul s.x3 s.m22) s.o3.d)

private theorem kAdd_eq' (m : XTMode) (x y : OrdPair (RatFunc K)) :
    (opAdd (xtToX m) x y).k = match m with | .XL => x.k | .XR => y.k | .XE _ => x.k := by
  cases m <;> rfl

set_option maxHeartbeats 800000 in
/-- **Staged Depth-1 Two-Scale Step Theorem:**
Certifies `B1DomainNZL` and produces `BlkHasOrdJetK` for all 3 output blocks using ONLY depth-1
intermediate `JetPair` checks (zero nested `listInv`!). -/
theorem b1_step_ord_xt_staged [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {ku kv kw : BlkOrdK} {ju jv jw : BlkJet K}
    (huK : BlkHasOrdJetK u ku ju) (hvK : BlkHasOrdJetK v kv jv) (hwK : BlkHasOrdJetK w kw jw)
    (md : B1StepModesXT) (ko1 ko2 ko3 : BlkOrdK) (stg : B1StepStg K)
    (hC : B1StepStgCond md v₁ v₂ v₃ c₁ c₂ ku kv kw ju jv jw ko1 ko2 ko3 stg) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let out := localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ (u, v, w)
    B1DomainNZL ι F₀ F₁ F₂ F₃ (u, v, w) ∧
    BlkHasOrdJetK out.1 ko1 stg.o1 ∧
    BlkHasOrdJetK out.2.1 ko2 stg.o2 ∧
    BlkHasOrdJetK out.2.2 ko3 stg.o3 := by
  obtain ⟨su, hsu, hu⟩ := huK
  obtain ⟨sv, hsv, hv⟩ := hvK
  obtain ⟨sw, hsw, hw⟩ := hwK
  subst hsu hsv hsw
  set ι := RatFunc.C.comp (RingHom.id K)
  let mdF := md.toFac
  let duS  := opMul su.a su.d; let dvS := opMul sv.a sv.d; let dwS := opMul sw.a sw.d
  let m00S := opMul sv.a su.a
  let m10S := opAdd mdF.m10 (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a)
  let m20S := opAdd mdF.m20 (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a)
  let m21S := opAdd mdF.m21 (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b)
  let m22S := opMul sw.d sv.d
  let KmS  := opMul (opMul sv.a sw.a) duS
  let DS   := opMul (opMul sv.d su.d) dwS
  let NS   := opAdd mdF.N (opMul (opMul su.b sw.d) dvS) (opNeg (opMul (opMul sv.b sw.c) su.d))
  let TS   := opAdd mdF.T (opMul (opMul su.a sw.b) dvS) (opNeg (opMul (opMul sv.b sw.a) su.c))
  let PS   := opAdd mdF.P (opMul (opMul su.b sw.b) dvS) (opNeg (opMul (opMul sv.b sw.a) su.d))
  let ES   := opAdd mdF.E (opMul (opMul duS dvS) dwS) (opNeg (opMul m20S PS))
  let uaS  := m00S; let ubS := opDiv (opMul KmS NS) ES; let ucS := m10S; let udS := opDiv (opMul KmS DS) ES
  let vbS  := opDiv (opNeg PS) ES; let vcS := m20S
  let wbS  := opDiv TS KmS; let wcS := m21S; let wdS := m22S
  let ruS  := opDiv (opMul ubS ucS) (opMul uaS udS)
  let rvS  := opMul vbS vcS
  let rwS  := opDiv (opMul wbS wcS) wdS
  let f0uS := opEvalF 0 1 ruS; let f1uS := opEvalF v₁ (ι c₁) ruS
  let f2uS := opEvalF v₂ (ι c₂) ruS; let f3uS := opEvalF v₃ 1 ruS
  let f0vS := opEvalF 0 1 rvS; let f1vS := opEvalF v₁ (ι c₁) rvS
  let f2vS := opEvalF v₂ (ι c₂) rvS; let f3vS := opEvalF v₃ 1 rvS
  let f0wS := opEvalF 0 1 rwS; let f1wS := opEvalF v₁ (ι c₁) rwS
  let f2wS := opEvalF v₂ (ι c₂) rwS; let f3wS := opEvalF v₃ 1 rwS
  let a11S := opMul f0uS udS; let a12S := opMul f1uS ucS
  let b1sS := opAdd mdF.b1 (opMul f2uS ucS) (opMul f3uS uaS)
  let b1S  := opMul (opNeg b1sS) udS
  let a21S := f3vS; let a23S := opMul f1vS vcS
  let b2sS := opAdd mdF.b2 f0vS (opMul f2vS vcS); let b2S := opNeg b2sS
  let a32S := opMul f3wS wdS; let a33S := opMul (opMul f2wS wcS) wdS
  let b3sS := opAdd mdF.b3 (opMul f0wS wdS) (opMul f1wS wcS); let b3S := opNeg b3sS
  let t23S := opAdd mdF.t23 (opMul b2S a33S) (opNeg (opMul a23S b3S))
  let detsS := opAdd mdF.det (opMul (opMul a11S a23S) a32S) (opMul (opMul a12S a21S) a33S)
  let detS := opNeg detsS
  let x1nS := opAdd mdF.x1n (opMul (opMul (opNeg b1S) a23S) a32S) (opNeg (opMul a12S t23S))
  let x2nS := opAdd mdF.x2n (opMul a11S t23S) (opNeg (opMul (opMul b1S a21S) a33S))
  let x3_1S := opMul (opMul (opNeg a11S) b2S) a32S
  let x3_2S := opNeg (opMul (opMul a12S a21S) b3S)
  let x3_3S := opMul (opMul b1S a21S) a32S
  let x3aS := opAdd mdF.x3a x3_1S x3_2S
  let x3nS := opAdd mdF.x3b x3aS x3_3S
  let x1S  := opDiv x1nS detS; let x2S := opDiv x2nS detS; let x3S := opDiv x3nS detS
  let e1S  := opInv x1S; let e2S := opInv x2S; let fS := opInv x3S
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hC
  obtain ⟨hdu, hdv, hdw, hru_pos, hrv_pos, hrw_pos,
    hko1a, hko1b, hko1c, hko1d, hko2a, hko2b, hko2c, hko2d, hko3a, hko3b, hko3c, hko3d⟩ := p1
  obtain ⟨edu, edv, edw, em00, cm10, em10, cm20, em20, cm21, em21, em22, eKm, eD,
    cN, eN, cT, eT, cP, eP, cE, eE⟩ := p2
  obtain ⟨dub, dud, dvb, dwb, dru, erv, drw⟩ := p3
  obtain ⟨ef1u, ef2u, ef3u, ef1v, ef2v, ef3v, ef1w, ef2w, ef3w⟩ := p4
  obtain ⟨ea12, cb1, eb1s, eb1, ea23, cb2, eb2s, ea32, ea33, cb3, eb3s,
    ct23, et23, cdet, edets, cx1n, ex1n, cx2n, ex2n, cx3a, ex3a, cx3b, ex3n⟩ := p5
  obtain ⟨dx1, dx2, dx3, ie1, ie2, if_, eo1a, eo1b, eo1c, eo1d, eo2a, eo2b, eo2c, eo2d,
    eo3a, eo3b, eo3c, eo3d⟩ := p6
  have hru_pos' : 0 < ruS.k := by
    simpa only [ruS, ubS, ucS, uaS, udS, m00S, m10S, m20S, KmS, DS, NS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, blkOrdK] using hru_pos
  have hrv_pos' : 0 < rvS.k := by
    simpa only [rvS, vbS, vcS, m20S, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, blkOrdK] using hrv_pos
  have hrw_pos' : 0 < rwS.k := by
    simpa only [rwS, wbS, wcS, wdS, m21S, m22S, KmS, TS, duS, dvS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, blkOrdK] using hrw_pos
  have hdu_j := hasJP_cast' (hasJP_mul hu.2.1 hu.2.2.2.2) edu.1 edu.2.1 edu.2.2
  have hdv_j := hasJP_cast' (hasJP_mul hv.2.1 hv.2.2.2.2) edv.1 edv.2.1 edv.2.2
  have hdw_j := hasJP_cast' (hasJP_mul hw.2.1 hw.2.2.2.2) edw.1 edw.2.1 edw.2.2
  have hm00_j := hasJP_cast' (hasJP_mul hv.2.1 hu.2.1) em00.1 em00.2.1 em00.2.2
  have hm10 := hasJP_xtAdd_stg (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a)
    (hasJP_mul hw.2.1 hu.2.2.2.1) (hasJP_mul (hasJP_mul hw.2.2.1 hv.2.2.2.1) hu.2.1) rfl rfl cm10 em10
  have hm20 := hasJP_xtAdd_stg (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a)
    (hasJP_mul hw.2.2.2.1 hu.2.2.2.1) (hasJP_mul (hasJP_mul hw.2.2.2.2 hv.2.2.2.1) hu.2.1) rfl rfl cm20 em20
  have hm21 := hasJP_xtAdd_stg (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b)
    (hasJP_mul hw.2.2.2.1 hu.2.2.2.2) (hasJP_mul (hasJP_mul hw.2.2.2.2 hv.2.2.2.1) hu.2.2.1) rfl rfl cm21 em21
  have hm22_j := hasJP_cast' (hasJP_mul hw.2.2.2.2 hv.2.2.2.2) em22.1 em22.2.1 em22.2.2
  have hKm_j := hasJP_cast' (hasJP_mul (hasJP_mul hv.2.1 hw.2.1) hdu_j) eKm.1 eKm.2.1 eKm.2.2
  have hD_j := hasJP_cast' (hasJP_mul (hasJP_mul hv.2.2.2.2 hu.2.2.2.2) hdw_j) eD.1 eD.2.1 eD.2.2
  have hN := hasJP_xtSub_stg (opMul (opMul su.b sw.d) dvS) (opMul (opMul sv.b sw.c) su.d)
    (hasJP_mul (hasJP_mul hu.2.2.1 hw.2.2.2.2) hdv_j) (hasJP_mul (hasJP_mul hv.2.2.1 hw.2.2.2.1) hu.2.2.2.2) rfl rfl cN eN
  have hT := hasJP_xtSub_stg (opMul (opMul su.a sw.b) dvS) (opMul (opMul sv.b sw.a) su.c)
    (hasJP_mul (hasJP_mul hu.2.1 hw.2.2.1) hdv_j) (hasJP_mul (hasJP_mul hv.2.2.1 hw.2.1) hu.2.2.2.1) rfl rfl cT eT
  have hP := hasJP_xtSub_stg (opMul (opMul su.b sw.b) dvS) (opMul (opMul sv.b sw.a) su.d)
    (hasJP_mul (hasJP_mul hu.2.2.1 hw.2.2.1) hdv_j) (hasJP_mul (hasJP_mul hv.2.2.1 hw.2.1) hu.2.2.2.2) rfl rfl cP eP
  have hE := hasJP_xtSub_stg (opMul (opMul duS dvS) dwS) (opMul m20S PS)
    (hasJP_mul (hasJP_mul hdu_j hdv_j) hdw_j) (hasJP_mul hm20.2 hP.2) rfl
    (by simp only [m20S, PS, dvS, mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, blkOrdK]) cE eE
  have hub_j := hasJP_div_of_mul (hasJP_mul hKm_j hN.2) hE.2 dub.1 dub.2.1 dub.2.2.1 dub.2.2.2.1 dub.2.2.2.2
  have hud_j := hasJP_div_of_mul (hasJP_mul hKm_j hD_j) hE.2 dud.1 dud.2.1 dud.2.2.1 dud.2.2.2.1 dud.2.2.2.2
  have hvb_j := hasJP_div_of_mul (hasJP_neg hP.2) hE.2 dvb.1 dvb.2.1 dvb.2.2.1 dvb.2.2.2.1 dvb.2.2.2.2
  have hwb_j := hasJP_div_of_mul hT.2 hKm_j dwb.1 dwb.2.1 dwb.2.2.1 dwb.2.2.2.1 dwb.2.2.2.2
  have hru_j := hasJP_div_of_mul (hasJP_mul hub_j hm10.2) (hasJP_mul hm00_j hud_j)
    dru.1 dru.2.1 dru.2.2.1 dru.2.2.2.1 dru.2.2.2.2
  have hrv_j := hasJP_cast' (hasJP_mul hvb_j hm20.2) erv.1 erv.2.1 erv.2.2
  have hrw_j := hasJP_div_of_mul (hasJP_mul hwb_j hm21.2) hm22_j
    drw.1 drw.2.1 drw.2.2.1 drw.2.2.2.1 drw.2.2.2.2
  have hf0u : HasJP f0uS.c (jpOne stg.ru.p) := by
    simpa [f0uS, opEvalF, zpow_zero, mul_one] using hasJP_one (K := K) stg.ru.p
  have hf0v : HasJP f0vS.c (jpOne stg.rv.p) := by
    simpa [f0vS, opEvalF, zpow_zero, mul_one] using hasJP_one (K := K) stg.rv.p
  have hf0w : HasJP f0wS.c (jpOne stg.rw.p) := by
    simpa [f0wS, opEvalF, zpow_zero, mul_one] using hasJP_one (K := K) stg.rw.p
  have hf1u := hasJP_evalF_eq hru_j ef1u.1 ef1u.2.1 ef1u.2.2.1 v₁ c₁ ef1u.2.2.2.1 ef1u.2.2.2.2.1 ef1u.2.2.2.2.2
  have hf2u := hasJP_evalF_eq hru_j ef2u.1 ef2u.2.1 ef2u.2.2.1 v₂ c₂ ef2u.2.2.2.1 ef2u.2.2.2.2.1 ef2u.2.2.2.2.2
  have hf3u := hasJP_evalF_eq hru_j ef3u.1 ef3u.2.1 ef3u.2.2.1 v₃ 1 ef3u.2.2.2.1 ef3u.2.2.2.2.1 ef3u.2.2.2.2.2
  have hf1v := hasJP_evalF_eq hrv_j ef1v.1 ef1v.2.1 ef1v.2.2.1 v₁ c₁ ef1v.2.2.2.1 ef1v.2.2.2.2.1 ef1v.2.2.2.2.2
  have hf2v := hasJP_evalF_eq hrv_j ef2v.1 ef2v.2.1 ef2v.2.2.1 v₂ c₂ ef2v.2.2.2.1 ef2v.2.2.2.2.1 ef2v.2.2.2.2.2
  have hf3v := hasJP_evalF_eq hrv_j ef3v.1 ef3v.2.1 ef3v.2.2.1 v₃ 1 ef3v.2.2.2.1 ef3v.2.2.2.2.1 ef3v.2.2.2.2.2
  have hf1w := hasJP_evalF_eq hrw_j ef1w.1 ef1w.2.1 ef1w.2.2.1 v₁ c₁ ef1w.2.2.2.1 ef1w.2.2.2.2.1 ef1w.2.2.2.2.2
  have hf2w := hasJP_evalF_eq hrw_j ef2w.1 ef2w.2.1 ef2w.2.2.1 v₂ c₂ ef2w.2.2.2.1 ef2w.2.2.2.2.1 ef2w.2.2.2.2.2
  have hf3w := hasJP_evalF_eq hrw_j ef3w.1 ef3w.2.1 ef3w.2.2.1 v₃ 1 ef3w.2.2.2.1 ef3w.2.2.2.2.1 ef3w.2.2.2.2.2
  simp only [map_one] at hf3u hf3v hf3w
  have ha11_j := hasJP_mul hf0u hud_j
  have ha12_j := hasJP_cast' (hasJP_mul hf1u hm10.2) ea12.1 ea12.2.1 ea12.2.2
  have hb1s := hasJP_xtAdd_stg (opMul f2uS ucS) (opMul f3uS uaS)
    (hasJP_mul hf2u hm10.2) (hasJP_mul hf3u hm00_j)
    (by simp only [f2uS, ucS, ruS, ubS, uaS, udS, m00S, m10S, m20S, KmS, DS, NS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK])
    (by simp only [f3uS, uaS, ruS, ubS, ucS, udS, m00S, m10S, m20S, KmS, DS, NS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK]) cb1 eb1s
  have hb1_j := hasJP_cast' (hasJP_mul (hasJP_neg hb1s.2) hud_j) eb1.1 eb1.2.1 eb1.2.2
  have ha23_j := hasJP_cast' (hasJP_mul hf1v hm20.2) ea23.1 ea23.2.1 ea23.2.2
  have hb2s := hasJP_xtAdd_stg f0vS (opMul f2vS vcS) hf0v (hasJP_mul hf2v hm20.2)
    (by simp only [f0vS, opEvalF, zero_mul])
    (by simp only [f2vS, vcS, rvS, vbS, m20S, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK]) cb2 eb2s
  have hb2_j := hasJP_neg hb2s.2
  have ha32_j := hasJP_cast' (hasJP_mul hf3w hm22_j) ea32.1 ea32.2.1 ea32.2.2
  have ha33_j := hasJP_cast' (hasJP_mul (hasJP_mul hf2w hm21.2) hm22_j) ea33.1 ea33.2.1 ea33.2.2
  have hb3s := hasJP_xtAdd_stg (opMul f0wS wdS) (opMul f1wS wcS)
    (hasJP_mul hf0w hm22_j) (hasJP_mul hf1w hm21.2)
    (by simp only [f0wS, wdS, m22S, opMul, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [f1wS, wcS, rwS, wbS, wdS, m21S, m22S, KmS, TS, duS, dvS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK]) cb3 eb3s
  have hb3_j := hasJP_neg hb3s.2
  have ht23 := hasJP_xtSub_stg (opMul b2S a33S) (opMul a23S b3S)
    (hasJP_mul hb2_j ha33_j) (hasJP_mul ha23_j hb3_j)
    (by simp only [b2S, b2sS, a33S, f0vS, f2vS, f2wS, vcS, wcS, wdS, rvS, rwS, vbS, wbS,
      m20S, m21S, m22S, KmS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul])
    (by simp only [a23S, b3S, b3sS, f1vS, f0wS, f1wS, vcS, wcS, wdS, rvS, rwS, vbS, wbS,
      m20S, m21S, m22S, KmS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add]) ct23 et23
  have hdets := hasJP_xtAdd_stg (opMul (opMul a11S a23S) a32S) (opMul (opMul a12S a21S) a33S)
    (hasJP_mul (hasJP_mul ha11_j ha23_j) ha32_j) (hasJP_mul (hasJP_mul ha12_j hf3v) ha33_j)
    (by simp only [a11S, a23S, a32S, f0uS, f1vS, f3wS, udS, vcS, wdS, rvS, rwS, vbS, wbS, wcS,
      m20S, m21S, m22S, KmS, DS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [a12S, a21S, a33S, f1uS, f3vS, f2wS, ucS, wcS, wdS, ruS, rvS, rwS, uaS, ubS, udS, vbS, vcS, wbS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK]) cdet edets
  have hdet_j := hasJP_neg hdets.2
  have hx1n := hasJP_xtSub_stg (opMul (opMul (opNeg b1S) a23S) a32S) (opMul a12S t23S)
    (hasJP_mul (hasJP_mul (hasJP_neg hb1_j) ha23_j) ha32_j) (hasJP_mul ha12_j ht23.2)
    (by simp only [b1S, b1sS, a23S, a32S, f2uS, f3uS, f1vS, f3wS, uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS,
      ruS, rvS, rwS, m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK])
    (by simp only [a12S, t23S, b2S, b2sS, b3S, b3sS, a23S, a33S, f1uS, f0vS, f1vS, f2vS, f0wS, f1wS, f2wS,
      uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS, ruS, rvS, rwS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add]) cx1n ex1n
  have hx2n := hasJP_xtSub_stg (opMul a11S t23S) (opMul (opMul b1S a21S) a33S)
    (hasJP_mul ha11_j ht23.2) (hasJP_mul (hasJP_mul hb1_j hf3v) ha33_j)
    (by simp only [a11S, t23S, b2S, b2sS, b3S, b3sS, a23S, a33S, f0uS, f0vS, f1vS, f2vS, f0wS, f1wS, f2wS,
      udS, vbS, vcS, wbS, wcS, wdS, rvS, rwS,
      m20S, m21S, m22S, KmS, DS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [b1S, b1sS, a21S, a33S, f2uS, f3uS, f3vS, f2wS, uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS,
      ruS, rvS, rwS, m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK]) cx2n ex2n
  have hx3a := hasJP_xtAdd_stg x3_1S x3_2S
    (hasJP_mul (hasJP_mul (hasJP_neg ha11_j) hb2_j) ha32_j)
    (hasJP_neg (hasJP_mul (hasJP_mul ha12_j hf3v) hb3_j))
    (by simp only [x3_1S, a11S, b2S, b2sS, a32S, f0uS, f0vS, f2vS, f3wS, udS, vbS, vcS, wbS, wcS, wdS, rvS, rwS,
      m20S, m21S, m22S, KmS, DS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [x3_2S, a12S, a21S, b3S, b3sS, f1uS, f3vS, f0wS, f1wS, uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS,
      ruS, rvS, rwS, m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add]) cx3a ex3a
  have hx3n := hasJP_xtAdd_stg x3aS x3_3S hx3a.2 (hasJP_mul (hasJP_mul hb1_j hf3v) ha32_j)
    (by simp only [x3aS, x3_1S, x3_2S, a11S, a12S, a21S, b2S, b2sS, b3S, b3sS, a32S,
      f0uS, f1uS, f0vS, f2vS, f3vS, f0wS, f1wS, f3wS,
      uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS, ruS, rvS, rwS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [x3_3S, b1S, b1sS, a21S, a32S, f2uS, f3uS, f3vS, f3wS,
      uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS, ruS, rvS, rwS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, kAdd_eq', opMul, opNeg, opDiv, opEvalF, blkOrdK]) cx3b ex3n
  have hx1_j := hasJP_div_of_mul hx1n.2 hdet_j dx1.1 dx1.2.1 dx1.2.2.1 dx1.2.2.2.1 dx1.2.2.2.2
  have hx2_j := hasJP_div_of_mul hx2n.2 hdet_j dx2.1 dx2.2.1 dx2.2.2.1 dx2.2.2.2.1 dx2.2.2.2.2
  have hx3_j := hasJP_div_of_mul hx3n.2 hdet_j dx3.1 dx3.2.1 dx3.2.2.1 dx3.2.2.2.1 dx3.2.2.2.2
  have he1_j := hasJP_inv_of_mul hx1_j ie1.1 ie1.2.1 ie1.2.2.1 ie1.2.2.2.1 ie1.2.2.2.2
  have he2_j := hasJP_inv_of_mul hx2_j ie2.1 ie2.2.1 ie2.2.2.1 ie2.2.2.2.1 ie2.2.2.2.2
  have hf_j  := hasJP_inv_of_mul hx3_j if_.1 if_.2.1 if_.2.2.1 if_.2.2.2.1 if_.2.2.2.2
  have hstepCond : B1StepCondFac md.toFac v₁ v₂ v₃ (ι c₁) (ι c₂) su sv sw :=
    ⟨hdu, hdv, hdw, hm10.1, hm20.1, hm21.1, hN.1, hT.1, hP.1, hE.1,
     hru_pos', hrv_pos', hrw_pos', hb1s.1, hb2s.1, hb3s.1, ht23.1, hdets.1,
     hx1n.1, hx2n.1, hx3a.1, hx3n.1⟩
  have hord := b1_step_ord_arb ι hF₀ hF₁ hF₂ hF₃ hu.1 hv.1 hw.1 md.toFac hstepCond
  have hk_eq : ∀ (a b : ℤ), a + (-b) = a - b := fun _ _ ↦ sub_eq_add_neg _ _ |>.symm
  refine ⟨hord.1,
    ⟨_, ?_, hord.2.1,
      hasJP_cast' (hasJP_mul hm00_j he1_j) eo1a.1 eo1a.2.1 eo1a.2.2,
      hasJP_cast' (hasJP_mul hub_j he2_j) eo1b.1 eo1b.2.1 eo1b.2.2,
      hasJP_cast' (hasJP_mul hm10.2 he1_j) eo1c.1 eo1c.2.1 eo1c.2.2,
      hasJP_cast' (hasJP_mul hud_j he2_j) eo1d.1 eo1d.2.1 eo1d.2.2⟩,
    ⟨_, ?_, hord.2.2.1,
      hasJP_cast' hx1_j eo2a.1 eo2a.2.1 eo2a.2.2,
      hasJP_cast' (hasJP_mul (hasJP_mul hx1_j hvb_j) hf_j) eo2b.1 eo2b.2.1 eo2b.2.2,
      hasJP_cast' hm20.2 eo2c.1 eo2c.2.1 eo2c.2.2,
      hasJP_cast' hf_j eo2d.1 eo2d.2.1 eo2d.2.2⟩,
    ⟨_, ?_, hord.2.2.2,
      hasJP_cast' hx2_j eo3a.1 eo3a.2.1 eo3a.2.2,
      hasJP_cast' (hasJP_mul hx2_j hwb_j) eo3b.1 eo3b.2.1 eo3b.2.2,
      hasJP_cast' (hasJP_mul hx3_j hm21.2) eo3c.1 eo3c.2.1 eo3c.2.2,
      hasJP_cast' (hasJP_mul hx3_j hm22_j) eo3d.1 eo3d.2.1 eo3d.2.2⟩⟩
  · cases ko1
    simp only [blkOrdK, b1StepSpecFac, opMul, opInv, opDiv, opNeg, opEvalF, B1StepModesXT.toFac,
      kAdd_eq', hk_eq, zero_mul, zero_add] at hko1a hko1b hko1c hko1d ⊢
    congr 1
  · cases ko2
    simp only [blkOrdK, b1StepSpecFac, opMul, opInv, opDiv, opNeg, opEvalF, B1StepModesXT.toFac,
      kAdd_eq', hk_eq, zero_mul, zero_add] at hko2a hko2b hko2c hko2d ⊢
    congr 1
  · cases ko3
    simp only [blkOrdK, b1StepSpecFac, opMul, opInv, opDiv, opNeg, opEvalF, B1StepModesXT.toFac,
      kAdd_eq', hk_eq, zero_mul, zero_add] at hko3a hko3b hko3c hko3d ⊢
    congr 1

/-! ### `PGL₂` Non-Proportionality Helpers for `BlkHasOrdJetK` -/

theorem pgl2_of_ord_neK {L R : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {kL kR : BlkOrdK} {jL jR : BlkJet K}
    (hL : BlkHasOrdJetK L kL jL) (hR : BlkHasOrdJetK R kR jR)
    (r c : Fin 2)
    (hne : match r, c with
      | 0, 0 => False
      | 0, 1 => kR.b + kL.a ≠ kR.a + kL.b
      | 1, 0 => kR.c + kL.a ≠ kR.a + kL.c
      | 1, 1 => kR.d + kL.a ≠ kR.a + kL.d) :
    R r c * L 0 0 ≠ R 0 0 * L r c := by
  obtain ⟨sL, hsL, hoL⟩ := hL
  obtain ⟨sR, hsR, hoR⟩ := hR
  subst hsL hsR
  exact pgl2_of_ord_ne hoL.1 hoR.1 r c (by fin_cases r <;> fin_cases c <;> simp_all [blkOrdK])

theorem pgl2_of_jet_neK {L R : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {kL kR : BlkOrdK} {jL jR : BlkJet K}
    (hL : BlkHasOrdJetK L kL jL) (hR : BlkHasOrdJetK R kR jR)
    (r c : Fin 2) (tm : TSumMode)
    (hk : match r, c with
      | 0, 0 => True
      | 0, 1 => kR.b + kL.a = kR.a + kL.b
      | 1, 0 => kR.c + kL.a = kR.a + kL.c
      | 1, 1 => kR.d + kL.a = kR.a + kL.d)
    (hT : match r, c with
      | 0, 0 => False
      | 0, 1 => TSumCondQ tm (jpMul jR.b jL.a) (jpNeg (jpMul jR.a jL.b))
      | 1, 0 => TSumCondQ tm (jpMul jR.c jL.a) (jpNeg (jpMul jR.a jL.c))
      | 1, 1 => TSumCondQ tm (jpMul jR.d jL.a) (jpNeg (jpMul jR.a jL.d))) :
    R r c * L 0 0 ≠ R 0 0 * L r c := by
  obtain ⟨sL, hsL, hoL⟩ := hL
  obtain ⟨sR, hsR, hoR⟩ := hR
  subst hsL hsR
  exact pgl2_of_jet_ne hoL hoR r c tm
    (by fin_cases r <;> fin_cases c <;> first | rfl | exact hk)
    (by fin_cases r <;> fin_cases c <;> first | exact False.elim hT | exact tSumCond_of_Q hT)

/-! ### Fast `zchoose` Unfolding Lemmas & Chamber Helper -/

theorem zchoose_zero (v : ℤ) : zchoose (L := K) v 0 = 1 := rfl

theorem zchoose_one (v : ℤ) : zchoose (L := K) v 1 = (v : K) := by
  simp [zchoose]

theorem zchoose_two (v : ℤ) : zchoose (L := K) v 2 = (v : K) * ((v : K) - 1) / 2 := by
  simp [zchoose]

theorem zchoose_three [CharZero K] (v : ℤ) :
    zchoose (L := K) v 3 = (v : K) * ((v : K) - 1) * ((v : K) - 2) / 6 := by
  simp [zchoose]; field_simp; ring

theorem zchoose_four [CharZero K] (v : ℤ) :
    zchoose (L := K) v 4 = (v : K) * ((v : K) - 1) * ((v : K) - 2) * ((v : K) - 3) / 24 := by
  simp [zchoose]; field_simp; ring

theorem zchoose_five [CharZero K] (v : ℤ) :
    zchoose (L := K) v 5 =
      (v : K) * ((v : K) - 1) * ((v : K) - 2) * ((v : K) - 3) * ((v : K) - 4) / 120 := by
  simp [zchoose]; field_simp; ring

theorem zchoose_six [CharZero K] (v : ℤ) :
    zchoose (L := K) v 6 =
      (v : K) * ((v : K) - 1) * ((v : K) - 2) * ((v : K) - 3) * ((v : K) - 4) * ((v : K) - 5) / 720 := by
  simp [zchoose]; field_simp; ring

theorem zchoose_seven [CharZero K] (v : ℤ) :
    zchoose (L := K) v 7 =
      (v : K) * ((v : K) - 1) * ((v : K) - 2) * ((v : K) - 3) * ((v : K) - 4) * ((v : K) - 5) *
        ((v : K) - 6) / 5040 := by
  simp [zchoose]; field_simp; ring

theorem zchoose_eight [CharZero K] (v : ℤ) :
    zchoose (L := K) v 8 =
      (v : K) * ((v : K) - 1) * ((v : K) - 2) * ((v : K) - 3) * ((v : K) - 4) * ((v : K) - 5) *
        ((v : K) - 6) * ((v : K) - 7) / 40320 := by
  simp [zchoose]; field_simp; ring

/-- Normalized witness conclusion consumed directly by `transport_b1_arb`. -/
abbrev B1NormGoal (G₀ G₁ G₂ G₃ : RatFunc K) : Prop :=
  let ι := RatFunc.C.comp (RingHom.id K)
  let R := localMapB1 ι G₀ G₁ G₂ G₃
  ∃ stG : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
    (∀ i, OnB1 ι G₀ G₁ G₂ G₃ (stG i) ∧ crossRatio (stG i) ≠ 0) ∧
    PathsDomain R (B1DomainNZ G₀ G₁ G₂ G₃) stG ∧
    ∃ (slot : Fin 6) (r c : Fin 2),
      rightPath R stG slot r c * leftPath R stG slot 0 0 ≠
      rightPath R stG slot 0 0 * leftPath R stG slot r c

/-- Package an 8-step `BlkHasOrdJetK` witness over `RatFunc (RatFunc K)` directly into
`B1NormGoal F₀ F₁ F₂ F₃` via `pathsDomain_b1_of_stepsL` and `specialize_ratFunc_ratFunc`. -/
theorem finish_xt_chamber [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K}
    {M0 M1 M2 M3 M4 M5 : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    (hOn0 : OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ M0 ∧ crossRatio M0 ≠ 0)
    (hOn1 : OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ M1 ∧ crossRatio M1 ≠ 0)
    (hOn2 : OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ M2 ∧ crossRatio M2 ≠ 0)
    (hOn3 : OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ M3 ∧ crossRatio M3 ≠ 0)
    (hOn4 : OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ M4 ∧ crossRatio M4 ≠ 0)
    (hOn5 : OnB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ M5 ∧ crossRatio M5 ≠ 0)
    (hL0 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ (M0, M1, M2))
    (hL1 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M0, M1, M2)).1, M3, M4))
    (hL2 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M0, M1, M2)).2.1,
       (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
         ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M0, M1, M2)).1, M3, M4)).2.1, M5))
    (hL3 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M0, M1, M2)).2.2,
       (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
         ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M0, M1, M2)).1, M3, M4)).2.2,
       (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
         ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M0, M1, M2)).2.1,
          (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
            ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M0, M1, M2)).1, M3, M4)).2.1, M5)).2.2))
    (hR0 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃ (M2, M4, M5))
    (hR1 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      (M1, M3, (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M2, M4, M5)).2.2))
    (hR2 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      (M0,
       (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
         (M1, M3, (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M2, M4, M5)).2.2)).2.1,
       (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M2, M4, M5)).2.1))
    (hR3 : B1DomainNZL (RatFunc.C.comp (RingHom.id K)) F₀ F₁ F₂ F₃
      ((localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
         (M0,
          (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
            (M1, M3, (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M2, M4, M5)).2.2)).2.1,
          (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M2, M4, M5)).2.1)).1,
       (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃
         (M1, M3, (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M2, M4, M5)).2.2)).1,
       (localMapB1 (RatFunc.C.comp (RatFunc.C.comp (RingHom.id K))) F₀ F₁ F₂ F₃ (M2, M4, M5)).1))
    (slot : Fin 6) (r c : Fin 2)
    (hPGL : let ι := RatFunc.C.comp (RingHom.id K)
      let R := localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃
      let st : State (Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))) := ![M0, M1, M2, M3, M4, M5]
      rightPath R st slot r c * leftPath R st slot 0 0 ≠
      rightPath R st slot 0 0 * leftPath R st slot r c) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set st : State (Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))) := ![M0, M1, M2, M3, M4, M5]
  have hOn : ∀ i, OnB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ (st i) ∧ crossRatio (st i) ≠ 0 := by
    intro i
    fin_cases i
    · exact hOn0
    · exact hOn1
    · exact hOn2
    · exact hOn3
    · exact hOn4
    · exact hOn5
  have hdom : PathsDomain (localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃)
      (B1DomainNZL ι F₀ F₁ F₂ F₃) st :=
    pathsDomain_b1_of_stepsL ι hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3
  exact specialize_ratFunc_ratFunc st hOn hdom slot r c hPGL

/-- A polynomial with a nonzero coefficient is nonzero (exported for chamber scripts). -/
theorem poly_ne_zero_of_coeff {K : Type*} [Semiring K] {p : Polynomial K} (n : ℕ)
    (h : p.coeff n ≠ 0) : p ≠ 0 :=
  fun h0 ↦ h (by rw [h0, Polynomial.coeff_zero])

end StagedOps

end IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
