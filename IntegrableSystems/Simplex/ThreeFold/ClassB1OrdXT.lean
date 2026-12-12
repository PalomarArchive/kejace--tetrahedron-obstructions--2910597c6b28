module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Jet

/-!
# Two-Scale `OrdX + TJet` Step Engine (`ClassB1OrdXT`)

Pairs the outer-variable `X` leading-order valuation (`BlkHasOrd` over `RatFunc (RatFunc K)`)
with exact truncated inner-variable `T` Laurent jets (`HasJet` over `RatFunc K`).

Every `OrdX + TJet` step requires **ONLY**:
1. Pure linear integer inequalities in `(v₁, v₂, v₃)` for the outer `X`-orders (discharged by `omega`),
2. Finite-precision `T`-jet nonvanishing checks in `K`,
3. Zero higher-order Taylor perturbations from `F₀, F₁, F₂, F₃` (100% killed by `hasOrdVal_eval_ratFunc`
   in the outer `X`-variable!).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT

open Matrix Polynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet

universe u

section JetPairOps

variable {K : Type u} [Field K]

/-- Truncated `T`-jet datum `(p, tv, cs)` standing for `T^tv * (polyOfList cs + O(T^p))`. -/
@[ext]
structure JetPair (K : Type u) where
  p  : ℕ
  tv : ℤ
  cs : List K

/-- `f : RatFunc K` realizes `j : JetPair K`. -/
def HasJP (f : RatFunc K) (j : JetPair K) : Prop :=
  HasJet j.p f j.tv j.cs

theorem hasJP_cast {f : RatFunc K} {j j' : JetPair K} (h : HasJP f j)
    (hp : j'.p ≤ j.p) (htv : j.tv = j'.tv)
    (hcs : ∀ i < j'.p, listCoeff j.cs i = listCoeff j'.cs i) : HasJP f j' := by
  have hw : HasJet j'.p f j'.tv j.cs := htv ▸ hasJet_weaken hp h
  refine hasJet_of_mod hw ?_
  have htake : polyOfList (j.cs.take j'.p) = polyOfList (j'.cs.take j'.p) := by
    ext n
    rw [polyOfList_coeff, polyOfList_coeff]
    by_cases hn : n < j'.p
    · simp only [listCoeff, List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte]
      simpa [listCoeff, List.getD_eq_getElem?_getD] using hcs n hn
    · simp only [listCoeff, List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte]
  refine ⟨polyOfList (j.cs.drop j'.p) - polyOfList (j'.cs.drop j'.p), ?_⟩
  have h1 := polyOfList_take_add_drop j'.p j.cs
  have h2 := polyOfList_take_add_drop j'.p j'.cs
  rw [h1, h2, htake]
  ring

theorem hasJet_drop_n {p d : ℕ} {f : RatFunc K} {k : ℤ} {a : List K}
    (h : HasJet p f k a) (hd : d ≤ p) (hz : ∀ i < d, listCoeff a i = 0) :
    HasJet (p - d) f (k + (d : ℤ)) (a.drop d) := by
  induction d generalizing p k a with
  | zero => simpa using h
  | succ d ih =>
    have hp1 : 1 ≤ p := by omega
    have ha0 : listCoeff a 0 = 0 := hz 0 (Nat.succ_pos d)
    have hcons : ∃ rest : List K, a.drop 1 = rest ∧
        HasJet (p - 1) f (k + 1) rest := by
      cases a with
      | nil =>
        refine ⟨[], rfl, ?_⟩
        have h0 : HasJet ((p - 1) + 1) f k (0 :: []) := by
          have hpEq : (p - 1) + 1 = p := by omega
          rw [hpEq]
          exact hasJet_of_mod h ⟨0, by simp [polyOfList]⟩
        exact hasJet_drop h0
      | cons c cs =>
        have hc0 : c = 0 := by simpa [listCoeff] using ha0
        subst hc0
        refine ⟨cs, rfl, ?_⟩
        have hpEq : (p - 1) + 1 = p := by omega
        exact hasJet_drop (hpEq.symm ▸ h)
    obtain ⟨rest, hrest, h1⟩ := hcons
    have hih := ih h1 (by omega) fun i hi ↦ by
      have hi1 := hz (i + 1) (by omega)
      cases a with
      | nil => simp [hrest.symm, listCoeff]
      | cons c cs => simpa [hrest.symm, listCoeff] using hi1
    have hsub : p - 1 - d = p - (d + 1) := by omega
    have hadd : k + 1 + (d : ℤ) = k + ((d + 1 : ℕ) : ℤ) := by omega
    have hdrop : (a.drop 1).drop d = a.drop (d + 1) := by
      rw [List.drop_drop]; congr 1; omega
    rwa [hsub, hadd, ← hrest, hdrop] at hih

def jpOne (p : ℕ) : JetPair K := ⟨p, 0, [1]⟩
def jpNeg (x : JetPair K) : JetPair K := ⟨x.p, x.tv, listNeg x.cs⟩
def jpMul (x y : JetPair K) : JetPair K :=
  let p := min x.p y.p
  ⟨p, x.tv + y.tv, listMulTrunc p x.cs y.cs⟩
def jpInv (x : JetPair K) : JetPair K := ⟨x.p, -x.tv, listInv x.cs x.p⟩
def jpDiv (x y : JetPair K) : JetPair K := jpMul x (jpInv y)
def jpEvalF (v : ℤ) (c : K) (r : JetPair K) : JetPair K :=
  ⟨r.p, 0, listScale c (listZpow r.p v r.cs)⟩

/-- Binary `T`-jet sum mode: left dominates (`TL`), right dominates (`TR`), or equal `T`-orders
with `drop` leading coefficients cancelling (`TE drop`). -/
inductive TSumMode where
  | TL
  | TR
  | TE (drop : ℕ)
deriving DecidableEq

def jpAdd (tm : TSumMode) (x y : JetPair K) : JetPair K :=
  match tm with
  | .TL =>
    let d := (y.tv - x.tv).toNat
    let p := min x.p (y.p + d)
    ⟨p, x.tv, (listAdd x.cs (listShift d y.cs)).take p⟩
  | .TR =>
    let d := (x.tv - y.tv).toNat
    let p := min (x.p + d) y.p
    ⟨p, y.tv, (listAdd (listShift d x.cs) y.cs).take p⟩
  | .TE drop =>
    let p := min x.p y.p
    ⟨p - drop, x.tv + (drop : ℤ), ((listAdd x.cs y.cs).take p).drop drop⟩

def TSumCond (tm : TSumMode) (x y : JetPair K) : Prop :=
  match tm with
  | .TL => x.tv < y.tv ∧ 1 ≤ min x.p (y.p + (y.tv - x.tv).toNat) ∧ listCoeff x.cs 0 ≠ 0
  | .TR => y.tv < x.tv ∧ 1 ≤ min (x.p + (x.tv - y.tv).toNat) y.p ∧ listCoeff y.cs 0 ≠ 0
  | .TE drop =>
    x.tv = y.tv ∧ drop + 1 ≤ min x.p y.p ∧
    (∀ i < drop, listCoeff (listAdd x.cs y.cs) i = 0) ∧
    listCoeff (listAdd x.cs y.cs) drop ≠ 0

theorem listCoeff_take {a : List K} {p n : ℕ} (hn : n < p) :
    listCoeff (a.take p) n = listCoeff a n := by
  simp [listCoeff, List.getD_eq_getElem?_getD, hn]

theorem listCoeff_drop {a : List K} {d n : ℕ} :
    listCoeff (a.drop d) n = listCoeff a (d + n) := by
  simp [listCoeff, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem listCoeff_add_zero {a b : List K} :
    listCoeff (listAdd a b) 0 = listCoeff a 0 + listCoeff b 0 := by
  cases a <;> cases b <;> simp [listAdd, listCoeff]

theorem listCoeff_shift_zero {d : ℕ} (hd : 0 < d) (a : List K) :
    listCoeff (listShift d a) 0 = 0 := by
  cases d with
  | zero => omega
  | succ d => simp [listShift, listCoeff]

theorem hasJP_one (p : ℕ) : HasJP (1 : RatFunc K) (jpOne p) := hasJet_one p

theorem hasJP_neg {f : RatFunc K} {x : JetPair K} (h : HasJP f x) : HasJP (-f) (jpNeg x) :=
  hasJet_neg h

theorem hasJP_mul {f g : RatFunc K} {x y : JetPair K} (hf : HasJP f x) (hg : HasJP g y) :
    HasJP (f * g) (jpMul x y) :=
  hasJet_mul (hasJet_weaken (Nat.min_le_left _ _) hf) (hasJet_weaken (Nat.min_le_right _ _) hg)

theorem hasJP_inv {f : RatFunc K} {x : JetPair K} (hf : HasJP f x)
    (hp : 1 ≤ x.p) (hx0 : listCoeff x.cs 0 ≠ 0) : HasJP f⁻¹ (jpInv x) :=
  hasJet_inv hp hf hx0

theorem hasJP_div {f g : RatFunc K} {x y : JetPair K} (hf : HasJP f x) (hg : HasJP g y)
    (hp : 1 ≤ y.p) (hy0 : listCoeff y.cs 0 ≠ 0) : HasJP (f / g) (jpDiv x y) := by
  rw [div_eq_mul_inv]
  exact hasJP_mul hf (hasJP_inv hg hp hy0)

theorem hasJP_evalF [CharZero K] {r : RatFunc K} {x : JetPair K} (hr : HasJP r x)
    (hp : 1 ≤ x.p) (htv : x.tv = 0) (hr1 : ∃ rest, x.cs = 1 :: rest)
    (v : ℤ) (c : K) : HasJP (RatFunc.C c * r ^ v) (jpEvalF v c x) := by
  obtain ⟨rest, hcs⟩ := hr1
  have hr' : HasJet x.p r 0 (1 :: rest) := by
    change HasJet x.p r x.tv x.cs at hr
    rwa [htv, hcs] at hr
  have hzp := hasJet_zpow_one hp hr' v
  have hC := hasJet_C x.p c
  have hmul := hasJet_mul hC hzp
  simp only [zero_add] at hmul
  change HasJet x.p (RatFunc.C c * r ^ v) 0 (listScale c (listZpow x.p v x.cs))
  rw [hcs]
  refine hasJet_of_mod hmul ?_
  obtain ⟨qm, hqm⟩ := polyOfList_mulTrunc_mod x.p [c] (listZpow x.p v (1 :: rest))
  refine ⟨-qm, ?_⟩
  rw [polyOfList_scale]
  have h1 : polyOfList [c] * polyOfList (listZpow x.p v (1 :: rest)) =
      Polynomial.C c * polyOfList (listZpow x.p v (1 :: rest)) := by rw [polyOfList_singleton]
  linear_combination h1 - hqm

theorem hasJP_add {f g : RatFunc K} {x y : JetPair K} {tm : TSumMode}
    (hf : HasJP f x) (hg : HasJP g y) (hC : TSumCond tm x y) :
    HasJP (f + g) (jpAdd tm x y) ∧ f + g ≠ 0 := by
  cases tm with
  | TL =>
    obtain ⟨hlt, hp1, hx0⟩ := hC
    have hadd := hasJet_trunc (hasJet_add_le hf hg (le_of_lt hlt))
    refine ⟨hadd, ?_⟩
    apply hasJet_ne_zero hp1 hadd
    have hd_pos : 0 < (y.tv - x.tv).toNat := by omega
    rw [listCoeff_take hp1, listCoeff_add_zero, listCoeff_shift_zero hd_pos, add_zero]
    exact hx0
  | TR =>
    obtain ⟨hlt, hp1, hy0⟩ := hC
    have hadd := hasJet_trunc (hasJet_add_ge hf hg (le_of_lt hlt))
    refine ⟨hadd, ?_⟩
    apply hasJet_ne_zero hp1 hadd
    have hd_pos : 0 < (x.tv - y.tv).toNat := by omega
    rw [listCoeff_take hp1, listCoeff_add_zero, listCoeff_shift_zero hd_pos, zero_add]
    exact hy0
  | TE drop =>
    obtain ⟨heq, hp1, hzs, hnz⟩ := hC
    set p := min x.p y.p
    have hf' := hasJet_weaken (Nat.min_le_left x.p y.p) hf
    have hg' : HasJet p g x.tv y.cs := heq ▸ hasJet_weaken (Nat.min_le_right x.p y.p) hg
    have hadd := hasJet_trunc (hasJet_add_same hf' hg')
    have hdrop := hasJet_drop_n hadd (d := drop) (by omega) fun i hi ↦ by
      rw [listCoeff_take (by omega)]
      exact hzs i hi
    refine ⟨hdrop, ?_⟩
    apply hasJet_ne_zero (by omega) hdrop
    rw [listCoeff_drop, add_zero, listCoeff_take (by omega)]
    exact hnz

theorem hasJP_sub {f g : RatFunc K} {x y : JetPair K} {tm : TSumMode}
    (hf : HasJP f x) (hg : HasJP g y) (hC : TSumCond tm x (jpNeg y)) :
    HasJP (f - g) (jpAdd tm x (jpNeg y)) ∧ f - g ≠ 0 := by
  rw [sub_eq_add_neg]
  exact hasJP_add hf (hasJP_neg hg) hC

/-! ### Combined Two-Scale `OrdX + TJet` Mode & Step Engine -/

/-- Combined `(X, T)` sum mode: `X`-left (`XL`), `X`-right (`XR`), or equal `X`-orders with
`T`-mode `tm` (`XE tm`). -/
inductive XTMode where
  | XL
  | XR
  | XE (tm : TSumMode)
deriving DecidableEq

def xtToX : XTMode → SumMode
  | .XL => .L
  | .XR => .R
  | .XE _ => .E

def xtAddJ (m : XTMode) (jx jy : JetPair K) : JetPair K :=
  match m with
  | .XL => jx
  | .XR => jy
  | .XE tm => jpAdd tm jx jy

def XTCond (m : XTMode) (kx ky : ℤ) (jx jy : JetPair K) : Prop :=
  match m with
  | .XL => kx < ky
  | .XR => ky < kx
  | .XE tm => kx = ky ∧ TSumCond tm jx jy

private theorem hasJP_xtAdd {x y : OrdPair (RatFunc K)} {jx jy : JetPair K} {m : XTMode}
    (hx : HasJP x.c jx) (hy : HasJP y.c jy) (hC : XTCond m x.k y.k jx jy) :
    SumCond (xtToX m) x y ∧ HasJP (opAdd (xtToX m) x y).c (xtAddJ m jx jy) := by
  cases m with
  | XL => exact ⟨hC, hx⟩
  | XR => exact ⟨hC, hy⟩
  | XE tm =>
    obtain ⟨hk, htm⟩ := hC
    obtain ⟨hjp, hne⟩ := hasJP_add hx hy htm
    exact ⟨⟨hk, hne⟩, hjp⟩

private theorem hasJP_xtSub {x y : OrdPair (RatFunc K)} {jx jy : JetPair K} {m : XTMode}
    (hx : HasJP x.c jx) (hy : HasJP y.c jy) (hC : XTCond m x.k y.k jx (jpNeg jy)) :
    SumCond (xtToX m) x (opNeg y) ∧ HasJP (opAdd (xtToX m) x (opNeg y)).c (xtAddJ m jx (jpNeg jy)) :=
  hasJP_xtAdd hx (hasJP_neg hy) hC

private theorem kAdd_eq (m : XTMode) (x y : OrdPair (RatFunc K)) :
    (match m with | .XL => x.k | .XR => y.k | .XE _ => x.k) = (opAdd (xtToX m) x y).k := by
  cases m <;> rfl

private theorem hasJP_xtAdd' (x y : OrdPair (RatFunc K)) {jx jy : JetPair K} {m : XTMode}
    {kx ky : ℤ} (hx : HasJP x.c jx) (hy : HasJP y.c jy)
    (hkx : kx = x.k) (hky : ky = y.k) (hC : XTCond m kx ky jx jy) :
    SumCond (xtToX m) x y ∧ HasJP (opAdd (xtToX m) x y).c (xtAddJ m jx jy) :=
  hasJP_xtAdd hx hy (hkx ▸ hky ▸ hC)

private theorem hasJP_xtSub' (x y : OrdPair (RatFunc K)) {jx jy : JetPair K} {m : XTMode}
    {kx ky : ℤ} (hx : HasJP x.c jx) (hy : HasJP y.c jy)
    (hkx : kx = x.k) (hky : ky = y.k) (hC : XTCond m kx ky jx (jpNeg jy)) :
    SumCond (xtToX m) x (opNeg y) ∧ HasJP (opAdd (xtToX m) x (opNeg y)).c (xtAddJ m jx (jpNeg jy)) :=
  hasJP_xtSub hx hy (hkx ▸ hky ▸ hC)

/-- `T`-jet specification of a `2 × 2` block's 4 leading `X`-coefficients. -/
structure BlkJet (K : Type u) where
  a : JetPair K
  b : JetPair K
  c : JetPair K
  d : JetPair K

/-- `X`-order-only specification of a `2 × 2` block (just 4 integers!). -/
structure BlkOrdK where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def blkOrdK {L : Type u} (s : BlkSpec L) : BlkOrdK := ⟨s.a.k, s.b.k, s.c.k, s.d.k⟩

/-- Combined `OrdX + TJet` realization of a `2 × 2` block over `RatFunc (RatFunc K)`. -/
def BlkHasOrdJet (M : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K)))
    (s : BlkSpec (RatFunc K)) (j : BlkJet K) : Prop :=
  BlkHasOrd M s ∧
  HasJP s.a.c j.a ∧ HasJP s.b.c j.b ∧ HasJP s.c.c j.c ∧ HasJP s.d.c j.d

theorem blkHasOrdJet_cast {M : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {s : BlkSpec (RatFunc K)} {j j' : BlkJet K}
    (h : BlkHasOrdJet M s j)
    (ha : j'.a.p ≤ j.a.p ∧ j.a.tv = j'.a.tv ∧ ∀ i < j'.a.p, listCoeff j.a.cs i = listCoeff j'.a.cs i)
    (hb : j'.b.p ≤ j.b.p ∧ j.b.tv = j'.b.tv ∧ ∀ i < j'.b.p, listCoeff j.b.cs i = listCoeff j'.b.cs i)
    (hc : j'.c.p ≤ j.c.p ∧ j.c.tv = j'.c.tv ∧ ∀ i < j'.c.p, listCoeff j.c.cs i = listCoeff j'.c.cs i)
    (hd : j'.d.p ≤ j.d.p ∧ j.d.tv = j'.d.tv ∧ ∀ i < j'.d.p, listCoeff j.d.cs i = listCoeff j'.d.cs i) :
    BlkHasOrdJet M s j' :=
  ⟨h.1, hasJP_cast h.2.1 ha.1 ha.2.1 ha.2.2, hasJP_cast h.2.2.1 hb.1 hb.2.1 hb.2.2,
    hasJP_cast h.2.2.2.1 hc.1 hc.2.1 hc.2.2, hasJP_cast h.2.2.2.2 hd.1 hd.2.1 hd.2.2⟩

/-- The 16 combined `(X, T)` sum modes for one factored `solveB1` step. -/
structure B1StepModesXT where
  m10 : XTMode
  m20 : XTMode
  m21 : XTMode
  N   : XTMode
  T   : XTMode
  P   : XTMode
  E   : XTMode
  b1  : XTMode
  b2  : XTMode
  b3  : XTMode
  t23 : XTMode
  det : XTMode
  x1n : XTMode
  x2n : XTMode
  x3a : XTMode
  x3b : XTMode

def B1StepModesXT.toFac (m : B1StepModesXT) : B1StepModesFac :=
  ⟨xtToX m.m10, xtToX m.m20, xtToX m.m21, xtToX m.N, xtToX m.T, xtToX m.P, xtToX m.E,
   xtToX m.b1, xtToX m.b2, xtToX m.b3, xtToX m.t23, xtToX m.det, xtToX m.x1n, xtToX m.x2n,
   xtToX m.x3a, xtToX m.x3b⟩

/-- Pure `T`-jet mirror of `b1StepSpecFac`: computes the 3 output `BlkJet K`s! -/
def b1StepJetSpec (md : B1StepModesXT) (v₁ v₂ v₃ : ℤ) (c₁ c₂ : K)
    (ju jv jw : BlkJet K) : BlkJet K × BlkJet K × BlkJet K :=
  let du  := jpMul ju.a ju.d
  let dv  := jpMul jv.a jv.d
  let dw  := jpMul jw.a jw.d
  let m00 := jpMul jv.a ju.a
  let m10 := xtAddJ md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)
  let m20 := xtAddJ md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)
  let m21 := xtAddJ md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)
  let m22 := jpMul jw.d jv.d
  let Km  := jpMul (jpMul jv.a jw.a) du
  let D   := jpMul (jpMul jv.d ju.d) dw
  let N   := xtAddJ md.N (jpMul (jpMul ju.b jw.d) dv) (jpNeg (jpMul (jpMul jv.b jw.c) ju.d))
  let T   := xtAddJ md.T (jpMul (jpMul ju.a jw.b) dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.c))
  let P   := xtAddJ md.P (jpMul (jpMul ju.b jw.b) dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.d))
  let E   := xtAddJ md.E (jpMul (jpMul du dv) dw) (jpNeg (jpMul m20 P))
  let ua  := m00; let ub := jpDiv (jpMul Km N) E; let uc := m10; let ud := jpDiv (jpMul Km D) E
  let vb  := jpDiv (jpNeg P) E; let vc := m20
  let wb  := jpDiv T Km; let wc := m21; let wd := m22
  let ru  := jpDiv (jpMul ub uc) (jpMul ua ud)
  let rv  := jpMul vb vc
  let rw  := jpDiv (jpMul wb wc) wd
  let f0u := jpEvalF 0 1 ru; let f1u := jpEvalF v₁ c₁ ru; let f2u := jpEvalF v₂ c₂ ru; let f3u := jpEvalF v₃ 1 ru
  let f0v := jpEvalF 0 1 rv; let f1v := jpEvalF v₁ c₁ rv; let f2v := jpEvalF v₂ c₂ rv; let f3v := jpEvalF v₃ 1 rv
  let f0w := jpEvalF 0 1 rw; let f1w := jpEvalF v₁ c₁ rw; let f2w := jpEvalF v₂ c₂ rw; let f3w := jpEvalF v₃ 1 rw
  let a11 := jpMul f0u ud
  let a12 := jpMul f1u uc
  let b1  := jpMul (jpNeg (xtAddJ md.b1 (jpMul f2u uc) (jpMul f3u ua))) ud
  let a21 := f3v
  let a23 := jpMul f1v vc
  let b2  := jpNeg (xtAddJ md.b2 f0v (jpMul f2v vc))
  let a32 := jpMul f3w wd
  let a33 := jpMul (jpMul f2w wc) wd
  let b3  := jpNeg (xtAddJ md.b3 (jpMul f0w wd) (jpMul f1w wc))
  let t23 := xtAddJ md.t23 (jpMul b2 a33) (jpNeg (jpMul a23 b3))
  let det := jpNeg (xtAddJ md.det (jpMul (jpMul a11 a23) a32) (jpMul (jpMul a12 a21) a33))
  let x1n := xtAddJ md.x1n (jpMul (jpMul (jpNeg b1) a23) a32) (jpNeg (jpMul a12 t23))
  let x2n := xtAddJ md.x2n (jpMul a11 t23) (jpNeg (jpMul (jpMul b1 a21) a33))
  let x3_1 := jpMul (jpMul (jpNeg a11) b2) a32
  let x3_2 := jpNeg (jpMul (jpMul a12 a21) b3)
  let x3_3 := jpMul (jpMul b1 a21) a32
  let x3a := xtAddJ md.x3a x3_1 x3_2
  let x3n := xtAddJ md.x3b x3a x3_3
  let x1  := jpDiv x1n det; let x2 := jpDiv x2n det; let x3 := jpDiv x3n det
  let e1  := jpInv x1; let e2 := jpInv x2; let f := jpInv x3
  (⟨jpMul ua e1, jpMul ub e2, jpMul uc e1, jpMul ud e2⟩,
   ⟨x1, jpMul (jpMul x1 vb) f, vc, f⟩,
   ⟨x2, jpMul x2 wb, jpMul x3 wc, jpMul x3 wd⟩)

/-- Exact side conditions for one two-scale `OrdX + TJet` step. -/
def B1StepCondXT (md : B1StepModesXT) (v₁ v₂ v₃ : ℤ) (c₁ c₂ : K)
    (ku kv kw : BlkOrdK) (ju jv jw : BlkJet K) : Prop :=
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
  let kx3_1 := ka11 + kb2 + ka32; let kx3_2 := ka12 + ka21 + kb3; let kx3_3 := kb1 + ka21 + ka32
  let kx3a := kAdd md.x3a kx3_1 kx3_2
  let du  := jpMul ju.a ju.d; let dv := jpMul jv.a jv.d; let dw := jpMul jw.a jw.d
  let m00 := jpMul jv.a ju.a
  let m10 := xtAddJ md.m10 (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a)
  let m20 := xtAddJ md.m20 (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a)
  let m21 := xtAddJ md.m21 (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b)
  let m22 := jpMul jw.d jv.d
  let Km  := jpMul (jpMul jv.a jw.a) du
  let D   := jpMul (jpMul jv.d ju.d) dw
  let N   := xtAddJ md.N (jpMul (jpMul ju.b jw.d) dv) (jpNeg (jpMul (jpMul jv.b jw.c) ju.d))
  let T   := xtAddJ md.T (jpMul (jpMul ju.a jw.b) dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.c))
  let P   := xtAddJ md.P (jpMul (jpMul ju.b jw.b) dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.d))
  let E   := xtAddJ md.E (jpMul (jpMul du dv) dw) (jpNeg (jpMul m20 P))
  let ua  := m00; let ub := jpDiv (jpMul Km N) E; let uc := m10; let ud := jpDiv (jpMul Km D) E
  let vb  := jpDiv (jpNeg P) E; let vc := m20
  let wb  := jpDiv T Km; let wc := m21; let wd := m22
  let ru  := jpDiv (jpMul ub uc) (jpMul ua ud)
  let rv  := jpMul vb vc
  let rw  := jpDiv (jpMul wb wc) wd
  let f0u := jpEvalF 0 1 ru; let f1u := jpEvalF v₁ c₁ ru; let f2u := jpEvalF v₂ c₂ ru; let f3u := jpEvalF v₃ 1 ru
  let f0v := jpEvalF 0 1 rv; let f1v := jpEvalF v₁ c₁ rv; let f2v := jpEvalF v₂ c₂ rv; let f3v := jpEvalF v₃ 1 rv
  let f0w := jpEvalF 0 1 rw; let f1w := jpEvalF v₁ c₁ rw; let f2w := jpEvalF v₂ c₂ rw; let f3w := jpEvalF v₃ 1 rw
  let a11 := jpMul f0u ud; let a12 := jpMul f1u uc
  let b1  := jpMul (jpNeg (xtAddJ md.b1 (jpMul f2u uc) (jpMul f3u ua))) ud
  let a21 := f3v; let a23 := jpMul f1v vc
  let b2  := jpNeg (xtAddJ md.b2 f0v (jpMul f2v vc))
  let a32 := jpMul f3w wd; let a33 := jpMul (jpMul f2w wc) wd
  let b3  := jpNeg (xtAddJ md.b3 (jpMul f0w wd) (jpMul f1w wc))
  let t23 := xtAddJ md.t23 (jpMul b2 a33) (jpNeg (jpMul a23 b3))
  let det := jpNeg (xtAddJ md.det (jpMul (jpMul a11 a23) a32) (jpMul (jpMul a12 a21) a33))
  let x1n := xtAddJ md.x1n (jpMul (jpMul (jpNeg b1) a23) a32) (jpNeg (jpMul a12 t23))
  let x2n := xtAddJ md.x2n (jpMul a11 t23) (jpNeg (jpMul (jpMul b1 a21) a33))
  let x3_1 := jpMul (jpMul (jpNeg a11) b2) a32
  let x3_2 := jpNeg (jpMul (jpMul a12 a21) b3)
  let x3_3 := jpMul (jpMul b1 a21) a32
  let x3a := xtAddJ md.x3a x3_1 x3_2
  let x3n := xtAddJ md.x3b x3a x3_3
  let x1  := jpDiv x1n det; let x2 := jpDiv x2n det; let x3 := jpDiv x3n det
  -- X-order inequalities & XT sum conditions
  ku.a + ku.d < ku.b + ku.c ∧
  kv.a + kv.d < kv.b + kv.c ∧
  kw.a + kw.d < kw.b + kw.c ∧
  XTCond md.m10 (kw.a + ku.c) (kw.b + kv.c + ku.a) (jpMul jw.a ju.c) (jpMul (jpMul jw.b jv.c) ju.a) ∧
  XTCond md.m20 (kw.c + ku.c) (kw.d + kv.c + ku.a) (jpMul jw.c ju.c) (jpMul (jpMul jw.d jv.c) ju.a) ∧
  XTCond md.m21 (kw.c + ku.d) (kw.d + kv.c + ku.b) (jpMul jw.c ju.d) (jpMul (jpMul jw.d jv.c) ju.b) ∧
  XTCond md.N (ku.b + kw.d + kdv) (kv.b + kw.c + ku.d)
    (jpMul (jpMul ju.b jw.d) dv) (jpNeg (jpMul (jpMul jv.b jw.c) ju.d)) ∧
  XTCond md.T (ku.a + kw.b + kdv) (kv.b + kw.a + ku.c)
    (jpMul (jpMul ju.a jw.b) dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.c)) ∧
  XTCond md.P (ku.b + kw.b + kdv) (kv.b + kw.a + ku.d)
    (jpMul (jpMul ju.b jw.b) dv) (jpNeg (jpMul (jpMul jv.b jw.a) ju.d)) ∧
  XTCond md.E (kdu + kdv + kdw) (km20 + kP)
    (jpMul (jpMul du dv) dw) (jpNeg (jpMul m20 P)) ∧
  -- Division invertibility in T for E, Km, ua*ud, wd
  (1 ≤ E.p ∧ listCoeff E.cs 0 ≠ 0) ∧
  (1 ≤ Km.p ∧ listCoeff Km.cs 0 ≠ 0) ∧
  (1 ≤ (jpMul ua ud).p ∧ listCoeff (jpMul ua ud).cs 0 ≠ 0) ∧
  (1 ≤ wd.p ∧ listCoeff wd.cs 0 ≠ 0) ∧
  -- Positive cross-ratio X-orders & r_0 = 1 in T!
  0 < kru ∧ 0 < krv ∧ 0 < krw ∧
  (1 ≤ ru.p ∧ ru.tv = 0 ∧ ∃ r, ru.cs = 1 :: r) ∧
  (1 ≤ rv.p ∧ rv.tv = 0 ∧ ∃ r, rv.cs = 1 :: r) ∧
  (1 ≤ rw.p ∧ rw.tv = 0 ∧ ∃ r, rw.cs = 1 :: r) ∧
  -- Cramer XT sum conditions
  XTCond md.b1 (v₂ * kru + kuc) (v₃ * kru + kua) (jpMul f2u uc) (jpMul f3u ua) ∧
  XTCond md.b2 0 (v₂ * krv + kvc) f0v (jpMul f2v vc) ∧
  XTCond md.b3 kwd (v₁ * krw + kwc) (jpMul f0w wd) (jpMul f1w wc) ∧
  XTCond md.t23 (kb2 + ka33) (ka23 + kb3) (jpMul b2 a33) (jpNeg (jpMul a23 b3)) ∧
  XTCond md.det (ka11 + ka23 + ka32) (ka12 + ka21 + ka33)
    (jpMul (jpMul a11 a23) a32) (jpMul (jpMul a12 a21) a33) ∧
  XTCond md.x1n (kb1 + ka23 + ka32) (ka12 + kt23)
    (jpMul (jpMul (jpNeg b1) a23) a32) (jpNeg (jpMul a12 t23)) ∧
  XTCond md.x2n (ka11 + kt23) (kb1 + ka21 + ka33)
    (jpMul a11 t23) (jpNeg (jpMul (jpMul b1 a21) a33)) ∧
  XTCond md.x3a kx3_1 kx3_2 x3_1 x3_2 ∧
  XTCond md.x3b kx3a kx3_3 x3a x3_3 ∧
  -- Division invertibility in T for det, x1, x2, x3
  (1 ≤ det.p ∧ listCoeff det.cs 0 ≠ 0) ∧
  (1 ≤ x1.p ∧ listCoeff x1.cs 0 ≠ 0) ∧
  (1 ≤ x2.p ∧ listCoeff x2.cs 0 ≠ 0) ∧
  (1 ≤ x3.p ∧ listCoeff x3.cs 0 ≠ 0)

set_option maxHeartbeats 800000 in
/-- **Universal Two-Scale `OrdX + TJet` Step Theorem:**
Certifies `B1DomainNZL` and tracks BOTH outer `X` leading orders (`BlkHasOrd`) AND inner `T`
jets (`BlkHasJet`) across one `localMapB1` step over `RatFunc (RatFunc K)`! -/
theorem b1_step_ord_xt [CharZero K] {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    {u v w : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {su sv sw : BlkSpec (RatFunc K)} {ju jv jw : BlkJet K}
    (hu : BlkHasOrdJet u su ju) (hv : BlkHasOrdJet v sv jv) (hw : BlkHasOrdJet w sw jw)
    (md : B1StepModesXT)
    (hC : B1StepCondXT md v₁ v₂ v₃ c₁ c₂ (blkOrdK su) (blkOrdK sv) (blkOrdK sw) ju jv jw) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let out := localMapB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ (u, v, w)
    let sp := b1StepSpecFac md.toFac v₁ v₂ v₃ (ι c₁) (ι c₂) su sv sw
    let js := b1StepJetSpec md v₁ v₂ v₃ c₁ c₂ ju jv jw
    B1DomainNZL ι F₀ F₁ F₂ F₃ (u, v, w) ∧
    BlkHasOrdJet out.1 sp.1 js.1 ∧ BlkHasOrdJet out.2.1 sp.2.1 js.2.1 ∧ BlkHasOrdJet out.2.2 sp.2.2 js.2.2 := by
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
  let b1S  := opMul (opNeg (opAdd mdF.b1 (opMul f2uS ucS) (opMul f3uS uaS))) udS
  let a21S := f3vS; let a23S := opMul f1vS vcS
  let b2S  := opNeg (opAdd mdF.b2 f0vS (opMul f2vS vcS))
  let a32S := opMul f3wS wdS; let a33S := opMul (opMul f2wS wcS) wdS
  let b3S  := opNeg (opAdd mdF.b3 (opMul f0wS wdS) (opMul f1wS wcS))
  let t23S := opAdd mdF.t23 (opMul b2S a33S) (opNeg (opMul a23S b3S))
  let x3_1S := opMul (opMul (opNeg a11S) b2S) a32S
  let x3_2S := opNeg (opMul (opMul a12S a21S) b3S)
  let x3_3S := opMul (opMul b1S a21S) a32S
  let x3aS := opAdd mdF.x3a x3_1S x3_2S
  obtain ⟨hdu, hdv, hdw, cm10, cm20, cm21, cN, cT, cP, cE,
    hEinv, hKinv, hudinv, hwdinv,
    hru_pos, hrv_pos, hrw_pos, hru1, hrv1, hrw1,
    cb1, cb2, cb3, ct23, cdet, cx1n, cx2n, cx3a, cx3b,
    hdetinv, hx1inv, hx2inv, hx3inv⟩ := hC
  have opAdd_k : ∀ (m : XTMode) (x y : OrdPair (RatFunc K)),
      (opAdd (xtToX m) x y).k = match m with | .XL => x.k | .XR => y.k | .XE _ => x.k :=
    fun m x y ↦ (kAdd_eq m x y).symm
  have hru_pos' : 0 < ruS.k := by
    simpa only [ruS, ubS, ucS, uaS, udS, m00S, m10S, m20S, KmS, DS, NS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, blkOrdK] using hru_pos
  have hrv_pos' : 0 < rvS.k := by
    simpa only [rvS, vbS, vcS, m20S, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, blkOrdK] using hrv_pos
  have hrw_pos' : 0 < rwS.k := by
    simpa only [rwS, wbS, wcS, wdS, m21S, m22S, KmS, TS, duS, dvS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, blkOrdK] using hrw_pos
  have hdu_j := hasJP_mul hu.2.1 hu.2.2.2.2
  have hdv_j := hasJP_mul hv.2.1 hv.2.2.2.2
  have hdw_j := hasJP_mul hw.2.1 hw.2.2.2.2
  have hm00_j := hasJP_mul hv.2.1 hu.2.1
  have hm10 := hasJP_xtAdd' (opMul sw.a su.c) (opMul (opMul sw.b sv.c) su.a)
    (hasJP_mul hw.2.1 hu.2.2.2.1) (hasJP_mul (hasJP_mul hw.2.2.1 hv.2.2.2.1) hu.2.1) rfl rfl cm10
  have hm20 := hasJP_xtAdd' (opMul sw.c su.c) (opMul (opMul sw.d sv.c) su.a)
    (hasJP_mul hw.2.2.2.1 hu.2.2.2.1) (hasJP_mul (hasJP_mul hw.2.2.2.2 hv.2.2.2.1) hu.2.1) rfl rfl cm20
  have hm21 := hasJP_xtAdd' (opMul sw.c su.d) (opMul (opMul sw.d sv.c) su.b)
    (hasJP_mul hw.2.2.2.1 hu.2.2.2.2) (hasJP_mul (hasJP_mul hw.2.2.2.2 hv.2.2.2.1) hu.2.2.1) rfl rfl cm21
  have hm22_j := hasJP_mul hw.2.2.2.2 hv.2.2.2.2
  have hKm_j := hasJP_mul (hasJP_mul hv.2.1 hw.2.1) hdu_j
  have hD_j := hasJP_mul (hasJP_mul hv.2.2.2.2 hu.2.2.2.2) hdw_j
  have hN := hasJP_xtSub' (opMul (opMul su.b sw.d) dvS) (opMul (opMul sv.b sw.c) su.d)
    (hasJP_mul (hasJP_mul hu.2.2.1 hw.2.2.2.2) hdv_j) (hasJP_mul (hasJP_mul hv.2.2.1 hw.2.2.2.1) hu.2.2.2.2) rfl rfl cN
  have hT := hasJP_xtSub' (opMul (opMul su.a sw.b) dvS) (opMul (opMul sv.b sw.a) su.c)
    (hasJP_mul (hasJP_mul hu.2.1 hw.2.2.1) hdv_j) (hasJP_mul (hasJP_mul hv.2.2.1 hw.2.1) hu.2.2.2.1) rfl rfl cT
  have hP := hasJP_xtSub' (opMul (opMul su.b sw.b) dvS) (opMul (opMul sv.b sw.a) su.d)
    (hasJP_mul (hasJP_mul hu.2.2.1 hw.2.2.1) hdv_j) (hasJP_mul (hasJP_mul hv.2.2.1 hw.2.1) hu.2.2.2.2) rfl rfl cP
  have hE := hasJP_xtSub' (opMul (opMul duS dvS) dwS) (opMul m20S PS)
    (hasJP_mul (hasJP_mul hdu_j hdv_j) hdw_j) (hasJP_mul hm20.2 hP.2) rfl
    (by simp only [m20S, PS, dvS, mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, blkOrdK]) cE
  have hua_j := hm00_j
  have hub_j := hasJP_div (hasJP_mul hKm_j hN.2) hE.2 hEinv.1 hEinv.2
  have huc_j := hm10.2
  have hud_j := hasJP_div (hasJP_mul hKm_j hD_j) hE.2 hEinv.1 hEinv.2
  have hvb_j := hasJP_div (hasJP_neg hP.2) hE.2 hEinv.1 hEinv.2
  have hvc_j := hm20.2
  have hwb_j := hasJP_div hT.2 hKm_j hKinv.1 hKinv.2
  have hwc_j := hm21.2
  have hwd_j := hm22_j
  have hru_j := hasJP_div (hasJP_mul hub_j huc_j) (hasJP_mul hua_j hud_j) hudinv.1 hudinv.2
  have hrv_j := hasJP_mul hvb_j hvc_j
  have hrw_j := hasJP_div (hasJP_mul hwb_j hwc_j) hwd_j hwdinv.1 hwdinv.2
  have hf0u := hasJP_evalF hru_j hru1.1 hru1.2.1 hru1.2.2 0 1
  have hf1u := hasJP_evalF hru_j hru1.1 hru1.2.1 hru1.2.2 v₁ c₁
  have hf2u := hasJP_evalF hru_j hru1.1 hru1.2.1 hru1.2.2 v₂ c₂
  have hf3u := hasJP_evalF hru_j hru1.1 hru1.2.1 hru1.2.2 v₃ 1
  have hf0v := hasJP_evalF hrv_j hrv1.1 hrv1.2.1 hrv1.2.2 0 1
  have hf1v := hasJP_evalF hrv_j hrv1.1 hrv1.2.1 hrv1.2.2 v₁ c₁
  have hf2v := hasJP_evalF hrv_j hrv1.1 hrv1.2.1 hrv1.2.2 v₂ c₂
  have hf3v := hasJP_evalF hrv_j hrv1.1 hrv1.2.1 hrv1.2.2 v₃ 1
  have hf0w := hasJP_evalF hrw_j hrw1.1 hrw1.2.1 hrw1.2.2 0 1
  have hf1w := hasJP_evalF hrw_j hrw1.1 hrw1.2.1 hrw1.2.2 v₁ c₁
  have hf2w := hasJP_evalF hrw_j hrw1.1 hrw1.2.1 hrw1.2.2 v₂ c₂
  have hf3w := hasJP_evalF hrw_j hrw1.1 hrw1.2.1 hrw1.2.2 v₃ 1
  simp only [map_one] at hf0u hf3u hf0v hf3v hf0w hf3w
  have ha11_j := hasJP_mul hf0u hud_j
  have ha12_j := hasJP_mul hf1u huc_j
  have hb1 := hasJP_xtAdd' (opMul f2uS ucS) (opMul f3uS uaS)
    (hasJP_mul hf2u huc_j) (hasJP_mul hf3u hua_j)
    (by simp only [f2uS, ucS, ruS, ubS, uaS, udS, m00S, m10S, m20S, KmS, DS, NS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK])
    (by simp only [f3uS, uaS, ruS, ubS, ucS, udS, m00S, m10S, m20S, KmS, DS, NS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK]) cb1
  have hb1_j := hasJP_mul (hasJP_neg hb1.2) hud_j
  have ha21_j := hf3v
  have ha23_j := hasJP_mul hf1v hvc_j
  have hb2 := hasJP_xtAdd' f0vS (opMul f2vS vcS)
    hf0v (hasJP_mul hf2v hvc_j) (by simp only [f0vS, opEvalF, zero_mul])
    (by simp only [f2vS, vcS, rvS, vbS, m20S, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK]) cb2
  have hb2_j := hasJP_neg hb2.2
  have ha32_j := hasJP_mul hf3w hwd_j
  have ha33_j := hasJP_mul (hasJP_mul hf2w hwc_j) hwd_j
  have hb3 := hasJP_xtAdd' (opMul f0wS wdS) (opMul f1wS wcS)
    (hasJP_mul hf0w hwd_j) (hasJP_mul hf1w hwc_j)
    (by simp only [f0wS, wdS, m22S, opMul, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [f1wS, wcS, rwS, wbS, wdS, m21S, m22S, KmS, TS, duS, dvS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK]) cb3
  have hb3_j := hasJP_neg hb3.2
  have ht23 := hasJP_xtSub' (opMul b2S a33S) (opMul a23S b3S)
    (hasJP_mul hb2_j ha33_j) (hasJP_mul ha23_j hb3_j)
    (by simp only [b2S, a33S, f0vS, f2vS, f2wS, vcS, wcS, wdS, rvS, rwS, vbS, wbS,
      m20S, m21S, m22S, KmS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul])
    (by simp only [a23S, b3S, f1vS, f0wS, f1wS, vcS, wcS, wdS, rvS, rwS, vbS, wbS,
      m20S, m21S, m22S, KmS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add]) ct23
  have hdet := hasJP_xtAdd' (opMul (opMul a11S a23S) a32S) (opMul (opMul a12S a21S) a33S)
    (hasJP_mul (hasJP_mul ha11_j ha23_j) ha32_j) (hasJP_mul (hasJP_mul ha12_j ha21_j) ha33_j)
    (by simp only [a11S, a23S, a32S, f0uS, f1vS, f3wS, udS, vcS, wdS, rvS, rwS, vbS, wbS, wcS,
      m20S, m21S, m22S, KmS, DS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [a12S, a21S, a33S, f1uS, f3vS, f2wS, ucS, wcS, wdS, ruS, rvS, rwS, uaS, ubS, udS, vbS, vcS, wbS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK]) cdet
  have hdet_j := hasJP_neg hdet.2
  have hx1n := hasJP_xtSub' (opMul (opMul (opNeg b1S) a23S) a32S) (opMul a12S t23S)
    (hasJP_mul (hasJP_mul (hasJP_neg hb1_j) ha23_j) ha32_j) (hasJP_mul ha12_j ht23.2)
    (by simp only [b1S, a23S, a32S, f2uS, f3uS, f1vS, f3wS, uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS,
      ruS, rvS, rwS, m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK])
    (by simp only [a12S, t23S, b2S, b3S, a23S, a33S, f1uS, f0vS, f1vS, f2vS, f0wS, f1wS, f2wS,
      uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS, ruS, rvS, rwS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add]) cx1n
  have hx2n := hasJP_xtSub' (opMul a11S t23S) (opMul (opMul b1S a21S) a33S)
    (hasJP_mul ha11_j ht23.2) (hasJP_mul (hasJP_mul hb1_j ha21_j) ha33_j)
    (by simp only [a11S, t23S, b2S, b3S, a23S, a33S, f0uS, f0vS, f1vS, f2vS, f0wS, f1wS, f2wS,
      udS, vbS, vcS, wbS, wcS, wdS, rvS, rwS,
      m20S, m21S, m22S, KmS, DS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [b1S, a21S, a33S, f2uS, f3uS, f3vS, f2wS, uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS,
      ruS, rvS, rwS, m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK]) cx2n
  have hx3a := hasJP_xtAdd' x3_1S x3_2S
    (hasJP_mul (hasJP_mul (hasJP_neg ha11_j) hb2_j) ha32_j)
    (hasJP_neg (hasJP_mul (hasJP_mul ha12_j ha21_j) hb3_j))
    (by simp only [x3_1S, a11S, b2S, a32S, f0uS, f0vS, f2vS, f3wS, udS, vbS, vcS, wbS, wcS, wdS, rvS, rwS,
      m20S, m21S, m22S, KmS, DS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [x3_2S, a12S, a21S, b3S, f1uS, f3vS, f0wS, f1wS, uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS,
      ruS, rvS, rwS, m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add]) cx3a
  have hx3n := hasJP_xtAdd' x3aS x3_3S
    hx3a.2 (hasJP_mul (hasJP_mul hb1_j ha21_j) ha32_j)
    (by simp only [x3aS, x3_1S, x3_2S, a11S, a12S, a21S, b2S, b3S, a32S,
      f0uS, f1uS, f0vS, f2vS, f3vS, f0wS, f1wS, f3wS,
      uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS, ruS, rvS, rwS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK, zero_mul, zero_add])
    (by simp only [x3_3S, b1S, a21S, a32S, f2uS, f3uS, f3vS, f3wS,
      uaS, ubS, ucS, udS, vbS, vcS, wbS, wcS, wdS, ruS, rvS, rwS,
      m00S, m10S, m20S, m21S, m22S, KmS, DS, NS, TS, PS, ES, duS, dvS, dwS,
      mdF, B1StepModesXT.toFac, opAdd_k, opMul, opNeg, opDiv, opEvalF, blkOrdK]) cx3b
  have hx1_j := hasJP_div hx1n.2 hdet_j hdetinv.1 hdetinv.2
  have hx2_j := hasJP_div hx2n.2 hdet_j hdetinv.1 hdetinv.2
  have hx3_j := hasJP_div hx3n.2 hdet_j hdetinv.1 hdetinv.2
  have he1_j := hasJP_inv hx1_j hx1inv.1 hx1inv.2
  have he2_j := hasJP_inv hx2_j hx2inv.1 hx2inv.2
  have hf_j  := hasJP_inv hx3_j hx3inv.1 hx3inv.2
  have hstepCond : B1StepCondFac md.toFac v₁ v₂ v₃ (ι c₁) (ι c₂) su sv sw :=
    ⟨hdu, hdv, hdw, hm10.1, hm20.1, hm21.1, hN.1, hT.1, hP.1, hE.1,
     hru_pos', hrv_pos', hrw_pos', hb1.1, hb2.1, hb3.1, ht23.1, hdet.1,
     hx1n.1, hx2n.1, hx3a.1, hx3n.1⟩
  have hord := b1_step_ord_arb ι hF₀ hF₁ hF₂ hF₃ hu.1 hv.1 hw.1 md.toFac hstepCond
  exact ⟨hord.1,
    ⟨hord.2.1, hasJP_mul hua_j he1_j, hasJP_mul hub_j he2_j, hasJP_mul huc_j he1_j, hasJP_mul hud_j he2_j⟩,
    ⟨hord.2.2.1, hx1_j, hasJP_mul (hasJP_mul hx1_j hvb_j) hf_j, hvc_j, hf_j⟩,
    ⟨hord.2.2.2, hx2_j, hasJP_mul hx2_j hwb_j, hasJP_mul hx3_j hwc_j, hasJP_mul hx3_j hwd_j⟩⟩

/-! ### Curve Block Builders with `BlkHasOrdJet` -/

/-- Build a Class `B₁` curve block over `RatFunc (RatFunc K)` solving for `a` with
`c = (C_k * T^tc) * X^ga`, `d = (D_k * T^td) * X^de`, `ρ = X^m`. -/
theorem mkB1CurveBlockA_xt {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (p : ℕ) (hp : 1 ≤ p) (ga de m : ℤ) (hm : 0 < m)
    (tc td : ℤ) {C_k D_k : K} (hCk : C_k ≠ 0) (hDk : D_k ≠ 0)
    (m01 m012 : XTMode)
    (h01 : XTCond m01 de (v₁ * m + ga) ⟨p, td, [D_k]⟩ ⟨p, tc, [c₁ * C_k]⟩)
    (h012 : XTCond m012 (match m01 with | .XL => de | .XR => v₁ * m + ga | .XE _ => de)
      (v₂ * m + ga + de) (xtAddJ m01 ⟨p, td, [D_k]⟩ ⟨p, tc, [c₁ * C_k]⟩)
      ⟨p, tc + td, [c₂ * C_k * D_k]⟩) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
    let D_c : RatFunc K := (RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k
    let M := mkB1CurveBlockA ι F₀ F₁ F₂ F₃ ga de m C_c D_c
    let snum := opAdd (xtToX m012) (opAdd (xtToX m01) ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
      ⟨v₂ * m + ga + de, ι c₂ * C_c * D_c⟩
    let sa := opDiv (opNeg snum) ⟨v₃ * m + de, D_c⟩
    let jnum := xtAddJ m012 (xtAddJ m01 ⟨p, td, [D_k]⟩ ⟨p, tc, [c₁ * C_k]⟩)
      ⟨p, tc + td, [c₂ * C_k * D_k]⟩
    let ja := jpDiv (jpNeg jnum) ⟨p, td, [D_k]⟩
    let jb := jpDiv (jpMul ja ⟨p, td, [D_k]⟩) ⟨p, tc, [C_k]⟩
    OnB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasOrdJet M ⟨sa, ⟨m + sa.k + de - ga, sa.c * D_c / C_c⟩, ⟨ga, C_c⟩, ⟨de, D_c⟩⟩
      ⟨ja, jb, ⟨p, tc, [C_k]⟩, ⟨p, td, [D_k]⟩⟩ := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
  set D_c : RatFunc K := (RatFunc.X : RatFunc K) ^ td * RatFunc.C D_k
  have hCc : C_c ≠ 0 := hasOrdVal_ne_zero (hasOrdVal_X_zpow_mul_C tc hCk)
  have hDc : D_c ≠ 0 := hasOrdVal_ne_zero (hasOrdVal_X_zpow_mul_C td hDk)
  have hjC : HasJP C_c ⟨p, tc, [C_k]⟩ := hasJet_X_zpow_mul_C p tc C_k
  have hjD : HasJP D_c ⟨p, td, [D_k]⟩ := hasJet_X_zpow_mul_C p td D_k
  have hjt1 : HasJP (ι c₁ * C_c) ⟨p, tc, [c₁ * C_k]⟩ := by
    have hEq : ι c₁ * C_c = (RatFunc.X : RatFunc K) ^ tc * RatFunc.C (c₁ * C_k) := by
      simp only [ι, C_c, RingHom.comp_apply, RingHom.id_apply, map_mul]; ring
    rw [hEq]; exact hasJet_X_zpow_mul_C p tc (c₁ * C_k)
  have hjt2 : HasJP (ι c₂ * C_c * D_c) ⟨p, tc + td, [c₂ * C_k * D_k]⟩ := by
    have hEq : ι c₂ * C_c * D_c = (RatFunc.X : RatFunc K) ^ (tc + td) * RatFunc.C (c₂ * C_k * D_k) := by
      simp only [ι, C_c, D_c, RingHom.comp_apply, RingHom.id_apply, map_mul,
        zpow_add₀ (RatFunc.X_ne_zero (K := K))]; ring
    rw [hEq]; exact hasJet_X_zpow_mul_C p (tc + td) (c₂ * C_k * D_k)
  have h1 := hasJP_xtAdd (x := ⟨de, D_c⟩) (y := ⟨v₁ * m + ga, ι c₁ * C_c⟩) hjD hjt1 h01
  have h2 := hasJP_xtAdd (x := opAdd (xtToX m01) ⟨de, D_c⟩ ⟨v₁ * m + ga, ι c₁ * C_c⟩)
    (y := ⟨v₂ * m + ga + de, ι c₂ * C_c * D_c⟩) h1.2 hjt2 (by cases m01 <;> exact h012)
  have hspec := mkB1CurveBlockA_spec ι hF₀ hF₁ hF₂ hF₃ hCc hDc ga de m hm (xtToX m01) (xtToX m012) h1.1 h2.1
  have hja := hasJP_div (hasJP_neg h2.2) hjD hp (by simpa [listCoeff] using hDk)
  have hjb := hasJP_div (hasJP_mul hja hjD) hjC hp (by simpa [listCoeff] using hCk)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, hja, hjb, hjC, hjD⟩

/-- Build a Class `B₁` curve block over `RatFunc (RatFunc K)` solving for `d` with
`c = (C_k * T^tc) * X^ga`, `a = (A_k * T^ta) * X^al`, `ρ = X^m`. -/
theorem mkB1CurveBlockD_xt {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (p : ℕ) (hp : 1 ≤ p) (ga al m : ℤ) (hm : 0 < m)
    (tc ta : ℤ) {C_k A_k : K} (hCk : C_k ≠ 0) (hAk : A_k ≠ 0)
    (m02 m023 : XTMode)
    (h02 : XTCond m02 0 (v₂ * m + ga) ⟨p, 0, [1]⟩ ⟨p, tc, [c₂ * C_k]⟩)
    (h023 : XTCond m023 (match m02 with | .XL => 0 | .XR => v₂ * m + ga | .XE _ => 0)
      (v₃ * m + al) (xtAddJ m02 ⟨p, 0, [1]⟩ ⟨p, tc, [c₂ * C_k]⟩) ⟨p, ta, [A_k]⟩)
    (hden_inv : let jden := xtAddJ m023 (xtAddJ m02 ⟨p, 0, [1]⟩ ⟨p, tc, [c₂ * C_k]⟩) ⟨p, ta, [A_k]⟩
      1 ≤ jden.p ∧ listCoeff jden.cs 0 ≠ 0) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
    let A_c : RatFunc K := (RatFunc.X : RatFunc K) ^ ta * RatFunc.C A_k
    let M := mkB1CurveBlockD ι F₀ F₁ F₂ F₃ ga al m C_c A_c
    let sden := opAdd (xtToX m023) (opAdd (xtToX m02) ⟨0, 1⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩) ⟨v₃ * m + al, A_c⟩
    let sd := opDiv ⟨v₁ * m + ga, -(ι c₁ * C_c)⟩ sden
    let jden := xtAddJ m023 (xtAddJ m02 ⟨p, 0, [1]⟩ ⟨p, tc, [c₂ * C_k]⟩) ⟨p, ta, [A_k]⟩
    let jd := jpDiv ⟨p, tc, [-(c₁ * C_k)]⟩ jden
    let jb := jpDiv (jpMul ⟨p, ta, [A_k]⟩ jd) ⟨p, tc, [C_k]⟩
    OnB1 (RatFunc.C.comp ι) F₀ F₁ F₂ F₃ M ∧ crossRatio M ≠ 0 ∧
    BlkHasOrdJet M ⟨⟨al, A_c⟩, ⟨m + al + sd.k - ga, A_c * sd.c / C_c⟩, ⟨ga, C_c⟩, sd⟩
      ⟨⟨p, ta, [A_k]⟩, jb, ⟨p, tc, [C_k]⟩, jd⟩ := by
  set ι := RatFunc.C.comp (RingHom.id K)
  set C_c : RatFunc K := (RatFunc.X : RatFunc K) ^ tc * RatFunc.C C_k
  set A_c : RatFunc K := (RatFunc.X : RatFunc K) ^ ta * RatFunc.C A_k
  have hCc : C_c ≠ 0 := hasOrdVal_ne_zero (hasOrdVal_X_zpow_mul_C tc hCk)
  have hAc : A_c ≠ 0 := hasOrdVal_ne_zero (hasOrdVal_X_zpow_mul_C ta hAk)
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
  have h1 := hasJP_xtAdd (x := ⟨0, (1 : RatFunc K)⟩) (y := ⟨v₂ * m + ga, ι c₂ * C_c⟩)
    (hasJP_one p) hjt2 h02
  have h2 := hasJP_xtAdd (x := opAdd (xtToX m02) ⟨0, (1 : RatFunc K)⟩ ⟨v₂ * m + ga, ι c₂ * C_c⟩)
    (y := ⟨v₃ * m + al, A_c⟩) h1.2 hjA (by cases m02 <;> exact h023)
  have hspec := mkB1CurveBlockD_spec ι hF₀ hF₁ hF₂ hF₃ hCc hAc ga al m hm (xtToX m02) (xtToX m023) h1.1 h2.1
  have hjd := hasJP_div hjnum h2.2 hden_inv.1 hden_inv.2
  have hjb := hasJP_div (hasJP_mul hjA hjd) hjC hp (by simpa [listCoeff] using hCk)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, hjA, hjb, hjC, hjd⟩

/-! ### `PGL₂`-Non-Proportionality Helpers (`pgl2_of_ord_ne`, `pgl2_of_jet_ne`) -/

theorem pgl2_of_ord_ne {L R : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {sL sR : BlkSpec (RatFunc K)} (hL : BlkHasOrd L sL) (hR : BlkHasOrd R sR)
    (r c : Fin 2)
    (hne : (match r, c with
      | 0, 0 => sR.a.k + sL.a.k ≠ sR.a.k + sL.a.k
      | 0, 1 => sR.b.k + sL.a.k ≠ sR.a.k + sL.b.k
      | 1, 0 => sR.c.k + sL.a.k ≠ sR.a.k + sL.c.k
      | 1, 1 => sR.d.k + sL.a.k ≠ sR.a.k + sL.d.k)) :
    R r c * L 0 0 ≠ R 0 0 * L r c := by
  fin_cases r <;> fin_cases c
  · exact absurd rfl hne
  · exact hasOrdVal_ne_of_ord_ne (hasOrdVal_mul hR.2.1 hL.1) (hasOrdVal_mul hR.1 hL.2.1) hne
  · exact hasOrdVal_ne_of_ord_ne (hasOrdVal_mul hR.2.2.1 hL.1) (hasOrdVal_mul hR.1 hL.2.2.1) hne
  · exact hasOrdVal_ne_of_ord_ne (hasOrdVal_mul hR.2.2.2 hL.1) (hasOrdVal_mul hR.1 hL.2.2.2) hne

theorem pgl2_of_jet_ne {L R : Matrix (Fin 2) (Fin 2) (RatFunc (RatFunc K))}
    {sL sR : BlkSpec (RatFunc K)} {jL jR : BlkJet K}
    (hL : BlkHasOrdJet L sL jL) (hR : BlkHasOrdJet R sR jR)
    (r c : Fin 2) (tm : TSumMode)
    (hk : (match r, c with
      | 0, 0 => sR.a.k + sL.a.k = sR.a.k + sL.a.k
      | 0, 1 => sR.b.k + sL.a.k = sR.a.k + sL.b.k
      | 1, 0 => sR.c.k + sL.a.k = sR.a.k + sL.c.k
      | 1, 1 => sR.d.k + sL.a.k = sR.a.k + sL.d.k))
    (hT : match r, c with
      | 0, 0 => False
      | 0, 1 => TSumCond tm (jpMul jR.b jL.a) (jpNeg (jpMul jR.a jL.b))
      | 1, 0 => TSumCond tm (jpMul jR.c jL.a) (jpNeg (jpMul jR.a jL.c))
      | 1, 1 => TSumCond tm (jpMul jR.d jL.a) (jpNeg (jpMul jR.a jL.d))) :
    R r c * L 0 0 ≠ R 0 0 * L r c := by
  fin_cases r <;> fin_cases c
  · exact False.elim hT
  · have hdiff := (hasJP_sub (hasJP_mul hR.2.2.1 hL.2.1) (hasJP_mul hR.2.1 hL.2.2.1) hT).2
    exact hasOrdVal_ne_of_val_ne (hk ▸ hasOrdVal_mul hR.1.2.1 hL.1.1) (hasOrdVal_mul hR.1.1 hL.1.2.1)
      (sub_ne_zero.mp hdiff)
  · have hdiff := (hasJP_sub (hasJP_mul hR.2.2.2.1 hL.2.1) (hasJP_mul hR.2.1 hL.2.2.2.1) hT).2
    exact hasOrdVal_ne_of_val_ne (hk ▸ hasOrdVal_mul hR.1.2.2.1 hL.1.1) (hasOrdVal_mul hR.1.1 hL.1.2.2.1)
      (sub_ne_zero.mp hdiff)
  · have hdiff := (hasJP_sub (hasJP_mul hR.2.2.2.2 hL.2.1) (hasJP_mul hR.2.1 hL.2.2.2.2) hT).2
    exact hasOrdVal_ne_of_val_ne (hk ▸ hasOrdVal_mul hR.1.2.2.2 hL.1.1) (hasOrdVal_mul hR.1.1 hL.1.2.2.2)
      (sub_ne_zero.mp hdiff)

end JetPairOps

end IntegrableSystems.Simplex.ThreeFold.ClassB1OrdXT
