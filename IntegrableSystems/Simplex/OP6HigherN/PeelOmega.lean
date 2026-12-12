module

public import IntegrableSystems.Simplex.GaugeClass4.NGlobal.Global

/-!
# Tighter peeling region `OmegaNPeel` for the N-simplex global gauge lemma, every `N`

`GaugeClass4.NGlobal.OmegaN` requires, for every triangle `t = {a < b < c}` of `K_{N+1}`, that
the diagonal entries at `t` of the factors on `t.ac` and `t.bc`, and of their inverses, are
nonzero (`4 · C(N + 1, 3)` conditions: `16` at `N = 3`, `40` at `N = 4`).

This file proves that the peeling mechanism of `Chain.lean` / `Edges.lean` naturally yields a
**strictly larger** sufficient open set `OmegaNPeel` for every `N ≥ 3`:

1. **One-coordinate base case (`diag_of_tail_tight`) and intersection support
   (`chainLemma_append_tight`):** a matrix `D` supported on a subsingleton coordinate set `X`
   (`∀ x y, X x → X y → x = y`) is automatically diagonal without peeling the last tail factor.
   Moreover, in `chainLemma_append_tight`, `D = (lprod H s')⁻¹ * lprod H s = lprod T s' * (lprod T s)⁻¹`
   is supported on `Touched supp H ∩ Touched supp T`.
2. **Tightened region `OmegaNPeel`:** drops ALL `2 · C(N, 2)` `ac`-conditions on edges `(a, N)`
   (triangles with `t.c = N`) and ALL `2 · (N - 1)` `bc`-conditions on the last edge `(N - 1, N)`
   (triangles with `t.b = N - 1, t.c = N`):
   - At `N = 3`: `OmegaNPeel` imposes conditions ONLY on the 3 edges `(0, 2), (1, 2), (1, 3)`
     (6 conditions, recovering `GaugeClass.Omega6` instead of `OmegaN`'s 16 conditions).
   - At `N = 4`: `OmegaNPeel` imposes 22 conditions instead of 40, leaving the three edges
     `(0, 1)`, `(0, 4)`, and `(3, 4)` completely unconstrained (`omega4Peel_unconstrained_edges`).
3. **Global gauge lemma and strict non-sharpness of `OmegaN` (`gaugeLemmaOn_torus_peel`,
   `omegaN_imp_omegaNPeel`, `exists_omegaNPeel_not_omegaN`):**
   - `GaugeLemmaOn (torusAction N K) OmegaNPeel GoodN` holds for every `N` and every field `K`.
   - For every `N ≥ 3`, `OmegaN` is **strictly smaller** than `OmegaNPeel` (hence `OmegaN` is NOT
     sharp at any `N ≥ 3`), witnessed by an explicit transposition block on `(N - 1, N)` with all
     other factors equal to `1`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN

open Matrix IntegrableSystems.Simplex.NSimplex IntegrableSystems.Simplex.GaugeClass3.NGauge
open IntegrableSystems.Simplex.GaugeClass4.NGlobal

/-! ### Strengthened diagonality and peeling with one-coordinate base case -/

section TightChain

variable {ι E K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {supp : E → ι → Prop}

omit [Fintype ι] in
theorem suppOn_inter {S T : ι → Prop} {M : Matrix ι ι K} (hS : SuppOn S M) (hT : SuppOn T M) :
    SuppOn (fun c ↦ S c ∧ T c) M := fun c hc ↦ by
  by_cases h1 : S c
  · exact hT c fun h2 ↦ hc ⟨h1, h2⟩
  · exact hS c h1

/-- **Strengthened diagonality:** when `X` is a subsingleton (`∀ x y, X x → X y → x = y`), `D` is
already diagonal without inspecting any remaining factor of `T`. Tracking `X ⊆ Touched supp T`,
the nonzero diagonal hypothesis on a factor `f` is only required when some strictly later factor
`g ∈ q` still meets a coordinate of `X`. -/
theorem diag_of_tail_tight (s s' : E → Matrix ι ι K) : ∀ (T : List E), GoodOn supp T s →
    GoodOn supp T s' → ∀ (X W : ι → Prop) (D Z : Matrix ι ι K),
    (∀ c, X c → Touched supp T c) →
    T.Pairwise (fun f g ↦ ∀ c, X c → ¬ (supp f c ∧ supp g c)) →
    (∀ f ∈ T, ∀ c c', X c → X c' → supp f c → supp f c' → c = c') →
    (∀ p f q, T = p ++ f :: q → ∀ c, X c → supp f c →
      (∃ g ∈ q, ∃ c', X c' ∧ supp g c') → s f c c ≠ 0 ∧ (s f)⁻¹ c c ≠ 0) →
    (∀ c, X c → ¬ W c) → SuppOn X D → SuppOn W Z → D.det ≠ 0 → Z.det ≠ 0 →
    Z * D * lprod T s = lprod T s' → ∀ x y, x ≠ y → D x y = 0
  | [], _, _, X, W, D, Z, _, _, _, _, hXW, hD, hZ, _, _, h => by
    intro x y hxy
    by_cases hx : X x
    · have h1 : (Z * D) x y = D x y := hZ.mul_apply_left (hXW x hx) D y
      simp only [lprod_nil, mul_one] at h
      rw [← h1, h, Matrix.one_apply_ne hxy]
    · rw [(hD x hx).1 y, Matrix.one_apply_ne hxy]
  | f :: T, hs, hs', X, W, D, Z, hXT, hpw, hu, hnz, hXW, hD, hZ, hDd, hZd, h => by
    classical
    by_cases hsub : ∀ x y, X x → X y → x = y
    · intro x y hxy
      by_cases hx : X x
      · have hy : ¬ X y := fun hy ↦ hxy (hsub x y hx hy)
        rw [(hD y hy).2 x, Matrix.one_apply_ne hxy]
      · rw [(hD x hx).1 y, Matrix.one_apply_ne hxy]
    · push Not at hsub
      obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := hsub
      rw [List.pairwise_cons] at hpw
      obtain ⟨hpf, hpT⟩ := hpw
      have hsf := hs f List.mem_cons_self
      have hs'f := hs' f List.mem_cons_self
      have hP := suppOn_lprod (a := s) fun g hg ↦ (hs.of_cons g hg).1
      have hP' := suppOn_lprod (a := s') fun g hg ↦ (hs'.of_cons g hg).1
      have hPd := det_lprod_ne_zero (a := s) fun g hg ↦ (hs.of_cons g hg).2
      have hP'd := det_lprod_ne_zero (a := s') fun g hg ↦ (hs'.of_cons g hg).2
      rw [lprod_cons, lprod_cons] at h
      have hs'fu : IsUnit (s' f).det := isUnit_iff_ne_zero.mpr hs'f.2
      have hs'finv : (s' f)⁻¹ * s' f = 1 := Matrix.nonsing_inv_mul _ hs'fu
      by_cases hc : ∃ c₁, X c₁ ∧ supp f c₁
      · obtain ⟨c₁, hX1, hf1⟩ := hc
        have huf : ∀ c, X c → supp f c → c = c₁ := fun c hc hfc ↦
          hu f List.mem_cons_self c c₁ hc hX1 hfc hf1
        have hXT2 : ∀ c, X c ∧ c ≠ c₁ → Touched supp T c := by
          intro c ⟨hXc, hne⟩
          obtain ⟨g, hg, hgc⟩ := hXT c hXc
          rcases List.mem_cons.1 hg with rfl | hg
          · exact absurd (huf c hXc hgc) hne
          · exact ⟨g, hg, hgc⟩
        have hlater : ∃ g ∈ T, ∃ c', X c' ∧ supp g c' := by
          by_cases huc : u₀ = c₁
          · obtain ⟨g, hg, hgc⟩ := hXT2 v₀ ⟨hv₀, huc ▸ huv₀.symm⟩
            exact ⟨g, hg, v₀, hv₀, hgc⟩
          · obtain ⟨g, hg, hgc⟩ := hXT2 u₀ ⟨hu₀, huc⟩
            exact ⟨g, hg, u₀, hu₀, hgc⟩
        have hT1 : ¬ Touched supp T c₁ := fun ⟨g, hg, hgc⟩ ↦ hpf g hg c₁ hX1 ⟨hf1, hgc⟩
        have hnz1 := hnz [] f T rfl c₁ hX1 hf1 hlater
        have col : ∀ y, y ≠ c₁ → D y c₁ = 0 := by
          intro y hy
          by_cases hXy : X y
          · have e1 : (Z * D * (s f * lprod T s)) y c₁ = D y c₁ * s f c₁ c₁ := by
              rw [← mul_assoc, hP.mul_apply_right hT1, mul_assoc,
                hZ.mul_apply_left (hXW y hXy), Matrix.mul_apply, Finset.sum_eq_single c₁]
              · intro k _ hk
                by_cases hXk : X k
                · have : ¬ supp f k := fun h' ↦ hk (huf k hXk h')
                  rw [(hsf.1 k this).1 c₁, Matrix.one_apply_ne hk, mul_zero]
                · rw [(hD k hXk).2 y, Matrix.one_apply_ne fun h' ↦ hXk (by subst h'; exact hXy),
                    zero_mul]
              · simp
            have e2 : (s' f * lprod T s') y c₁ = 0 := by
              rw [hP'.mul_apply_right hT1]
              have : ¬ supp f y := fun h' ↦ hy (huf y hXy h')
              rw [(hs'f.1 y this).1 c₁, Matrix.one_apply_ne hy]
            rw [h, e2] at e1
            exact (mul_eq_zero.1 e1.symm).resolve_right hnz1.1
          · rw [(hD y hXy).1 c₁, Matrix.one_apply_ne hy]
        have hDinv := hD.inv hDd
        have rowInv : ∀ y, y ≠ c₁ → D⁻¹ c₁ y = 0 := by
          intro y hy
          by_cases hXy : X y
          · have hi := congrArg (fun M ↦ M⁻¹) h
            simp only [Matrix.mul_inv_rev] at hi
            have e1 : ((lprod T s)⁻¹ * (s f)⁻¹ * (D⁻¹ * Z⁻¹)) c₁ y =
                (s f)⁻¹ c₁ c₁ * D⁻¹ c₁ y := by
              rw [mul_assoc, (hP.inv hPd).mul_apply_left hT1, ← mul_assoc,
                (hZ.inv hZd).mul_apply_right (hXW y hXy), Matrix.mul_apply,
                Finset.sum_eq_single c₁]
              · intro k _ hk
                by_cases hXk : X k
                · have : ¬ supp f k := fun h' ↦ hk (huf k hXk h')
                  rw [((hsf.1.inv hsf.2) k this).2 c₁, Matrix.one_apply_ne (Ne.symm hk),
                    zero_mul]
                · rw [(hDinv k hXk).1 y,
                    Matrix.one_apply_ne fun h' ↦ hXk (by subst h'; exact hXy), mul_zero]
              · simp
            have e2 : ((lprod T s')⁻¹ * (s' f)⁻¹) c₁ y = 0 := by
              rw [(hP'.inv hP'd).mul_apply_left hT1]
              have : ¬ supp f y := fun h' ↦ hy (huf y hXy h')
              rw [((hs'f.1.inv hs'f.2) y this).2 c₁, Matrix.one_apply_ne (Ne.symm hy)]
            rw [hi, e2] at e1
            exact (mul_eq_zero.1 e1.symm).resolve_left hnz1.2
          · rw [(hDinv y hXy).2 c₁, Matrix.one_apply_ne (Ne.symm hy)]
        have hDD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hDd)
        have key : ∀ j, (D⁻¹ * D) c₁ j = D⁻¹ c₁ c₁ * D c₁ j := by
          intro j
          rw [Matrix.mul_apply, Finset.sum_eq_single c₁]
          · intro k _ hk; rw [rowInv k hk, zero_mul]
          · simp
        have d11 : D⁻¹ c₁ c₁ * D c₁ c₁ = 1 := by rw [← key, hDD, Matrix.one_apply_eq]
        have hd1 : D c₁ c₁ ≠ 0 := right_ne_zero_of_mul_eq_one d11
        have row : ∀ j, j ≠ c₁ → D c₁ j = 0 := by
          intro j hj
          have := key j
          rw [hDD, Matrix.one_apply_ne (Ne.symm hj)] at this
          exact (mul_eq_zero.1 this.symm).resolve_left (left_ne_zero_of_mul_eq_one d11)
        set u : ι → Kˣ := fun c ↦ if c = c₁ then Units.mk0 (D c₁ c₁) hd1 else 1 with hudef
        obtain ⟨D₂, hD₂def⟩ : ∃ D₂, D₂ = D * dg u⁻¹ := ⟨_, rfl⟩
        have hDeq : D = D₂ * dg u := by rw [hD₂def, mul_assoc, dg_inv_mul, mul_one]
        have hD₂ : SuppOn (fun c ↦ X c ∧ c ≠ c₁) D₂ := by
          intro c hc
          rw [hD₂def]
          by_cases hcc : c = c₁
          · subst hcc
            refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
            · rw [mul_dg_apply]
              by_cases hj : j = c
              · subst hj; simp [hudef, hd1]
              · rw [row j hj, zero_mul, Matrix.one_apply_ne (Ne.symm hj)]
            · rw [mul_dg_apply]
              by_cases hi : i = c
              · subst hi; simp [hudef, hd1]
              · rw [col i hi, zero_mul, Matrix.one_apply_ne hi]
          · have hXc : ¬ X c := fun h' ↦ hc ⟨h', hcc⟩
            refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
            · rw [mul_dg_apply, (hD c hXc).1 j]
              by_cases hj : c = j
              · subst hj; simp [hudef, hcc]
              · simp [Matrix.one_apply_ne hj]
            · rw [mul_dg_apply, (hD c hXc).2 i]
              simp [hudef, hcc]
        have hD₂d : D₂.det ≠ 0 := by
          rw [hD₂def, det_mul]; exact mul_ne_zero hDd (det_dg_ne_zero _)
        have hF : SuppOn (supp f) (dg u * s f) :=
          (suppOn_dg fun c hc ↦ by
            have : c ≠ c₁ := fun h' ↦ hc (by subst h'; exact hf1)
            simp [hudef, this]).mul hsf.1
        have hcomm : D₂ * (dg u * s f) = (dg u * s f) * D₂ :=
          hD₂.commute hF fun c hc hfc ↦ hc.2 (huf c hc.1 hfc)
        set Z₂ := (s' f)⁻¹ * Z * (dg u * s f) with hZ₂def
        have h2 : Z₂ * D₂ * lprod T s = lprod T s' := by
          have e : Z * D * (s f * lprod T s) = Z * (dg u * s f) * D₂ * lprod T s := by
            rw [hDeq]
            calc Z * (D₂ * dg u) * (s f * lprod T s)
                = Z * (D₂ * (dg u * s f)) * lprod T s := by simp only [mul_assoc]
              _ = Z * ((dg u * s f) * D₂) * lprod T s := by rw [hcomm]
              _ = Z * (dg u * s f) * D₂ * lprod T s := by simp only [mul_assoc]
          rw [h] at e
          rw [hZ₂def]
          calc (s' f)⁻¹ * Z * (dg u * s f) * D₂ * lprod T s
              = (s' f)⁻¹ * (Z * (dg u * s f) * D₂ * lprod T s) := by simp only [mul_assoc]
            _ = lprod T s' := by rw [← e, ← mul_assoc, hs'finv, one_mul]
        have hZ₂ : SuppOn (fun c ↦ W c ∨ supp f c) Z₂ :=
          (((hs'f.1.inv hs'f.2).mono fun _ h ↦ Or.inr h).mul (hZ.mono fun _ h ↦ Or.inl h)).mul
            (hF.mono fun _ h ↦ Or.inr h)
        have hZ₂d : Z₂.det ≠ 0 := by
          simp only [hZ₂def, det_mul]
          refine mul_ne_zero (mul_ne_zero ?_ hZd) (mul_ne_zero (det_dg_ne_zero _) hsf.2)
          exact isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hs'fu)
        have ih := diag_of_tail_tight s s' T hs.of_cons hs'.of_cons (fun c ↦ X c ∧ c ≠ c₁)
          (fun c ↦ W c ∨ supp f c) D₂ Z₂ hXT2 (hpT.imp fun h c hc ↦ h c hc.1)
          (fun g hg c c' hc hc' ↦ hu g (List.mem_cons_of_mem f hg) c c' hc.1 hc'.1)
          (fun p g q hT c hc hgc ⟨g', hg', c', hc', hg'c'⟩ ↦
            hnz (f :: p) g q (by rw [hT]; rfl) c hc.1 hgc ⟨g', hg', c', hc'.1, hg'c'⟩)
          (fun c hc h' ↦ h'.elim (hXW c hc.1) fun hfc ↦ hc.2 (huf c hc.1 hfc))
          hD₂ hZ₂ hD₂d hZ₂d h2
        intro x y hxy
        rw [hDeq, mul_dg_apply, ih x y hxy, zero_mul]
      · push Not at hc
        have hXT2 : ∀ c, X c → Touched supp T c := by
          intro c hXc
          obtain ⟨g, hg, hgc⟩ := hXT c hXc
          rcases List.mem_cons.1 hg with rfl | hg
          · exact absurd hgc (hc c hXc)
          · exact ⟨g, hg, hgc⟩
        have hcomm : D * s f = s f * D := hD.commute hsf.1 fun c hc' hfc ↦ hc c hc' hfc
        set Z₂ := (s' f)⁻¹ * Z * s f with hZ₂def
        have h2 : Z₂ * D * lprod T s = lprod T s' := by
          rw [hZ₂def]
          calc (s' f)⁻¹ * Z * s f * D * lprod T s
              = (s' f)⁻¹ * (Z * (D * s f) * lprod T s) := by rw [hcomm]; simp only [mul_assoc]
            _ = lprod T s' := by
              rw [show Z * (D * s f) * lprod T s = Z * D * (s f * lprod T s) by
                simp only [mul_assoc], h, ← mul_assoc, hs'finv, one_mul]
        have hZ₂ : SuppOn (fun c ↦ W c ∨ supp f c) Z₂ :=
          (((hs'f.1.inv hs'f.2).mono fun _ h ↦ Or.inr h).mul (hZ.mono fun _ h ↦ Or.inl h)).mul
            (hsf.1.mono fun _ h ↦ Or.inr h)
        have hZ₂d : Z₂.det ≠ 0 := by
          rw [hZ₂def, det_mul, det_mul]
          refine mul_ne_zero (mul_ne_zero ?_ hZd) hsf.2
          exact isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hs'fu)
        exact diag_of_tail_tight s s' T hs.of_cons hs'.of_cons X (fun c ↦ W c ∨ supp f c) D Z₂
          hXT2 hpT (fun g hg ↦ hu g (List.mem_cons_of_mem f hg))
          (fun p g q hT ↦ hnz (f :: p) g q (by rw [hT]; rfl))
          (fun c hc' h' ↦ h'.elim (hXW c hc') fun hfc ↦ hc c hc' hfc) hD hZ₂ hDd hZ₂d h2

/-- **Tightened peeling lemma:** uses `X = Touched supp H ∩ Touched supp T` and skips the nonzero
diagonal condition on any tail factor `f` that has no strictly later factor `g ∈ q` meeting
`Touched supp H`. -/
theorem chainLemma_append_tight {H T : List E} {Ω : (E → Matrix ι ι K) → Prop}
    (hH : ChainLemma supp H Ω) (hT : ChainLemma supp T Ω)
    (hgood : ∀ s, Ω s → GoodOn supp (H ++ T) s) (hnd : (H ++ T).Nodup)
    (hpw : T.Pairwise fun f g ↦ ∀ c, Touched supp H c → ¬ (supp f c ∧ supp g c))
    (hu : ∀ f ∈ T, ∀ c c', Touched supp H c → Touched supp H c' → supp f c → supp f c' →
      c = c')
    (hnz : ∀ s, Ω s → ∀ p f q, T = p ++ f :: q → ∀ c, Touched supp H c → supp f c →
      (∃ g ∈ q, ∃ c', Touched supp H c' ∧ supp g c') → s f c c ≠ 0 ∧ (s f)⁻¹ c c ≠ 0) :
    ChainLemma supp (H ++ T) Ω := by
  intro s s' hs hs' hp
  obtain ⟨gsH, gsT⟩ := goodOn_append.1 (hgood s hs)
  obtain ⟨gs'H, gs'T⟩ := goodOn_append.1 hs'
  rw [List.nodup_append] at hnd
  rw [lprod_append, lprod_append] at hp
  have hSd := det_lprod_ne_zero (a := s) fun e he ↦ (gsH e he).2
  have hS'd := det_lprod_ne_zero (a := s') fun e he ↦ (gs'H e he).2
  have hPd := det_lprod_ne_zero (a := s) fun e he ↦ (gsT e he).2
  have hS'u : IsUnit (lprod H s').det := isUnit_iff_ne_zero.mpr hS'd
  have hPu : IsUnit (lprod T s).det := isUnit_iff_ne_zero.mpr hPd
  set D := (lprod H s')⁻¹ * lprod H s with hDdef
  have hDP : 1 * D * lprod T s = lprod T s' := by
    rw [one_mul, hDdef, mul_assoc, ← hp, ← mul_assoc, Matrix.nonsing_inv_mul _ hS'u, one_mul]
  have hDH : SuppOn (Touched supp H) D :=
    ((suppOn_lprod fun e he ↦ (gs'H e he).1).inv hS'd).mul
      (suppOn_lprod fun e he ↦ (gsH e he).1)
  have hDT : SuppOn (Touched supp T) D := by
    have : D = lprod T s' * (lprod T s)⁻¹ := by
      rw [← hDP, one_mul, mul_assoc, Matrix.mul_nonsing_inv _ hPu, mul_one]
    rw [this]
    exact (suppOn_lprod fun e he ↦ (gs'T e he).1).mul
      ((suppOn_lprod fun e he ↦ (gsT e he).1).inv hPd)
  have hD : SuppOn (fun c ↦ Touched supp H c ∧ Touched supp T c) D := suppOn_inter hDH hDT
  have hDd : D.det ≠ 0 := by
    rw [hDdef, det_mul]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hS'u)) hSd
  have hdiag := diag_of_tail_tight s s' T gsT gs'T
    (fun c ↦ Touched supp H c ∧ Touched supp T c) (fun _ ↦ False) D 1
    (fun _ h ↦ h.2)
    (hpw.imp fun h c hc ↦ h c hc.1)
    (fun f hf c c' hc hc' ↦ hu f hf c c' hc.1 hc'.1)
    (fun p f q hT c hc hfc ⟨g, hg, c', hc', hgc'⟩ ↦
      hnz s hs p f q hT c hc.1 hfc ⟨g, hg, c', hc'.1, hgc'⟩)
    (fun _ _ h ↦ h) hD suppOn_one hDd (by simp) hDP
  have hDdiag : D = diagonal fun c ↦ D c c := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [hdiag x y hxy, diagonal_apply_ne _ hxy]
  have hdd : ∀ c, D c c ≠ 0 := by
    have := hDd
    rw [hDdiag, det_diagonal] at this
    exact fun c ↦ Finset.prod_ne_zero_iff.mp this c (Finset.mem_univ c)
  set δ : ι → Kˣ := fun c ↦ Units.mk0 (D c c) (hdd c) with hδ
  have hDδ : D = dg δ := by rw [hDdiag]; rfl
  have δH : ∀ c, ¬ Touched supp H c → δ c = 1 := fun c hc ↦ Units.ext (by
    simp [hδ, (hDH c hc).1 c])
  have δT : ∀ c, ¬ Touched supp T c → δ c = 1 := fun c hc ↦ Units.ext (by
    simp [hδ, (hDT c hc).1 c])
  obtain ⟨b, -, hbc⟩ := absorbR s' hnd.1 (fun e he ↦ (gs'H e he).1) δ⁻¹
    fun c hc ↦ by simp [δH c hc]
  have hbprod : lprod H b = lprod H s := by
    have := chain_prod hbc
    rw [dg_one, one_mul] at this
    calc lprod H b = lprod H b * dg δ⁻¹ * dg δ := by rw [mul_assoc, dg_inv_mul, mul_one]
      _ = lprod H s' * D := by rw [← this, hDδ]
      _ = lprod H s := by
        rw [hDdef, ← mul_assoc, Matrix.mul_nonsing_inv _ hS'u, one_mul]
  have cH := chain_trans (hH s b hs (good_of_chain gs'H hbc) hbprod) hbc
  obtain ⟨b', hb'c⟩ := absorbL s' hnd.2.1 δ⁻¹ fun c hc ↦ by simp [δT c hc]
  have hb'prod : lprod T b' = lprod T s := by
    have := chain_prod hb'c
    rw [dg_one, mul_one] at this
    rw [← this, ← hDP, one_mul, hDδ, ← mul_assoc, dg_inv_mul, one_mul]
  have cT := chain_trans (hT s b' hs (good_of_chain gs'T hb'c) hb'prod) hb'c
  simp only [one_mul, mul_one] at cH cT
  exact chain_append.2 ⟨δ⁻¹, cH, cT⟩

end TightChain

/-! ### The strictly larger peeling region `OmegaNPeel` for every `N` -/

section OmegaNPeel

variable {N : ℕ} {K : Type*} [Field K]

/-- **The tightened peeling region `OmegaNPeel`:**
compared to `GaugeClass4.NGlobal.OmegaN`, this drops ALL `ac`-conditions on edges `(a, N)`
(triangles with `t.c = N`) and ALL `bc`-conditions on the last edge `(N - 1, N)` (triangles with
`t.b = N - 1, t.c = N`).
* At `N = 3`, this has exact 6 conditions (recovering `GaugeClass.Omega6`!).
* At `N = 4`, this has 22 conditions (vs. 40 in `OmegaN`), leaving edges `(0, 1)`, `(0, 4)`,
  and `(3, 4)` completely unconstrained. -/
structure OmegaNPeel (s : Edge N → Matrix (Tri N) (Tri N) K) : Prop where
  supported : ∀ e, Supported e (s e)
  det_ne : ∀ e, (s e).det ≠ 0
  ac_ne : ∀ t : Tri N, t.1.2.2.val < N → s t.ac t t ≠ 0
  ac_inv_ne : ∀ t : Tri N, t.1.2.2.val < N → (s t.ac)⁻¹ t t ≠ 0
  bc_ne : ∀ t : Tri N, ¬ (t.1.2.1.val + 1 = N ∧ t.1.2.2.val = N) → s t.bc t t ≠ 0
  bc_inv_ne : ∀ t : Tri N, ¬ (t.1.2.1.val + 1 = N ∧ t.1.2.2.val = N) → (s t.bc)⁻¹ t t ≠ 0

theorem OmegaNPeel.goodN {s : Edge N → Matrix (Tri N) (Tri N) K} (h : OmegaNPeel s) : GoodN s :=
  fun e ↦ ⟨h.supported e, h.det_ne e⟩

/-- Every tuple in `OmegaN` lies in `OmegaNPeel`. -/
theorem omegaN_imp_omegaNPeel {s : Edge N → Matrix (Tri N) (Tri N) K} (h : OmegaN s) :
    OmegaNPeel s :=
  ⟨h.supported, h.det_ne, fun t _ ↦ h.ac_ne t, fun t _ ↦ h.ac_inv_ne t,
   fun t _ ↦ h.bc_ne t, fun t _ ↦ h.bc_inv_ne t⟩

/-- The chain lemma for the star of `m` from `j` on, using only `OmegaNPeel`. -/
theorem chainLemma_starFrom_peel (m : ℕ) : ∀ d j, N + 1 ≤ j + d →
    ChainLemma Contains (starFrom N m j) (OmegaNPeel (K := K))
  | 0, j, hj => by
    rw [starFrom_eq_nil (by omega)]
    exact chainLemma_nil _
  | d + 1, j, hj => by
    by_cases hjN : N + 1 ≤ j
    · rw [starFrom_eq_nil hjN]
      exact chainLemma_nil _
    rw [starFrom_split]
    have hsub := allEdges_pairwise (N := N)
    refine chainLemma_append_tight ?_ (chainLemma_starFrom_peel m d (j + 1) (by omega))
      (fun s hs ↦ hs.goodN.goodOn _) ?_ ?_ ?_ ?_
    · refine chainLemma_of_subsingleton _ (allEdges_nodup.filter _) fun e he f hf ↦ ?_
      rw [mem_single] at he hf
      exact Edge.ext_iff'.2 ⟨by omega, by omega⟩
    · rw [← starFrom_split]
      exact allEdges_nodup.filter _
    · refine (hsub.filter _).imp_of_mem fun {f g} hf hg hfg c ⟨e, he, hec⟩ ⟨hfc, hgc⟩ ↦ ?_
      rw [mem_starFrom] at hf hg
      rw [mem_single] at he
      have h₁ := tri_of_single hec he.1 he.2 hfc hf.1 hf.2
      have h₂ := tri_of_single hec he.1 he.2 hgc hg.1 hg.2
      unfold LexLt at hfg
      omega
    · intro f hf c c' ⟨e, he, hec⟩ ⟨e', he', hec'⟩ hfc hfc'
      rw [mem_starFrom] at hf
      rw [mem_single] at he he'
      have h₁ := tri_of_single hec he.1 he.2 hfc hf.1 hf.2
      have h₂ := tri_of_single hec' he'.1 he'.2 hfc' hf.1 hf.2
      exact tri_ext (by omega) (by omega) (by omega)
    · intro s hs p f q hsplit c ⟨e, he, hec⟩ hfc ⟨g, hg, _, _, _⟩
      have hf : f ∈ starFrom N m (j + 1) := by rw [hsplit]; simp
      have hg' : g ∈ starFrom N m (j + 1) := by rw [hsplit]; simp [hg]
      have hlt : LexLt f g := by
        have hpw : (starFrom N m (j + 1)).Pairwise LexLt := hsub.filter _
        rw [hsplit] at hpw
        exact (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 g hg
      rw [mem_starFrom] at hf hg'
      rw [mem_single] at he
      have h₁ := tri_of_single hec he.1 he.2 hfc hf.1 hf.2
      have hgh := g.hi_le
      unfold LexLt at hlt
      have hc_lt : c.1.2.2.val < N := by omega
      obtain rfl : f = c.ac := Edge.ext_iff'.2 ⟨show f.lo = c.1.1.val by omega,
        show f.hi = c.1.2.2.val by omega⟩
      exact ⟨hs.ac_ne c hc_lt, hs.ac_inv_ne c hc_lt⟩

/-- The chain lemma for `edgesFrom N m`, using only `OmegaNPeel`. -/
theorem chainLemma_edgesFrom_peel : ∀ d m, N + 1 ≤ m + d →
    ChainLemma Contains (edgesFrom N m) (OmegaNPeel (K := K))
  | 0, m, hm => by
    rw [edgesFrom_eq_nil (by omega)]
    exact chainLemma_nil _
  | d + 1, m, hm => by
    by_cases hmN : N + 1 ≤ m
    · rw [edgesFrom_eq_nil hmN]
      exact chainLemma_nil _
    rw [edgesFrom_split]
    have hsub := allEdges_pairwise (N := N)
    refine chainLemma_append_tight (chainLemma_starFrom_peel m (N + 1) (m + 1) (by omega))
      (chainLemma_edgesFrom_peel d (m + 1) (by omega)) (fun s hs ↦ hs.goodN.goodOn _) ?_ ?_ ?_ ?_
    · rw [← edgesFrom_split]
      exact allEdges_nodup.filter _
    · refine (hsub.filter _).imp_of_mem fun {f g} hf hg hfg c ⟨e, he, hec⟩ ⟨hfc, hgc⟩ ↦ ?_
      rw [mem_edgesFrom] at hf hg
      rw [mem_starFrom] at he
      have h₁ := tri_of_star hec he.1 hfc hf
      have h₂ := tri_of_star hec he.1 hgc hg
      unfold LexLt at hfg
      omega
    · intro f hf c c' ⟨e, he, hec⟩ ⟨e', he', hec'⟩ hfc hfc'
      rw [mem_edgesFrom] at hf
      rw [mem_starFrom] at he he'
      have h₁ := tri_of_star hec he.1 hfc hf
      have h₂ := tri_of_star hec' he'.1 hfc' hf
      exact tri_ext (by omega) (by omega) (by omega)
    · intro s hs p f q hsplit c ⟨e, he, hec⟩ hfc ⟨g, hg, _, _, _⟩
      have hf : f ∈ edgesFrom N (m + 1) := by rw [hsplit]; simp
      have hlt : LexLt f g := by
        have hpw : (edgesFrom N (m + 1)).Pairwise LexLt := hsub.filter _
        rw [hsplit] at hpw
        exact (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 g hg
      rw [mem_edgesFrom] at hf
      rw [mem_starFrom] at he
      have h₁ := tri_of_star hec he.1 hfc hf
      have hgl := g.lo_lt_hi
      have hgh := g.hi_le
      unfold LexLt at hlt
      have hnotlast : ¬ (c.1.2.1.val + 1 = N ∧ c.1.2.2.val = N) := by omega
      obtain rfl : f = c.bc := Edge.ext_iff'.2 ⟨show f.lo = c.1.2.1.val by omega,
        show f.hi = c.1.2.2.val by omega⟩
      exact ⟨hs.bc_ne c hnotlast, hs.bc_inv_ne c hnotlast⟩

/-- **Tightened chain lemma for all edges, every `N`.** -/
theorem chainLemma_allEdges_peel : ChainLemma Contains (allEdges N) (OmegaNPeel (K := K)) := by
  rw [← edgesFrom_zero]
  exact chainLemma_edgesFrom_peel (N + 1) 0 (by omega)

/-- **Tightened global gauge lemma, every `N`:** on the strictly larger region `OmegaNPeel`,
every tuple of supported invertible factors with the same canonical product lies in one orbit
of the triangle torus `torusAction N K`. -/
theorem gaugeLemmaOn_torus_peel : GaugeLemmaOn (torusAction N K) OmegaNPeel GoodN := by
  intro s t hs ht hp
  rw [tupleProduct_eq_lprod fun e ↦ (ht e).1, tupleProduct_eq_lprod hs.supported] at hp
  exact exists_tact_of_chain hs.goodN ht (chainLemma_allEdges_peel s t hs (ht.goodOn _) hp)

/-- `OmegaNPeel` is invariant under the triangle torus action. -/
theorem omegaNPeel_tact {s : Edge N → Matrix (Tri N) (Tri N) K} (hs : OmegaNPeel s)
    (g : TGauge N K) : OmegaNPeel (tact g s) := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [tact_apply]
    exact supported_iff.2 (suppOn_sandwich (supported_iff.1 (hs.supported e)) fun c hc ↦ by
      rw [lmul_of_not hc, rmul_of_not hc]; simp)
  · rw [tact_apply, det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (det_dg_ne_zero _) (hs.det_ne e)) (det_dg_ne_zero _)
  · rw [tact_apply, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.ac_ne t ht)) (Units.ne_zero _)
  · rw [tact_inv, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.ac_inv_ne t ht)) (Units.ne_zero _)
  · rw [tact_apply, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.bc_ne t ht)) (Units.ne_zero _)
  · rw [tact_inv, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.bc_inv_ne t ht)) (Units.ne_zero _)

theorem omegaNPeel_tact_iff {s : Edge N → Matrix (Tri N) (Tri N) K} (g : TGauge N K) :
    OmegaNPeel (tact g s) ↔ OmegaNPeel s := by
  refine ⟨fun h ↦ ?_, fun h ↦ omegaNPeel_tact h g⟩
  have := omegaNPeel_tact h g⁻¹
  rwa [show tact g⁻¹ (tact g s) = s from (torusAction N K).act_inv_act g s] at this

/-! ### Strict inclusion `OmegaN ⊊ OmegaNPeel` for every `N ≥ 3` -/

/-- The swap permutation matrix on two coordinates `t₁ ≠ t₂` (equals `1` everywhere else). -/
def swapMat {ι : Type*} [DecidableEq ι] (t₁ t₂ : ι) : Matrix ι ι K :=
  Matrix.of fun i j ↦
    if i = t₁ then (if j = t₂ then 1 else 0)
    else if i = t₂ then (if j = t₁ then 1 else 0)
    else (1 : Matrix ι ι K) i j

theorem swapMat_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {t₁ t₂ : ι} (hne : t₁ ≠ t₂) :
    (swapMat (K := K) t₁ t₂) * swapMat t₁ t₂ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply]
  by_cases hi1 : i = t₁
  · subst hi1
    rw [Finset.sum_eq_single t₂]
    · simp [hne.symm, Matrix.one_apply, eq_comm]
    · intro k _ hk; simp [hk]
    · simp
  · by_cases hi2 : i = t₂
    · subst hi2
      rw [Finset.sum_eq_single t₁]
      · simp [hi1, Matrix.one_apply, eq_comm]
      · intro k _ hk; simp [hi1, hk]
      · simp
    · rw [Finset.sum_eq_single i]
      · simp [hi1, hi2, Matrix.one_apply]
      · intro k _ hk; simp [hi1, hi2, Matrix.one_apply_ne (Ne.symm hk)]
      · simp

theorem swapMat_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {t₁ t₂ : ι} (hne : t₁ ≠ t₂) :
    (swapMat (K := K) t₁ t₂).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (swapMat_mul_self (K := K) hne)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem swapMat_supported {e : Edge N} {t₁ t₂ : Tri N} (h₁ : Contains e t₁) (h₂ : Contains e t₂) :
    Supported e (swapMat (K := K) t₁ t₂) := by
  intro i j hij
  simp only [swapMat, Matrix.of_apply]
  split_ifs with hi1 hj2 hi2 hj1
  · subst hi1 hj2; exact absurd ⟨h₁, h₂⟩ hij
  · subst hi1; exact (Matrix.one_apply_ne fun h ↦ by subst h; exact hij ⟨h₁, h₁⟩).symm
  · subst hi2 hj1; exact absurd ⟨h₂, h₁⟩ hij
  · subst hi2; exact (Matrix.one_apply_ne fun h ↦ by subst h; exact hij ⟨h₂, h₂⟩).symm
  · rfl

/-- **Non-sharpness of `OmegaN` for EVERY `N ≥ 3`:** there exists a tuple `s` in `OmegaNPeel`
(hence its canonical-product fibre is a single triangle-torus orbit!) that does NOT lie in
`OmegaN`. Witness: put a transposition block on the last edge `(N - 1, N)` and `1` everywhere
else. -/
theorem exists_omegaNPeel_not_omegaN {N : ℕ} (hN : 3 ≤ N) :
    ∃ s : Edge N → Matrix (Tri N) (Tri N) K, OmegaNPeel s ∧ ¬ OmegaN s := by
  let eLast : Edge N := ⟨(⟨N - 1, by omega⟩, ⟨N, by omega⟩), by simp [Fin.lt_def]; omega⟩
  let t₁ : Tri N := ⟨(⟨0, by omega⟩, ⟨N - 1, by omega⟩, ⟨N, by omega⟩),
    by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
  let t₂ : Tri N := ⟨(⟨1, by omega⟩, ⟨N - 1, by omega⟩, ⟨N, by omega⟩),
    by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
  have hne : t₁ ≠ t₂ := by
    intro h
    have := congrArg (fun t : Tri N ↦ t.1.1.val) h
    simp [t₁, t₂] at this
  have hc1 : Contains eLast t₁ := Or.inr (Or.inr (Edge.ext_iff'.2 ⟨rfl, rfl⟩))
  have hc2 : Contains eLast t₂ := Or.inr (Or.inr (Edge.ext_iff'.2 ⟨rfl, rfl⟩))
  let s : Edge N → Matrix (Tri N) (Tri N) K := fun e ↦
    if e = eLast then swapMat t₁ t₂ else 1
  refine ⟨s, ⟨fun e ↦ ?_, fun e ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩, fun hΩ ↦ ?_⟩
  · dsimp only [s]; split_ifs with h
    · subst h; exact swapMat_supported hc1 hc2
    · intro _ _ _; rfl
  · dsimp only [s]; split_ifs
    · exact swapMat_det_ne_zero hne
    · simp
  · have hne_e : t.ac ≠ eLast := by
      intro h
      have := (Edge.ext_iff'.1 h).2
      simp only [Tri.ac, Edge.hi, eLast] at this
      omega
    simp [s, hne_e]
  · have hne_e : t.ac ≠ eLast := by
      intro h
      have := (Edge.ext_iff'.1 h).2
      simp only [Tri.ac, Edge.hi, eLast] at this
      omega
    simp [s, hne_e]
  · have hne_e : t.bc ≠ eLast := by
      intro h
      have h1 := (Edge.ext_iff'.1 h).1
      have h2 := (Edge.ext_iff'.1 h).2
      simp only [Tri.bc, Edge.lo, Edge.hi, eLast] at h1 h2
      exact ht ⟨by omega, h2⟩
    simp [s, hne_e]
  · have hne_e : t.bc ≠ eLast := by
      intro h
      have h1 := (Edge.ext_iff'.1 h).1
      have h2 := (Edge.ext_iff'.1 h).2
      simp only [Tri.bc, Edge.lo, Edge.hi, eLast] at h1 h2
      exact ht ⟨by omega, h2⟩
    simp [s, hne_e]
  · have hbc : s t₁.bc t₁ t₁ ≠ 0 := hΩ.bc_ne t₁
    have hte : t₁.bc = eLast := Edge.ext_iff'.2 ⟨rfl, rfl⟩
    rw [hte] at hbc
    simp [s, swapMat, hne] at hbc

/-! ### Explicit edge characterization at `N = 3` and `N = 4` -/

/-- At `N = 3`, `OmegaNPeel` puts conditions ONLY on edges `(0, 2)`, `(1, 2)`, and `(1, 3)`
(the exact 6 conditions of `GaugeClass.Omega6`!). Edges `(0, 1)`, `(0, 3)`, `(2, 3)` are
completely unconstrained. -/
theorem omega3Peel_constrained_edges (t : Tri 3) :
    (t.1.2.2.val < 3 → t.ac = ⟨(0, 2), by decide⟩) ∧
    (¬ (t.1.2.1.val + 1 = 3 ∧ t.1.2.2.val = 3) →
      t.bc = ⟨(1, 2), by decide⟩ ∨ t.bc = ⟨(1, 3), by decide⟩) := by
  revert t; decide

/-- At `N = 4`, the three edges `(0, 1)`, `(0, 4)`, and `(3, 4)` carry NO diagonal conditions
in `OmegaNPeel`: every `ac`-condition with `t.c < 4` and every `bc`-condition with
`t.bc ≠ (3, 4)` avoids `(0, 1)`, `(0, 4)`, and `(3, 4)`. -/
theorem omega4Peel_unconstrained_edges (t : Tri 4) :
    (t.1.2.2.val < 4 →
      t.ac ≠ ⟨(0, 1), by decide⟩ ∧ t.ac ≠ ⟨(0, 4), by decide⟩ ∧ t.ac ≠ ⟨(3, 4), by decide⟩) ∧
    (¬ (t.1.2.1.val + 1 = 4 ∧ t.1.2.2.val = 4) →
      t.bc ≠ ⟨(0, 1), by decide⟩ ∧ t.bc ≠ ⟨(0, 4), by decide⟩ ∧ t.bc ≠ ⟨(3, 4), by decide⟩) := by
  revert t; decide

end OmegaNPeel

end IntegrableSystems.Simplex.OP6HigherN
