module

public import IntegrableSystems.Simplex.OP6HigherN.ShapeAArbitraryDeg
public import IntegrableSystems.Simplex.OP6HigherN.ShapeABaseInertness
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Complete No-Go and Decoupling Theorems for Positive-Dimensional `B`-Fibre `ShapeA` Classes

Complementing `ShapeACocycle.lean` (conserved-`e` lifts), `ShapeABaseInertness.lean` (inertness of
all failing birational `2 × 2` bases), and `ShapeAArbitraryDeg.lean` (`a1LowerTri` and `a1Full`),
this file rules out genuine two-sided birational 4-label coupling across **every** remaining
positive-dimensional local `B`-fibre `2 × 2` class inside `ShapeA`:

1. **2-Variable Algebraic Curve Lemma (`exists_second_zero_avoiding`):**
   over every algebraically closed field `K` (arbitrary characteristic), if `P, Q ∈ (K[x])[y]`
   satisfy `P(a, b) = 0` and `Q(a, b) ≠ 0`, then there exists `(x, y) ≠ (a, b)` with
   `P(x, y) = 0` and `Q(x, y) ≠ 0`.
2. **Unified 3-dim-fibre ambient group no-go (ALL 5 groups, arbitrary-degree polynomial `e`):**
   using `exists_second_zero_avoiding` and the 3-parameter `GL₂` local fibre scaling
   `scale3`, NO polynomial `e` of ANY degree gives generically unique outputs in:
   - **Full `GL₂`** (`gl2Full_poly_not_generically_unique`),
   - **Lower Borel `B₂ᵀ`** (`lowerBorel_poly_not_generically_unique`),
   - **Upper Borel `B₂`** (`upperBorel_poly_not_generically_unique`),
   - **Full Diagonal** (`diagFull_poly_not_generically_unique`),
   - **Full Antidiagonal** (`antiDiagFull_poly_not_generically_unique`).
3. **Exact transpose and anti-transpose mirrors of `a1LowerTri` and `a1Full`:**
   - `a1UpperTri_poly_not_birational` (via `localEquation4_transpose_iff`),
   - `shapeA'_d1LowerTri_poly_not_birational`, `shapeA'_d1UpperTri_poly_not_birational`,
     `shapeA'_d1Full_poly_not_generically_unique` (via `localEquation4_antiTranspose_iff`).
4. **Integral-Domain Decoupling Lemma and complete `d = 1` / `SL₂` / `{det B = a}` / `{det B = d}`
   no-coupling theorems:**
   - `d1LowerTri`, `d1UpperTri`, `d1Full`: `e(v) = e(y)` is independent of `t`, so NO polynomial `e`
     produces a generically unique local map in which `(u, v, w)` depends on `t`.
   - `SL2LowerTri` and `SL2Full`: `det B(r) = 1 ↔ e(u) * e(v) = e(x) * e(y)` is independent of `t`.
     If `e(u(s)) * e(v(s))` is independent of the 1-dim fibre parameter `s`, `e` has single weight
     `(m, 0)` on `SL₂` and `s ↦ -s` (or free `s`) refutes generic uniqueness over every infinite
     field of char `≠ 2`; otherwise, every generically unique output map has `(u, v, w)` strictly
     independent of `t` (zero backward coupling).
   - `{det B = a}` (`det B(r) = a(r) ↔ e(v) = e(y)`) and `{det B = d}` (`det B(r) = d(r) ↔ e(u) = e(x)`):
     NO polynomial `e` yields a generically unique local map where `(u, v, w)` depends on `t`
     (and the sharp positive witness `e = a` on `{det B = a}` conserves `e` on all 4 slots).
5. **Monomial antidiagonal curves (`B(t) = [[0, t], [t^k, 0]]`, `e(t) = t^m`, `k, m ∈ ℤ`):**
   over every infinite field with `2 ≠ 0`, generic solvability with `m ≠ 0` forces `m ≠ -1` and
   `k = -(m + 1)`, and then `(u, v, w, r) ↦ (-u, v, -w, (-1)^m r)` (using evenness of `m (m + 1)`)
   refutes generic uniqueness (`monomial_antidiag_not_generically_unique`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN.ShapeAFibreNoGo

open Matrix MvPolynomial
open IntegrableSystems.Simplex
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge (LocalEquation)
open IntegrableSystems.Simplex.GroupTetrahedronMaps (emb12 emb13 emb23)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.SGaugeN4.Obstruction (IsShapeA IsShapeA' topLeft botRight)
open IntegrableSystems.Simplex.SGaugeN4.ZeroPatternClassification (antiTranspose revQuad
  localEquation4_transpose_iff localEquation4_antiTranspose_iff)
open IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure (shapeA_localEquation4_iff
  a1LowerTriBlock a1Full2)
open IntegrableSystems.Simplex.OP6HigherN.ShapeAArbitraryDeg (eval2 exists_eval_ne_zero
  a1LowerTri_poly_not_birational a1FullBlock a1Full_poly_not_generically_unique)
open IntegrableSystems.Simplex.OP6HigherN.ShapeABaseInertness (mkShapeA mkShapeA_isShapeA
  topLeft_mkShapeA mkShapeA_22 tlrScale tlrScale_det shapeA_tlr_scaling_of_localEquation4)

/-! ### Part 1: 2-Variable Algebraic Curve Lemma over Algebraically Closed Fields -/

section AlgebraicCurveLemma

variable {K : Type*} [Field K]

/-- Evaluate `F : Polynomial (Polynomial K)` at `(x, y) : K × K` (first variable `x`, second `y`). -/
noncomputable def eval2P (x y : K) : Polynomial (Polynomial K) →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom x) y

@[simp] theorem eval2P_C (x y : K) (p : Polynomial K) :
    eval2P x y (Polynomial.C p) = p.eval x := by
  simp [eval2P]

@[simp] theorem eval2P_X (x y : K) : eval2P x y Polynomial.X = y := by
  simp [eval2P]

theorem eval2P_eq_eval_map (x y : K) (F : Polynomial (Polynomial K)) :
    eval2P x y F = (F.map (Polynomial.evalRingHom x)).eval y := by
  simp [eval2P, Polynomial.eval_map]

/-- Embed `Polynomial (Polynomial K)` into `Polynomial (RatFunc K)` coefficientwise. -/
noncomputable def toRatPoly : Polynomial (Polynomial K) →+* Polynomial (RatFunc K) :=
  Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K))

theorem toRatPoly_injective : Function.Injective (toRatPoly (K := K)) :=
  Polynomial.map_injective _ (RatFunc.algebraMap_injective K)

/-- Iteratively divide out `gcd f g` in the Euclidean domain `Polynomial (RatFunc K)` until coprime. -/
noncomputable def stripGCD :
    ℕ → Polynomial (RatFunc K) → Polynomial (RatFunc K) → Polynomial (RatFunc K)
  | 0, f, _ => f
  | n + 1, f, g => by
      classical
      exact if (EuclideanDomain.gcd f g).natDegree = 0 then f
      else stripGCD n (f / EuclideanDomain.gcd f g) g

private theorem stripGCD_spec (n : ℕ) (f g : Polynomial (RatFunc K))
    (hf : f ≠ 0) (hdeg : f.natDegree ≤ n) :
    ∃ h : Polynomial (RatFunc K),
      f = stripGCD n f g * h ∧ h ∣ g ^ n ∧ IsCoprime (stripGCD n f g) g := by
  classical
  induction n generalizing f with
  | zero =>
    have hf0 : f.natDegree = 0 := Nat.le_zero.mp hdeg
    have hunit : IsUnit f := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h0; apply hf; rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, h0, map_zero]))
    obtain ⟨u, hu⟩ := hunit
    exact ⟨1, by simp [stripGCD], one_dvd _, ⟨↑u⁻¹, 0, by simp [stripGCD, ← hu]⟩⟩
  | succ n ih =>
    unfold stripGCD
    set d := EuclideanDomain.gcd f g
    by_cases hd0 : d.natDegree = 0
    · simp only [hd0, ↓reduceIte]
      have hd_ne : d ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f g))
      have hdu : IsUnit d := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0; apply hd_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]))
      have hcop : IsCoprime f g := by
        obtain ⟨u, hu⟩ := hdu
        refine ⟨EuclideanDomain.gcdA f g * (u⁻¹ : (Polynomial (RatFunc K))ˣ),
          EuclideanDomain.gcdB f g * (u⁻¹ : (Polynomial (RatFunc K))ˣ), ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
        calc EuclideanDomain.gcdA f g * ↑u⁻¹ * f + EuclideanDomain.gcdB f g * ↑u⁻¹ * g
            = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * ↑u⁻¹ := by ring
          _ = d * ↑u⁻¹ := by rw [← hbez]
          _ = (u : Polynomial (RatFunc K)) * ↑u⁻¹ := by rw [hu]
          _ = 1 := Units.mul_inv u
      exact ⟨1, by simp, one_dvd _, hcop⟩
    · simp only [hd0, ↓reduceIte]
      have hd_dvd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f g
      have hd_dvd_g : d ∣ g := EuclideanDomain.gcd_dvd_right f g
      have hd_ne : d ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ hd_dvd_f))
      have hmul : d * (f / d) = f := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_f
      have hfd_ne : f / d ≠ 0 := fun h0 ↦ hf (by rw [← hmul, h0, mul_zero])
      have hnd : f.natDegree = d.natDegree + (f / d).natDegree := by
        have h := Polynomial.natDegree_mul hd_ne hfd_ne
        rwa [hmul] at h
      have hfd_deg : (f / d).natDegree ≤ n := by omega
      obtain ⟨h', hmul', hdvd', hcop'⟩ := ih (f / d) hfd_ne hfd_deg
      refine ⟨d * h', ?_, ?_, hcop'⟩
      · calc f = d * (f / d) := hmul.symm
          _ = d * (stripGCD n (f / d) g * h') := congrArg (d * ·) hmul'
          _ = stripGCD n (f / d) g * (d * h') := by ring
      · rw [pow_succ']
        exact mul_dvd_mul hd_dvd_g hdvd'

/-- Clear denominators of `f : Polynomial (RatFunc K)` by multiplying by a nonzero `c : Polynomial K`. -/
private theorem clearDenom (f : Polynomial (RatFunc K)) :
    ∃ c : Polynomial K, c ≠ 0 ∧ ∃ f₀ : Polynomial (Polynomial K),
      toRatPoly f₀ = Polynomial.C (algebraMap (Polynomial K) (RatFunc K) c) * f := by
  classical
  let c : Polynomial K := ∏ i ∈ f.support, (f.coeff i).denom
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (f.coeff i)
  let coef : ℕ → Polynomial K := fun i ↦
    if i ∈ f.support then (f.coeff i).num * (c / (f.coeff i).denom) else 0
  let f₀ : Polynomial (Polynomial K) := ∑ i ∈ f.support, Polynomial.monomial i (coef i)
  refine ⟨c, hc, f₀, ?_⟩
  ext i
  have hf0i : f₀.coeff i = coef i := by
    simp only [f₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ f.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hnot; exact absurd hi hnot
    · have hcoef : coef i = 0 := by simp only [coef, hi, ↓reduceIte]
      rw [hcoef]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [hji]
  simp only [toRatPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul, hf0i]
  by_cases hi : i ∈ f.support
  · simp only [coef, hi, ↓reduceIte, map_mul]
    have hd_dvd : (f.coeff i).denom ∣ c := Finset.dvd_prod_of_mem _ hi
    have hmul_c : (f.coeff i).denom * (c / (f.coeff i).denom) = c :=
      EuclideanDomain.mul_div_cancel' (RatFunc.denom_ne_zero _) hd_dvd
    have hcd : algebraMap (Polynomial K) (RatFunc K) (f.coeff i).denom ≠ 0 :=
      mt (fun h ↦ RatFunc.algebraMap_injective K (by simpa using h)) (RatFunc.denom_ne_zero _)
    have hnd := RatFunc.num_div_denom (f.coeff i)
    conv_rhs => rw [← hnd]
    have h1 : algebraMap (Polynomial K) (RatFunc K) c =
        algebraMap (Polynomial K) (RatFunc K) (f.coeff i).denom *
          algebraMap (Polynomial K) (RatFunc K) (c / (f.coeff i).denom) := by
      rw [← map_mul, hmul_c]
    rw [h1]
    field_simp [hcd]
  · simp only [coef, hi, ↓reduceIte, map_zero]
    have hf0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hf0, mul_zero]

/-- Factor out the maximal power of `C (X - C a)` from a nonzero `F : Polynomial (Polynomial K)`. -/
private theorem stripLinear (a : K) (F : Polynomial (Polynomial K)) (hF : F ≠ 0) :
    ∃ (k : ℕ) (F₁ : Polynomial (Polynomial K)),
      F = Polynomial.C ((Polynomial.X - Polynomial.C a) ^ k) * F₁ ∧
      F₁.map (Polynomial.evalRingHom a) ≠ 0 := by
  classical
  -- Strong induction on M(F) = ∑ i ∈ F.support, (F.coeff i).natDegree
  suffices ∀ (m : ℕ) (G : Polynomial (Polynomial K)), G ≠ 0 →
      (∑ i ∈ G.support, (G.coeff i).natDegree) ≤ m →
      ∃ (k : ℕ) (G₁ : Polynomial (Polynomial K)),
        G = Polynomial.C ((Polynomial.X - Polynomial.C a) ^ k) * G₁ ∧
        G₁.map (Polynomial.evalRingHom a) ≠ 0 from
    this _ F hF le_rfl
  intro m
  induction m with
  | zero =>
    intro G hG hm
    refine ⟨0, G, by simp, ?_⟩
    intro hmap
    apply hG
    apply AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    have hci : (G.coeff i).eval a = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff i) hmap
      simpa [Polynomial.coeff_map] using this
    by_cases hi : i ∈ G.support
    · have hle0 : (G.coeff i).natDegree = 0 := by
        have h1 : (G.coeff i).natDegree ≤ ∑ j ∈ G.support, (G.coeff j).natDegree :=
          Finset.single_le_sum (f := fun j ↦ (G.coeff j).natDegree) (fun _ _ ↦ Nat.zero_le _) hi
        omega
      have hc0 := Polynomial.eq_C_of_natDegree_eq_zero hle0
      rw [hc0, Polynomial.eval_C] at hci
      rw [hc0, hci, map_zero, Polynomial.coeff_zero]
    · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]
  | succ m ih =>
    intro G hG hm
    by_cases hmap : G.map (Polynomial.evalRingHom a) ≠ 0
    · exact ⟨0, G, by simp, hmap⟩
    · push Not at hmap
      let lin : Polynomial K := Polynomial.X - Polynomial.C a
      have hlin_ne : lin ≠ 0 := Polynomial.X_sub_C_ne_zero a
      have hdvd : ∀ i, lin ∣ G.coeff i := fun i ↦ by
        rw [Polynomial.dvd_iff_isRoot]
        have := congrArg (fun p : Polynomial K ↦ p.coeff i) hmap
        simpa [Polynomial.coeff_map] using this
      let G' : Polynomial (Polynomial K) := ∑ i ∈ G.support, Polynomial.monomial i (G.coeff i / lin)
      have hG'_coeff : ∀ i, G'.coeff i = G.coeff i / lin := fun i ↦ by
        simp only [G', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hi : i ∈ G.support
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hnot; exact absurd hi hnot
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.notMem_support_iff.mp hi, EuclideanDomain.zero_div]
          · intro j hj; have hji : j ≠ i := fun h ↦ hi (h ▸ hj); simp [hji]
      have hG_eq : G = Polynomial.C lin * G' := by
        ext i
        rw [Polynomial.coeff_C_mul, hG'_coeff, EuclideanDomain.mul_div_cancel' hlin_ne (hdvd i)]
      have hG'_ne : G' ≠ 0 := fun h0 ↦ hG (by rw [hG_eq, h0, mul_zero])
      have hsup : G'.support ⊆ G.support := by
        intro i hi
        rw [Polynomial.mem_support_iff, hG'_coeff] at hi
        rw [Polynomial.mem_support_iff]
        intro h0; rw [h0, EuclideanDomain.zero_div] at hi; exact hi rfl
      have hstrict : ∑ i ∈ G'.support, (G'.coeff i).natDegree <
          ∑ i ∈ G.support, (G.coeff i).natDegree := by
        have hlt_each : ∀ i ∈ G'.support, (G'.coeff i).natDegree < (G.coeff i).natDegree := by
          intro i hi
          have hgi_ne : G'.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
          have hmul : G.coeff i = lin * G'.coeff i := by
            rw [hG'_coeff, EuclideanDomain.mul_div_cancel' hlin_ne (hdvd i)]
          rw [hmul, Polynomial.natDegree_mul hlin_ne hgi_ne, Polynomial.natDegree_X_sub_C]
          omega
        calc ∑ i ∈ G'.support, (G'.coeff i).natDegree
            < ∑ i ∈ G'.support, (G.coeff i).natDegree :=
              Finset.sum_lt_sum_of_nonempty (Polynomial.support_nonempty.mpr hG'_ne) hlt_each
          _ ≤ ∑ i ∈ G.support, (G.coeff i).natDegree :=
              Finset.sum_le_sum_of_subset hsup
      obtain ⟨k, G₁, hG'eq, hG1map⟩ := ih G' hG'_ne (by omega)
      refine ⟨k + 1, G₁, ?_, hG1map⟩
      rw [hG_eq, hG'eq, ← mul_assoc, ← map_mul, pow_succ']

/-- **2-Variable Algebraic Curve Lemma:** over every algebraically closed field `K`,
if `P, Q ∈ (K[x])[y]` satisfy `P(a, b) = 0` and `Q(a, b) ≠ 0`, then there exists `(x, y) ≠ (a, b)`
with `P(x, y) = 0` and `Q(x, y) ≠ 0`! -/
theorem exists_second_zero_avoiding [IsAlgClosed K]
    (P Q : Polynomial (Polynomial K)) (a b : K)
    (hP : eval2P a b P = 0) (hQ : eval2P a b Q ≠ 0) :
    ∃ x y : K, (x, y) ≠ (a, b) ∧ eval2P x y P = 0 ∧ eval2P x y Q ≠ 0 := by
  classical
  -- Case 1: P(a, y) ≡ 0 as a polynomial in y
  by_cases hPa : P.map (Polynomial.evalRingHom a) = 0
  · let Qa : Polynomial K := Q.map (Polynomial.evalRingHom a)
    have hQa_ne : Qa ≠ 0 := fun h0 ↦ hQ (by rw [eval2P_eq_eval_map]; simp [Qa, h0])
    obtain ⟨y₀, hy₀⟩ := Infinite.exists_notMem_finset ({b} ∪ Qa.roots.toFinset)
    have hyb : y₀ ≠ b := fun h ↦ hy₀ (by simp [h])
    have hQy0 : Qa.eval y₀ ≠ 0 := fun h ↦ hy₀ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQa_ne).mpr h)))
    refine ⟨a, y₀, fun h ↦ hyb (congrArg Prod.snd h), ?_, ?_⟩
    · rw [eval2P_eq_eval_map, hPa, Polynomial.eval_zero]
    · rwa [eval2P_eq_eval_map]
  -- Case 2: P(a, y) ≠ 0
  · have hP_ne : P ≠ 0 := fun h0 ↦ hPa (by simp [h0])
    let Pr := toRatPoly P
    let Qr := toRatPoly Q
    have hPr_ne : Pr ≠ 0 := fun h0 ↦ hP_ne (toRatPoly_injective (by simpa [Pr] using h0))
    let N := Pr.natDegree
    let F := stripGCD N Pr Qr
    obtain ⟨H, hFH, hHdvd, hcop⟩ := stripGCD_spec N Pr Qr hPr_ne le_rfl
    obtain ⟨M, hQM⟩ := hHdvd
    obtain ⟨A, B, hAB⟩ := hcop
    -- Clear denominators of F, H, M, A, B
    obtain ⟨cF, hcF, F₀, hF₀⟩ := clearDenom F
    obtain ⟨cH, hcH, H₀, hH₀⟩ := clearDenom H
    obtain ⟨cM, hcM, M₀, hM₀⟩ := clearDenom M
    obtain ⟨cA, hcA, A₀, hA₀⟩ := clearDenom A
    obtain ⟨cB, hcB, B₀, hB₀⟩ := clearDenom B
    have hF₀_ne : F₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hF₀
      have hcFr : Polynomial.C (algebraMap (Polynomial K) (RatFunc K) cF) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (mt (fun h ↦ RatFunc.algebraMap_injective K (by simpa using h)) hcF)
      have hF0 : F = 0 := (mul_eq_zero.mp hF₀.symm).resolve_left hcFr
      exact hPr_ne (by rw [hFH]; change F * H = 0; rw [hF0, zero_mul])
    have hH₀_ne : H₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hH₀
      have hcHr : Polynomial.C (algebraMap (Polynomial K) (RatFunc K) cH) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (mt (fun h ↦ RatFunc.algebraMap_injective K (by simpa using h)) hcH)
      have hH0 : H = 0 := (mul_eq_zero.mp hH₀.symm).resolve_left hcHr
      exact hPr_ne (by rw [hFH, hH0, mul_zero])
    have htoRat_C : ∀ p : Polynomial K,
        toRatPoly (Polynomial.C p) = Polynomial.C (algebraMap (Polynomial K) (RatFunc K) p) :=
      fun p ↦ by simp [toRatPoly]
    -- Integral identities in (K[x])[y]
    have hmul_int : Polynomial.C (cF * cH) * P = F₀ * H₀ := by
      apply toRatPoly_injective
      rw [show toRatPoly (Polynomial.C (cF * cH) * P) = toRatPoly (Polynomial.C (cF * cH)) * toRatPoly P from
          map_mul _ _ _,
        show toRatPoly (F₀ * H₀) = toRatPoly F₀ * toRatPoly H₀ from map_mul _ _ _,
        htoRat_C, hF₀, hH₀]
      change Polynomial.C (algebraMap _ _ (cF * cH)) * Pr = _
      rw [hFH, map_mul, map_mul]; ring
    have hQ_int : Polynomial.C (cH * cM) * Q ^ N = H₀ * M₀ := by
      apply toRatPoly_injective
      rw [show toRatPoly (Polynomial.C (cH * cM) * Q ^ N) =
            toRatPoly (Polynomial.C (cH * cM)) * (toRatPoly Q) ^ N by rw [map_mul, map_pow],
        show toRatPoly (H₀ * M₀) = toRatPoly H₀ * toRatPoly M₀ from map_mul _ _ _,
        htoRat_C, hH₀, hM₀]
      change Polynomial.C (algebraMap _ _ (cH * cM)) * Qr ^ N = _
      rw [hQM, map_mul, map_mul]; ring
    have hbez_int : Polynomial.C cB * A₀ * F₀ + Polynomial.C (cA * cF) * B₀ * Q =
        Polynomial.C (cA * cB * cF) := by
      apply toRatPoly_injective
      rw [map_add, map_mul, map_mul, map_mul, map_mul, htoRat_C, htoRat_C, htoRat_C, hA₀, hF₀, hB₀]
      change Polynomial.C (algebraMap _ _ cB) * (Polynomial.C (algebraMap _ _ cA) * A) *
          (Polynomial.C (algebraMap _ _ cF) * F) +
        Polynomial.C (algebraMap _ _ (cA * cF)) * (Polynomial.C (algebraMap _ _ cB) * B) * Qr =
        Polynomial.C (algebraMap _ _ (cA * cB * cF))
      calc Polynomial.C (algebraMap _ _ cB) * (Polynomial.C (algebraMap _ _ cA) * A) *
              (Polynomial.C (algebraMap _ _ cF) * F) +
            Polynomial.C (algebraMap _ _ (cA * cF)) *
              (Polynomial.C (algebraMap _ _ cB) * B) * Qr
          = Polynomial.C (algebraMap _ _ (cA * cB * cF)) * (A * F + B * Qr) := by
              simp only [map_mul]; ring
        _ = Polynomial.C (algebraMap _ _ (cA * cB * cF)) := by rw [hAB, mul_one]
    -- Strip powers of (X - C a) from F₀, H₀, cF*cH, and cH*cM
    let lin : Polynomial K := Polynomial.X - Polynomial.C a
    have hlin_ne : lin ≠ 0 := Polynomial.X_sub_C_ne_zero a
    obtain ⟨kF, F₁, hF₁eq, hF₁map⟩ := stripLinear a F₀ hF₀_ne
    obtain ⟨kH, H₁, hH₁eq, hH₁map⟩ := stripLinear a H₀ hH₀_ne
    -- Strip (X - C a) from c := cF * cH
    have hcFH_ne : cF * cH ≠ 0 := mul_ne_zero hcF hcH
    obtain ⟨kC, C₁, hC₁eq, hC₁map⟩ := stripLinear a (Polynomial.C (cF * cH)) (Polynomial.C_ne_zero.mpr hcFH_ne)
    -- Wait: C₁ is a constant polynomial in y! Write c₁ = C₁.coeff 0.
    have hc1_eq : C₁ = Polynomial.C (C₁.coeff 0) := by
      have hdeg0 : C₁.natDegree = 0 := by
        have h1 : (Polynomial.C (cF * cH) : Polynomial (Polynomial K)).natDegree = 0 := Polynomial.natDegree_C _
        have h2 : Polynomial.C (lin ^ kC) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero kC hlin_ne)
        have hC1_ne : C₁ ≠ 0 := fun h0 ↦ hC₁map (by simp [h0])
        rw [hC₁eq, Polynomial.natDegree_mul h2 hC1_ne, Polynomial.natDegree_C, zero_add] at h1
        exact h1
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    set c₁ : Polynomial K := C₁.coeff 0
    have hc₁_a : c₁.eval a ≠ 0 := by
      intro h0
      apply hC₁map
      rw [hc1_eq, Polynomial.map_C]; simp [h0]
    -- Compare powers of lin in C(lin^kC * c₁) * P = C(lin^(kF+kH)) * (F₁ * H₁)
    have hmul_clean : Polynomial.C c₁ * P = F₁ * H₁ := by
      have heq : Polynomial.C (lin ^ kC) * (Polynomial.C c₁ * P) =
          Polynomial.C (lin ^ (kF + kH)) * (F₁ * H₁) := by
        calc Polynomial.C (lin ^ kC) * (Polynomial.C c₁ * P)
            = (Polynomial.C (lin ^ kC) * C₁) * P := by rw [← hc1_eq, mul_assoc]
          _ = Polynomial.C (cF * cH) * P := by rw [← hC₁eq]
          _ = F₀ * H₀ := hmul_int
          _ = (Polynomial.C (lin ^ kF) * F₁) * (Polynomial.C (lin ^ kH) * H₁) := by rw [hF₁eq, hH₁eq]
          _ = Polynomial.C (lin ^ (kF + kH)) * (F₁ * H₁) := by rw [pow_add, map_mul]; ring
      have hLHS_map : (Polynomial.C c₁ * P).map (Polynomial.evalRingHom a) ≠ 0 := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc₁_a) hPa
      have hRHS_map : (F₁ * H₁).map (Polynomial.evalRingHom a) ≠ 0 := by
        rw [Polynomial.map_mul]
        exact mul_ne_zero hF₁map hH₁map
      have hk_eq : kC = kF + kH := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : kF + kH = kC + (kF + kH - kC) := by omega
          rw [hsub, pow_add, map_mul, mul_assoc] at heq
          have hcan := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero kC hlin_ne)) heq
          have hzero := congrArg (Polynomial.map (Polynomial.evalRingHom a)) hcan
          have hlin0 : (Polynomial.evalRingHom a) (lin ^ (kF + kH - kC)) = 0 := by
            simp [lin, zero_pow (by omega : kF + kH - kC ≠ 0)]
          simp only [Polynomial.map_mul, Polynomial.map_C, hlin0, map_zero, zero_mul] at hzero
          exact hLHS_map (by simpa [Polynomial.map_mul, Polynomial.map_C] using hzero)
        · have hsub : kC = (kF + kH) + (kC - (kF + kH)) := by omega
          rw [hsub, pow_add, map_mul, mul_assoc] at heq
          have hcan := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero (kF + kH) hlin_ne)) heq
          have hzero := congrArg (Polynomial.map (Polynomial.evalRingHom a)) hcan
          have hlin0 : (Polynomial.evalRingHom a) (lin ^ (kC - (kF + kH))) = 0 := by
            simp [lin, zero_pow (by omega : kC - (kF + kH) ≠ 0)]
          simp only [Polynomial.map_mul, Polynomial.map_C, hlin0, map_zero, zero_mul] at hzero
          exact hRHS_map (by simpa [Polynomial.map_mul] using hzero.symm)
      rw [hk_eq] at heq
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero (kF + kH) hlin_ne)) heq
    -- Similarly strip (X - C a) from H₀ * M₀ = C(cH * cM) * Q ^ N to prove H₁(a, b) ≠ 0!
    have hH1_ab : eval2P a b H₁ ≠ 0 := by
      have hQa_ne : Q.map (Polynomial.evalRingHom a) ≠ 0 := fun h0 ↦
        hQ (by rw [eval2P_eq_eval_map, h0, Polynomial.eval_zero])
      have hQN_map : (Q ^ N).map (Polynomial.evalRingHom a) ≠ 0 := by
        rw [Polynomial.map_pow]; exact pow_ne_zero N hQa_ne
      have hHM_ne : H₀ * M₀ ≠ 0 := by
        rw [← hQ_int]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hcH hcM))
          (pow_ne_zero N (fun h0 ↦ hQa_ne (by simp [h0])))
      have hM₀_ne : M₀ ≠ 0 := right_ne_zero_of_mul hHM_ne
      obtain ⟨kM, M₁, hM₁eq, hM₁map⟩ := stripLinear a M₀ hM₀_ne
      obtain ⟨kD, D₁, hD₁eq, hD₁map⟩ := stripLinear a (Polynomial.C (cH * cM))
        (Polynomial.C_ne_zero.mpr (mul_ne_zero hcH hcM))
      have hd1_eq : D₁ = Polynomial.C (D₁.coeff 0) := by
        have hdeg0 : D₁.natDegree = 0 := by
          have h1 : (Polynomial.C (cH * cM) : Polynomial (Polynomial K)).natDegree = 0 := Polynomial.natDegree_C _
          have h2 : Polynomial.C (lin ^ kD) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero kD hlin_ne)
          have hD1_ne : D₁ ≠ 0 := fun h0 ↦ hD₁map (by simp [h0])
          rw [hD₁eq, Polynomial.natDegree_mul h2 hD1_ne, Polynomial.natDegree_C, zero_add] at h1
          exact h1
        exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      set d₁ : Polynomial K := D₁.coeff 0
      have hd₁_a : d₁.eval a ≠ 0 := by
        intro h0; apply hD₁map; rw [hd1_eq, Polynomial.map_C]; simp [h0]
      have heq : Polynomial.C (lin ^ kD) * (Polynomial.C d₁ * Q ^ N) =
          Polynomial.C (lin ^ (kH + kM)) * (H₁ * M₁) := by
        calc Polynomial.C (lin ^ kD) * (Polynomial.C d₁ * Q ^ N)
            = (Polynomial.C (lin ^ kD) * D₁) * Q ^ N := by rw [← hd1_eq, mul_assoc]
          _ = Polynomial.C (cH * cM) * Q ^ N := by rw [← hD₁eq]
          _ = H₀ * M₀ := hQ_int
          _ = (Polynomial.C (lin ^ kH) * H₁) * (Polynomial.C (lin ^ kM) * M₁) := by rw [hH₁eq, hM₁eq]
          _ = Polynomial.C (lin ^ (kH + kM)) * (H₁ * M₁) := by rw [pow_add, map_mul]; ring
      have hLHS_map : (Polynomial.C d₁ * Q ^ N).map (Polynomial.evalRingHom a) ≠ 0 := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hd₁_a) hQN_map
      have hRHS_map : (H₁ * M₁).map (Polynomial.evalRingHom a) ≠ 0 := by
        rw [Polynomial.map_mul]; exact mul_ne_zero hH₁map hM₁map
      have hk_eq : kD = kH + kM := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : kH + kM = kD + (kH + kM - kD) := by omega
          rw [hsub, pow_add, map_mul, mul_assoc] at heq
          have hcan := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero kD hlin_ne)) heq
          have hzero := congrArg (Polynomial.map (Polynomial.evalRingHom a)) hcan
          have hlin0 : (Polynomial.evalRingHom a) (lin ^ (kH + kM - kD)) = 0 := by
            simp [lin, zero_pow (by omega : kH + kM - kD ≠ 0)]
          simp only [Polynomial.map_mul, Polynomial.map_C, hlin0, map_zero, zero_mul] at hzero
          exact hLHS_map (by simpa [Polynomial.map_mul, Polynomial.map_C] using hzero)
        · have hsub : kD = (kH + kM) + (kD - (kH + kM)) := by omega
          rw [hsub, pow_add, map_mul, mul_assoc] at heq
          have hcan := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero (kH + kM) hlin_ne)) heq
          have hzero := congrArg (Polynomial.map (Polynomial.evalRingHom a)) hcan
          have hlin0 : (Polynomial.evalRingHom a) (lin ^ (kD - (kH + kM))) = 0 := by
            simp [lin, zero_pow (by omega : kD - (kH + kM) ≠ 0)]
          simp only [Polynomial.map_mul, Polynomial.map_C, hlin0, map_zero, zero_mul] at hzero
          exact hRHS_map (by simpa [Polynomial.map_mul] using hzero.symm)
      rw [hk_eq] at heq
      have hclean := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero (kH + kM) hlin_ne)) heq
      have hev := congrArg (eval2P a b) hclean
      simp only [map_mul, map_pow, eval2P_C] at hev
      intro h0
      rw [h0, zero_mul] at hev
      exact mul_ne_zero hd₁_a (pow_ne_zero N hQ) hev
    -- Hence F₁(a, b) = 0, so F₁.natDegree ≥ 1!
    have hF1_ab : eval2P a b F₁ = 0 := by
      have hev := congrArg (eval2P a b) hmul_clean
      simp only [map_mul, eval2P_C, hP, mul_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_right hH1_ab
    have hF1_deg_pos : 1 ≤ F₁.natDegree := by
      have h1 : 1 ≤ (F₁.map (Polynomial.evalRingHom a)).natDegree := by
        by_contra hlt
        have h0 : (F₁.map (Polynomial.evalRingHom a)).natDegree = 0 := by omega
        have heqC := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hev : (F₁.map (Polynomial.evalRingHom a)).eval b = 0 := by rwa [← eval2P_eq_eval_map]
        rw [heqC, Polynomial.eval_C] at hev
        exact hF₁map (by rw [heqC, hev, map_zero])
      exact h1.trans Polynomial.natDegree_map_le
    have hF1_ne : F₁ ≠ 0 := fun h0 ↦ hF₁map (by simp [h0])
    have hF1_lc : F₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF1_ne
    have hc1_ne : c₁ ≠ 0 := fun h0 ↦ hc₁_a (by simp [h0])
    let Rpoly : Polynomial K := cA * cB * cF
    have hRpoly_ne : Rpoly ≠ 0 := mul_ne_zero (mul_ne_zero hcA hcB) hcF
    -- Pick x₀ ≠ a avoiding roots of c₁, F₁.leadingCoeff, and Rpoly!
    let Bad : Finset K :=
      {a} ∪ c₁.roots.toFinset ∪ F₁.leadingCoeff.roots.toFinset ∪ Rpoly.roots.toFinset
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset Bad
    have hx₀_ne_a : x₀ ≠ a := fun h ↦ hx₀ (by simp [Bad, h])
    have hc1_x0 : c₁.eval x₀ ≠ 0 := fun h ↦ hx₀ (by
      simp only [Bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hc1_ne]
      exact Or.inl (Or.inl (Or.inr h)))
    have hlc_x0 : F₁.leadingCoeff.eval x₀ ≠ 0 := fun h ↦ hx₀ (by
      simp only [Bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hF1_lc]
      exact Or.inl (Or.inr h))
    have hR_x0 : Rpoly.eval x₀ ≠ 0 := fun h ↦ hx₀ (by
      simp only [Bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hRpoly_ne]
      exact Or.inr h)
    -- F₁(x₀, y) has degree F₁.natDegree ≥ 1, so it has a root y₀ over algebraically closed K!
    let F1x : Polynomial K := F₁.map (Polynomial.evalRingHom x₀)
    have hF1x_deg : F1x.natDegree = F₁.natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map]
      exact hlc_x0
    have hF1x_deg_ne0 : F1x.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root F1x hF1x_deg_ne0
    have hF1_x0y0 : eval2P x₀ y₀ F₁ = 0 := by rwa [eval2P_eq_eval_map]
    refine ⟨x₀, y₀, fun h ↦ hx₀_ne_a (congrArg Prod.fst h), ?_, ?_⟩
    · have hev := congrArg (eval2P x₀ y₀) hmul_clean
      simp only [map_mul, eval2P_C, hF1_x0y0, zero_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_left hc1_x0
    · intro hQ0
      have hF0_x0y0 : eval2P x₀ y₀ F₀ = 0 := by
        rw [hF₁eq, map_mul, hF1_x0y0, mul_zero]
      have hev := congrArg (eval2P x₀ y₀) hbez_int
      simp only [map_add, map_mul, eval2P_C, hF0_x0y0, hQ0, mul_zero, add_zero] at hev
      exact hR_x0 (by simpa [Rpoly] using hev.symm)

end AlgebraicCurveLemma

/-! ### Part 2: Unified 3-Dim-Fibre Ambient Group No-Go (ALL 5 Groups!) -/

section AmbientGroups

variable {K : Type*} [Field K]

/-- The 2-parameter specialization `(e₁ = 1, e₂ = x, f = y⁻¹)` of the 3-parameter `GL₂` local fibre:
- `U(x) = U * diag(1, x)`
- `V(y) = V * diag(1, y)`
- `W(x, y) = diag(x⁻¹, y⁻¹) * W`.
Preserves `LocalEquation id` AND preserves every coordinate-zero pattern (`GL₂`, `B₂`, `B₂ᵀ`,
`Diagonal`, `Antidiagonal`)! -/
def scaleU (x : K) (U : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![U 0 0, x * U 0 1; U 1 0, x * U 1 1]

def scaleV (y : K) (V : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![V 0 0, y * V 0 1; V 1 0, y * V 1 1]

def scaleW (x y : K) (W : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![x⁻¹ * W 0 0, x⁻¹ * W 0 1; y⁻¹ * W 1 0, y⁻¹ * W 1 1]

theorem fwdProd_scale2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (U V W : Matrix (Fin 2) (Fin 2) K) :
    emb12 (scaleU x U) * emb13 (scaleV y V) * emb23 (scaleW x y W) =
      emb12 U * emb13 V * emb23 W := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [emb12, emb13, emb23, scaleU, scaleV, scaleW, Matrix.mul_apply, Fin.sum_univ_three];
     try (field_simp [hx, hy]; try ring))

theorem det_fwdProd (U V W : Matrix (Fin 2) (Fin 2) K) :
    (emb12 U * emb13 V * emb23 W).det = U.det * V.det * W.det := by
  simp only [Matrix.det_mul]
  have h12 : (emb12 U).det = U.det := by
    simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]
  have h13 : (emb13 V).det = V.det := by
    simp [emb13, Matrix.det_fin_three, Matrix.det_fin_two]
  have h23 : (emb23 W).det = W.det := by
    simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]
  rw [h12, h13, h23]

theorem det_revProd (X Y Z : Matrix (Fin 2) (Fin 2) K) :
    (emb23 Z * emb13 Y * emb12 X).det = Z.det * Y.det * X.det := by
  simp only [Matrix.det_mul]
  have h12 : (emb12 X).det = X.det := by
    simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]
  have h13 : (emb13 Y).det = Y.det := by
    simp [emb13, Matrix.det_fin_three, Matrix.det_fin_two]
  have h23 : (emb23 Z).det = Z.det := by
    simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]
  rw [h12, h13, h23]

/-- Evaluate `e : MvPolynomial (Fin 4) K` on a `2 × 2` matrix `M` via `![M 0 0, M 0 1, M 1 0, M 1 1]`. -/
noncomputable def evalMat (e : MvPolynomial (Fin 4) K) (M : Matrix (Fin 2) (Fin 2) K) : K :=
  eval ![M 0 0, M 0 1, M 1 0, M 1 1] e

/-- Homogenize `e(N₀/D, N₁/D, N₂/D, N₃/D) * D ^ e.totalDegree` into `Polynomial (Polynomial K)`. -/
noncomputable def homog4P (e : MvPolynomial (Fin 4) K)
    (N : Fin 4 → Polynomial (Polynomial K)) (D : Polynomial (Polynomial K)) :
    Polynomial (Polynomial K) :=
  ∑ s ∈ e.support,
    Polynomial.C (Polynomial.C (e.coeff s)) * (∏ i : Fin 4, (N i) ^ (s i)) *
      D ^ (e.totalDegree - s.sum fun _ n ↦ n)

theorem eval2P_homog4P (e : MvPolynomial (Fin 4) K)
    (N : Fin 4 → Polynomial (Polynomial K)) (D : Polynomial (Polynomial K))
    (x y : K) (hD : eval2P x y D ≠ 0) :
    eval2P x y (homog4P e N D) =
      (eval2P x y D) ^ e.totalDegree *
        eval (fun i ↦ eval2P x y (N i) / eval2P x y D) e := by
  simp only [homog4P, map_sum, map_mul, map_pow, map_prod, eval2P_C, Polynomial.eval_C,
    eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hle : (s.sum fun _ n ↦ n) ≤ e.totalDegree :=
    Finset.le_sup (f := fun s : Fin 4 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs
  have hpow : (eval2P x y D) ^ e.totalDegree =
      (eval2P x y D) ^ (e.totalDegree - s.sum fun _ n ↦ n) *
        (eval2P x y D) ^ (s.sum fun _ n ↦ n) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hprod : (∏ i : Fin 4, (eval2P x y (N i) / eval2P x y D) ^ s i) =
      (∏ i : Fin 4, (eval2P x y (N i)) ^ s i) / (eval2P x y D) ^ (s.sum fun _ n ↦ n) := by
    simp only [div_pow, Finset.prod_div_distrib]
    congr 1
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finset.prod_pow_eq_pow_sum]
  rw [hpow, hprod]
  have hDpow : (eval2P x y D) ^ (s.sum fun _ n ↦ n) ≠ 0 := pow_ne_zero _ hD
  field_simp [hDpow]

/-- **Master 3-dim-fibre non-uniqueness lemma (simultaneously covers ALL FIVE ambient groups!):**
over any algebraically closed field `K`, for ANY polynomial `e : MvPolynomial (Fin 4) K` and ANY
solution `(U, V, W, R)` of `LocalEquation4 (fun M ↦ mkShapeA M (evalMat e M)) (X, Y, Z, T)` with
`U.det ≠ 0, V.det ≠ 0`, `evalMat e U ≠ 0, evalMat e V ≠ 0`, there exists `(x, y) ≠ (1, 1)` with
`x ≠ 0, y ≠ 0` such that `(scaleU x U, scaleV y V, scaleW x y W, R')` is a **SECOND DISTINCT
SOLUTION** of `LocalEquation4` (having the exact same coordinate-zero pattern as `(U, V, W, R)`!)! -/
theorem exists_second_solution_3dim_fibre [IsAlgClosed K]
    (e : MvPolynomial (Fin 4) K)
    {X Y Z T U V W R : Matrix (Fin 2) (Fin 2) K}
    (hsol : LocalEquation4 (fun M ↦ mkShapeA M (evalMat e M)) (X, Y, Z, T) (U, V, W, R))
    (hdetU : U.det ≠ 0) (hdetV : V.det ≠ 0)
    (heU : evalMat e U ≠ 0) (heV : evalMat e V ≠ 0) :
    ∃ (x y : K) (R' : Matrix (Fin 2) (Fin 2) K),
      x ≠ 0 ∧ y ≠ 0 ∧
      R' = tlrScale (evalMat e X) (evalMat e Y) (evalMat e (scaleU x U)) (evalMat e (scaleV y V)) T ∧
      (scaleU x U, scaleV y V, scaleW x y W, R') ≠ (U, V, W, R) ∧
      LocalEquation4 (fun M ↦ mkShapeA M (evalMat e M)) (X, Y, Z, T)
        (scaleU x U, scaleV y V, scaleW x y W, R') := by
  -- Build bivariate polynomials in (x, y) ∈ (K[x])[y]!
  let px : Polynomial (Polynomial K) := Polynomial.C Polynomial.X
  let py : Polynomial (Polynomial K) := Polynomial.X
  let cK : K → Polynomial (Polynomial K) := fun c ↦ Polynomial.C (Polynomial.C c)
  -- Eu(x) = e(U 0 0, x * U 0 1, U 1 0, x * U 1 1)
  let Eu : Polynomial (Polynomial K) :=
    homog4P e ![cK (U 0 0), px * cK (U 0 1), cK (U 1 0), px * cK (U 1 1)] 1
  -- Ev(y) = e(V 0 0, y * V 0 1, V 1 0, y * V 1 1)
  let Ev : Polynomial (Polynomial K) :=
    homog4P e ![cK (V 0 0), py * cK (V 0 1), cK (V 1 0), py * cK (V 1 1)] 1
  -- Ew(x, y) = (x*y)^d * e(W 0 0 / x, W 0 1 / x, W 1 0 / y, W 1 1 / y)
  let Dw : Polynomial (Polynomial K) := px * py
  let Ew : Polynomial (Polynomial K) :=
    homog4P e ![py * cK (W 0 0), py * cK (W 0 1), px * cK (W 1 0), px * cK (W 1 1)] Dw
  -- Er(x, y) = (Eu*Ev)^d * e(ex/Eu * T00, ey/Eu * T01, ex/Ev * T10, ey/Ev * T11)
  let Dr : Polynomial (Polynomial K) := Eu * Ev
  let Er : Polynomial (Polynomial K) :=
    homog4P e ![Ev * cK (evalMat e X * T 0 0), Ev * cK (evalMat e Y * T 0 1),
                Eu * cK (evalMat e X * T 1 0), Eu * cK (evalMat e Y * T 1 1)] Dr
  let P : Polynomial (Polynomial K) :=
    Ew * Er - cK (evalMat e Z * evalMat e T) * (Dw * Dr) ^ e.totalDegree
  let Q : Polynomial (Polynomial K) := Dw * Dr
  have heval_Eu : ∀ x y : K, eval2P x y Eu = evalMat e (scaleU x U) := fun x y ↦ by
    have h := eval2P_homog4P e ![cK (U 0 0), px * cK (U 0 1), cK (U 1 0), px * cK (U 1 1)] 1 x y
      (by simp)
    simp only [map_one, one_pow, one_mul, div_one] at h
    rw [h]; unfold evalMat
    exact congrArg (fun f ↦ eval f e) (by funext i; fin_cases i <;> simp [px, cK, scaleU])
  have heval_Ev : ∀ x y : K, eval2P x y Ev = evalMat e (scaleV y V) := fun x y ↦ by
    have h := eval2P_homog4P e ![cK (V 0 0), py * cK (V 0 1), cK (V 1 0), py * cK (V 1 1)] 1 x y
      (by simp)
    simp only [map_one, one_pow, one_mul, div_one] at h
    rw [h]; unfold evalMat
    exact congrArg (fun f ↦ eval f e) (by
      funext i; fin_cases i <;> (simp [py, cK, scaleV, eval2P]; try ring))
  have heval_Ew : ∀ x y : K, x ≠ 0 → y ≠ 0 →
      eval2P x y Ew = (x * y) ^ e.totalDegree * evalMat e (scaleW x y W) := fun x y hx hy ↦ by
    have hDw : eval2P x y Dw = x * y := by simp [Dw, px, py]
    have h := eval2P_homog4P e
      ![py * cK (W 0 0), py * cK (W 0 1), px * cK (W 1 0), px * cK (W 1 1)] Dw x y
      (by rw [hDw]; exact mul_ne_zero hx hy)
    rw [h, hDw]; congr 1; unfold evalMat
    exact congrArg (fun f ↦ eval f e) (by
      funext i; fin_cases i <;>
        (simp [px, py, cK, scaleW, eval2P]; field_simp [hx, hy]))
  have heval_Er : ∀ x y : K, evalMat e (scaleU x U) ≠ 0 → evalMat e (scaleV y V) ≠ 0 →
      eval2P x y Er = (evalMat e (scaleU x U) * evalMat e (scaleV y V)) ^ e.totalDegree *
        evalMat e (tlrScale (evalMat e X) (evalMat e Y) (evalMat e (scaleU x U))
          (evalMat e (scaleV y V)) T) := fun x y hEu hEv ↦ by
    have hDr : eval2P x y Dr = evalMat e (scaleU x U) * evalMat e (scaleV y V) := by
      simp [Dr, heval_Eu, heval_Ev]
    have h := eval2P_homog4P e
      ![Ev * cK (evalMat e X * T 0 0), Ev * cK (evalMat e Y * T 0 1),
        Eu * cK (evalMat e X * T 1 0), Eu * cK (evalMat e Y * T 1 1)] Dr x y
      (by rw [hDr]; exact mul_ne_zero hEu hEv)
    rw [h, hDr]; congr 1; unfold evalMat
    exact congrArg (fun f ↦ eval f e) (by
      funext i; fin_cases i <;>
        (simp [cK, tlrScale, eval2P_C, heval_Eu, heval_Ev];
         simp only [evalMat] at hEu hEv ⊢; field_simp [hEu, hEv]))
  -- Check P(1, 1) = 0 and Q(1, 1) ≠ 0!
  have hU1 : scaleU (1 : K) U = U := by ext i j; fin_cases i <;> fin_cases j <;> simp [scaleU]
  have hV1 : scaleV (1 : K) V = V := by ext i j; fin_cases i <;> fin_cases j <;> simp [scaleV]
  have hW1 : scaleW (1 : K) 1 W = W := by ext i j; fin_cases i <;> fin_cases j <;> simp [scaleW]
  have hA : ∀ M, IsShapeA (mkShapeA M (evalMat e M)) := fun M ↦ mkShapeA_isShapeA M (evalMat e M)
  obtain ⟨h3, hR_eq, h55⟩ := shapeA_tlr_scaling_of_localEquation4 _ hA hsol
    (by simpa using heU) (by simpa using heV)
  simp only [topLeft_mkShapeA, mkShapeA_22] at hR_eq h55
  have hQ11 : eval2P 1 1 Q ≠ 0 := by
    simp only [Q, Dw, Dr, map_mul, px, py, eval2P_C, eval2P_X, Polynomial.eval_X,
      heval_Eu, heval_Ev, hU1, hV1, one_mul]
    exact mul_ne_zero heU heV
  have hP11 : eval2P 1 1 P = 0 := by
    simp only [P, map_sub, map_mul, map_pow, cK, eval2P_C, Polynomial.eval_C]
    rw [heval_Ew 1 1 one_ne_zero one_ne_zero, heval_Er 1 1 (by rwa [hU1]) (by rwa [hV1]),
      hU1, hV1, hW1, ← hR_eq]
    have hDw1 : eval2P 1 1 Dw = 1 * 1 := by simp [Dw, px, py]
    have hDr1 : eval2P 1 1 Dr = evalMat e U * evalMat e V := by
      simp [Dr, heval_Eu, heval_Ev, hU1, hV1]
    rw [hDw1, hDr1, mul_pow]
    linear_combination ((1 * 1) ^ e.totalDegree * (evalMat e U * evalMat e V) ^ e.totalDegree) * h55
  -- Apply the 2-Variable Algebraic Curve Lemma!
  obtain ⟨x, y, hxy_ne, hPxy, hQxy⟩ := exists_second_zero_avoiding P Q 1 1 hP11 hQ11
  simp only [Q, Dw, Dr, map_mul, px, py, eval2P_C, eval2P_X, Polynomial.eval_X,
    heval_Eu, heval_Ev, mul_ne_zero_iff] at hQxy
  obtain ⟨⟨hx0, hy0⟩, hEux, hEvy⟩ := hQxy
  let R' := tlrScale (evalMat e X) (evalMat e Y) (evalMat e (scaleU x U)) (evalMat e (scaleV y V)) T
  refine ⟨x, y, R', hx0, hy0, rfl, ?_, ?_⟩
  · -- Prove (scaleU x U, scaleV y V, scaleW x y W, R') ≠ (U, V, W, R)
    intro heq
    apply hxy_ne
    have hUeq : scaleU x U = U := congrArg Prod.fst heq
    have hVeq : scaleV y V = V := congrArg (fun t ↦ t.2.1) heq
    have hx1 : x = 1 := by
      have h01 : x * U 0 1 = U 0 1 := congrFun (congrFun hUeq 0) 1
      have h11 : x * U 1 1 = U 1 1 := congrFun (congrFun hUeq 1) 1
      by_cases hU01 : U 0 1 = 0
      · by_cases hU11 : U 1 1 = 0
        · exfalso; apply hdetU; simp [Matrix.det_fin_two, hU01, hU11]
        · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h11 : (x - 1) * U 1 1 = 0)).resolve_right hU11)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h01 : (x - 1) * U 0 1 = 0)).resolve_right hU01)
    have hy1 : y = 1 := by
      have h01 : y * V 0 1 = V 0 1 := congrFun (congrFun hVeq 0) 1
      have h11 : y * V 1 1 = V 1 1 := congrFun (congrFun hVeq 1) 1
      by_cases hV01 : V 0 1 = 0
      · by_cases hV11 : V 1 1 = 0
        · exfalso; apply hdetV; simp [Matrix.det_fin_two, hV01, hV11]
        · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h11 : (y - 1) * V 1 1 = 0)).resolve_right hV11)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h01 : (y - 1) * V 0 1 = 0)).resolve_right hV01)
    exact Prod.ext hx1 hy1
  · -- Verify LocalEquation4 for (scaleU x U, scaleV y V, scaleW x y W, R')!
    rw [shapeA_localEquation4_iff _ hA]
    have htop_eq : (fun M ↦ topLeft (mkShapeA M (evalMat e M))) = id :=
      funext fun M ↦ topLeft_mkShapeA M (evalMat e M)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htop_eq]; simp only [LocalEquation, id_eq] at h3 ⊢
      rw [fwdProd_scale2 hx0 hy0]
      simpa [htop_eq] using h3
    · simp only [mkShapeA, R', tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp [hEux]
    · simp only [mkShapeA, R', tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp [hEux]
    · simp only [mkShapeA, R', tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp [hEvy]
    · simp only [mkShapeA, R', tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp [hEvy]
    · simp only [mkShapeA_22]
      simp only [P, map_sub, map_mul, map_pow, cK, eval2P_C, Polynomial.eval_C] at hPxy
      rw [heval_Ew x y hx0 hy0, heval_Er x y hEux hEvy] at hPxy
      have hDwx : eval2P x y Dw = x * y := by simp [Dw, px, py]
      have hDrx : eval2P x y Dr = evalMat e (scaleU x U) * evalMat e (scaleV y V) := by
        simp [Dr, heval_Eu, heval_Ev]
      rw [hDwx, hDrx, mul_pow] at hPxy
      have hfac : ((x * y) ^ e.totalDegree * (evalMat e (scaleU x U) * evalMat e (scaleV y V)) ^ e.totalDegree) *
          (evalMat e (scaleW x y W) * evalMat e R' - evalMat e Z * evalMat e T) = 0 := by
        linear_combination hPxy
      have hden_ne : (x * y) ^ e.totalDegree *
          (evalMat e (scaleU x U) * evalMat e (scaleV y V)) ^ e.totalDegree ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (mul_ne_zero hx0 hy0)) (pow_ne_zero _ (mul_ne_zero hEux hEvy))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hden_ne)

/-- **Unified 3-dim-fibre non-uniqueness theorem for ALL FIVE coordinate-subspace ambient groups:**
given an injective linear embedding `embed : (Fin m → K) → Matrix (Fin 2) (Fin 2) K` whose image is
closed under `scaleU`, `scaleV`, `scaleW`, and `tlrScale` and contains invertible matrices (in
particular: `GL₂`, Lower Borel `B₂ᵀ`, Upper Borel `B₂`, Full Diagonal, and Full Antidiagonal!),
over every algebraically closed field `K`, **NO polynomial `e : MvPolynomial (Fin m) K`** of ANY
degree yields generically unique local outputs! -/
theorem ambient_subspace_not_generically_unique [IsAlgClosed K] {m : ℕ}
    (embed : (Fin m → K) → Matrix (Fin 2) (Fin 2) K)
    (_hinj : Function.Injective embed)
    (hdetPoly : ∃ detP : MvPolynomial (Fin m) K, detP ≠ 0 ∧ ∀ p, (embed p).det = eval p detP)
    (hclosed : ∀ p x y, x ≠ 0 → y ≠ 0 →
      (∃ p', embed p' = scaleU x (embed p)) ∧
      (∃ p', embed p' = scaleV y (embed p)) ∧
      (∃ p', embed p' = scaleW x y (embed p)))
    (hclosed_tlr : ∀ p ex ey eu ev, ∃ p', embed p' = tlrScale ex ey eu ev (embed p))
    (ePoly : MvPolynomial (Fin 4) K)
    (he_pull : ∃ ep : MvPolynomial (Fin m) K, ∀ p, evalMat ePoly (embed p) = eval p ep)
    (R : Quadruple (Fin m → K) → Quadruple (Fin m → K)) :
    ¬ Generically fun x : Fin 4 × Fin m → K ↦
      ∀ q' : Quadruple (Fin m → K),
        LocalEquation4 (fun p ↦ mkShapeA (embed p) (evalMat ePoly (embed p)))
          (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
          q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) := by
  classical
  intro huniq
  obtain ⟨detP, hdetP_ne, hdetP⟩ := hdetPoly
  obtain ⟨ep, hep⟩ := he_pull
  -- Case 1: ep = 0 (e vanishes identically on the ambient group) -> scaleU c gives 2nd solution!
  by_cases hep0 : ep = 0
  · let slotDet : Fin 4 → MvPolynomial (Fin 4 × Fin m) K :=
      fun k ↦ rename (fun i : Fin m ↦ (k, i)) detP
    have hslot_ne : ∀ k : Fin 4, slotDet k ≠ 0 := fun k h0 ↦
      hdetP_ne (rename_injective (fun i : Fin m ↦ (k, i)) (fun _ _ h ↦ congrArg Prod.snd h)
        (by simpa [slotDet] using h0))
    have hdet4_ne : slotDet 0 * slotDet 1 * slotDet 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hslot_ne 0) (hslot_ne 1)) (hslot_ne 2)
    obtain ⟨D, hD, H⟩ := huniq.and ⟨slotDet 0 * slotDet 1 * slotDet 2, hdet4_ne, fun x hx ↦ hx⟩
    obtain ⟨x, hx⟩ := exists_eval_ne_zero hD
    obtain ⟨hux, hdetx⟩ := H x hx
    let q : Quadruple (Fin m → K) :=
      (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))
    have hsol := (hux (R q)).mpr rfl
    have hA : ∀ p, IsShapeA (mkShapeA (embed p) (evalMat ePoly (embed p))) :=
      fun p ↦ mkShapeA_isShapeA _ _
    rw [shapeA_localEquation4_iff _ hA] at hsol
    obtain ⟨h3, -, -, -, -, -⟩ := hsol
    have hdetU : (embed (R q).1).det ≠ 0 := by
      have hdetM := congrArg Matrix.det h3
      have htop : ∀ p, topLeft (mkShapeA (embed p) (evalMat ePoly (embed p))) = embed p :=
        fun p ↦ topLeft_mkShapeA _ _
      simp only [htop, det_fwdProd, det_revProd] at hdetM
      simp only [map_mul, slotDet, eval_rename, mul_ne_zero_iff] at hdetx
      have hX : (embed q.1).det ≠ 0 := by rw [hdetP]; exact hdetx.1.1
      have hY : (embed q.2.1).det ≠ 0 := by rw [hdetP]; exact hdetx.1.2
      have hZ : (embed q.2.2.1).det ≠ 0 := by rw [hdetP]; exact hdetx.2
      intro h0; rw [h0, zero_mul, zero_mul] at hdetM
      exact mul_ne_zero (mul_ne_zero hZ hY) hX hdetM.symm
    obtain ⟨c, hc0, hc1⟩ : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
      exact ⟨c, fun h ↦ hc (by simp [h]), fun h ↦ hc (by simp [h])⟩
    obtain ⟨u', hu'⟩ := (hclosed (R q).1 c 1 hc0 one_ne_zero).1
    obtain ⟨w', hw'⟩ := (hclosed (R q).2.2.1 c 1 hc0 one_ne_zero).2.2
    have hsol2 : LocalEquation4 (fun p ↦ mkShapeA (embed p) (evalMat ePoly (embed p))) q
        (u', (R q).2.1, w', (R q).2.2.2) := by
      rw [shapeA_localEquation4_iff _ hA]
      have hV1 : scaleV (1 : K) (embed (R q).2.1) = embed (R q).2.1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [scaleV]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [LocalEquation, topLeft_mkShapeA] at h3 ⊢
        rw [hu', hw']; nth_rw 1 [← hV1]; rw [fwdProd_scale2 hc0 one_ne_zero]; exact h3
      · simp [mkShapeA, hep, hep0]
      · simp [mkShapeA, hep, hep0]
      · simp [mkShapeA, hep, hep0]
      · simp [mkShapeA, hep, hep0]
      · simp [mkShapeA, hep, hep0]
    have heq := (hux _).mp hsol2
    have hu_eq : u' = (R q).1 := congrArg Prod.fst heq
    rw [hu_eq] at hu'
    have h01 : c * embed (R q).1 0 1 = embed (R q).1 0 1 := (congrFun (congrFun hu' 0) 1).symm
    have h11 : c * embed (R q).1 1 1 = embed (R q).1 1 1 := (congrFun (congrFun hu' 1) 1).symm
    by_cases hU01 : embed (R q).1 0 1 = 0
    · by_cases hU11 : embed (R q).1 1 1 = 0
      · exact hdetU (by simp [Matrix.det_fin_two, hU01, hU11])
      · exact hc1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h11 : (c - 1) * embed (R q).1 1 1 = 0)).resolve_right hU11))
    · exact hc1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h01 : (c - 1) * embed (R q).1 0 1 = 0)).resolve_right hU01))
  -- Case 2: ep ≠ 0 -> pick a generic point with all det ≠ 0 and e(X), e(Y) ≠ 0, apply master lemma!
  · let slotP : Fin 4 → MvPolynomial (Fin m) K → MvPolynomial (Fin 4 × Fin m) K :=
      fun k P ↦ rename (fun i : Fin m ↦ (k, i)) P
    have hslot_ne : ∀ (k : Fin 4) {P : MvPolynomial (Fin m) K}, P ≠ 0 → slotP k P ≠ 0 :=
      fun k P hP h0 ↦ hP (rename_injective (fun i : Fin m ↦ (k, i))
        (fun _ _ h ↦ congrArg Prod.snd h) (by simpa [slotP] using h0))
    let G : MvPolynomial (Fin 4 × Fin m) K :=
      slotP 0 detP * slotP 1 detP * slotP 2 detP * slotP 3 detP * slotP 0 ep * slotP 1 ep
    have hG_ne : G ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hslot_ne 0 hdetP_ne) (hslot_ne 1 hdetP_ne)) (hslot_ne 2 hdetP_ne))
        (hslot_ne 3 hdetP_ne)) (hslot_ne 0 hep0)) (hslot_ne 1 hep0)
    obtain ⟨D, hD, H⟩ := huniq.and ⟨G, hG_ne, fun x hx ↦ hx⟩
    obtain ⟨x, hx⟩ := exists_eval_ne_zero hD
    obtain ⟨hux, hGx⟩ := H x hx
    simp only [G, map_mul, slotP, eval_rename, mul_ne_zero_iff] at hGx
    obtain ⟨⟨⟨⟨⟨hdX, hdY⟩, hdZ⟩, hdT⟩, heX⟩, heY⟩ := hGx
    let q : Quadruple (Fin m → K) :=
      (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))
    have hsol := (hux (R q)).mpr rfl
    have hsolM : LocalEquation4 (fun M ↦ mkShapeA M (evalMat ePoly M))
        (embed q.1, embed q.2.1, embed q.2.2.1, embed q.2.2.2)
        (embed (R q).1, embed (R q).2.1, embed (R q).2.2.1, embed (R q).2.2.2) := hsol
    have hA : ∀ M, IsShapeA (mkShapeA M (evalMat ePoly M)) := fun M ↦ mkShapeA_isShapeA _ _
    have hsolM' := (shapeA_localEquation4_iff _ hA _ _).mp hsolM
    obtain ⟨h3, h00, h01, h10, h11, -⟩ := hsolM'
    have hdetUV : (embed (R q).1).det ≠ 0 ∧ (embed (R q).2.1).det ≠ 0 := by
      have hdetM := congrArg Matrix.det h3
      have htop : ∀ M, topLeft (mkShapeA M (evalMat ePoly M)) = M := fun M ↦ topLeft_mkShapeA _ _
      simp only [htop, det_fwdProd, det_revProd] at hdetM
      have hX : (embed q.1).det ≠ 0 := by rw [hdetP]; exact hdX
      have hY : (embed q.2.1).det ≠ 0 := by rw [hdetP]; exact hdY
      have hZ : (embed q.2.2.1).det ≠ 0 := by rw [hdetP]; exact hdZ
      have hprod : (embed (R q).1).det * (embed (R q).2.1).det * (embed (R q).2.2.1).det ≠ 0 := by
        rw [hdetM]; exact mul_ne_zero (mul_ne_zero hZ hY) hX
      exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hprod),
        right_ne_zero_of_mul (left_ne_zero_of_mul hprod)⟩
    have heUV : evalMat ePoly (embed (R q).1) ≠ 0 ∧ evalMat ePoly (embed (R q).2.1) ≠ 0 := by
      simp only [mkShapeA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
      have hdet_eq : evalMat ePoly (embed (R q).1) * evalMat ePoly (embed (R q).2.1) *
          (embed (R q).2.2.2).det =
          evalMat ePoly (embed q.1) * evalMat ePoly (embed q.2.1) * (embed q.2.2.2).det := by
        simp only [Matrix.det_fin_two]
        calc evalMat ePoly (embed (R q).1) * evalMat ePoly (embed (R q).2.1) *
              (embed (R q).2.2.2 0 0 * embed (R q).2.2.2 1 1 -
                embed (R q).2.2.2 0 1 * embed (R q).2.2.2 1 0)
            = (evalMat ePoly (embed (R q).1) * embed (R q).2.2.2 0 0) *
                (evalMat ePoly (embed (R q).2.1) * embed (R q).2.2.2 1 1) -
              (evalMat ePoly (embed (R q).1) * embed (R q).2.2.2 0 1) *
                (evalMat ePoly (embed (R q).2.1) * embed (R q).2.2.2 1 0) := by ring
          _ = (evalMat ePoly (embed q.1) * embed q.2.2.2 0 0) *
                (evalMat ePoly (embed q.2.1) * embed q.2.2.2 1 1) -
              (evalMat ePoly (embed q.2.1) * embed q.2.2.2 0 1) *
                (evalMat ePoly (embed q.1) * embed q.2.2.2 1 0) := by rw [h00, h01, h10, h11]
          _ = evalMat ePoly (embed q.1) * evalMat ePoly (embed q.2.1) *
              (embed q.2.2.2 0 0 * embed q.2.2.2 1 1 -
                embed q.2.2.2 0 1 * embed q.2.2.2 1 0) := by ring
      have hT : (embed q.2.2.2).det ≠ 0 := by rw [hdetP]; exact hdT
      have hRHS : evalMat ePoly (embed q.1) * evalMat ePoly (embed q.2.1) * (embed q.2.2.2).det ≠ 0 := by
        rw [hep, hep]; exact mul_ne_zero (mul_ne_zero heX heY) hT
      have hLHS : evalMat ePoly (embed (R q).1) * evalMat ePoly (embed (R q).2.1) *
          (embed (R q).2.2.2).det ≠ 0 := by rwa [hdet_eq]
      exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hLHS),
        right_ne_zero_of_mul (left_ne_zero_of_mul hLHS)⟩
    obtain ⟨sx, sy, R', hsx, hsy, hR'eq, hneM, hsol2M⟩ :=
      exists_second_solution_3dim_fibre ePoly hsolM hdetUV.1 hdetUV.2 heUV.1 heUV.2
    obtain ⟨u', hu'⟩ := (hclosed (R q).1 sx sy hsx hsy).1
    obtain ⟨v', hv'⟩ := (hclosed (R q).2.1 sx sy hsx hsy).2.1
    obtain ⟨w', hw'⟩ := (hclosed (R q).2.2.1 sx sy hsx hsy).2.2
    obtain ⟨r', hr'⟩ := hclosed_tlr q.2.2.2 (evalMat ePoly (embed q.1))
      (evalMat ePoly (embed q.2.1)) (evalMat ePoly (scaleU sx (embed (R q).1)))
      (evalMat ePoly (scaleV sy (embed (R q).2.1)))
    have hr'2 : embed r' = R' := hr'.trans hR'eq.symm
    have hsol2 : LocalEquation4 (fun p ↦ mkShapeA (embed p) (evalMat ePoly (embed p))) q
        (u', v', w', r') := by
      show LocalEquation4 (fun M ↦ mkShapeA M (evalMat ePoly M))
        (embed q.1, embed q.2.1, embed q.2.2.1, embed q.2.2.2)
        (embed u', embed v', embed w', embed r')
      rwa [hu', hv', hw', hr'2]
    have heq := (hux (u', v', w', r')).mp hsol2
    apply hneM
    rw [← hu', ← hv', ← hw', ← hr'2]
    have h1 : u' = (R q).1 := congrArg Prod.fst heq
    have h2 : v' = (R q).2.1 := congrArg (fun t ↦ t.2.1) heq
    have h3' : w' = (R q).2.2.1 := congrArg (fun t ↦ t.2.2.1) heq
    have h4 : r' = (R q).2.2.2 := congrArg (fun t ↦ t.2.2.2) heq
    rw [h1, h2, h3', h4]

/-- **1. Full `GL₂` no-go:** over any algebraically closed field `K`, NO polynomial `e(a, b, c, d)`
of ANY degree yields generically unique outputs for `[[a, b, 0], [c, d, 0], [0, 0, e]]`. -/
theorem gl2Full_poly_not_generically_unique [IsAlgClosed K]
    (e : MvPolynomial (Fin 4) K)
    (R : Quadruple (Fin 4 → K) → Quadruple (Fin 4 → K)) :
    ¬ Generically fun x : Fin 4 × Fin 4 → K ↦
      ∀ q' : Quadruple (Fin 4 → K),
        LocalEquation4 (fun p ↦ mkShapeA !![p 0, p 1; p 2, p 3] (eval p e))
          (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
          q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) := by
  let embed : (Fin 4 → K) → Matrix (Fin 2) (Fin 2) K := fun p ↦ !![p 0, p 1; p 2, p 3]
  have hev : ∀ p, evalMat e (embed p) = eval p e := fun p ↦ by
    unfold evalMat embed; exact congrArg (fun f ↦ eval f e) (by funext i; fin_cases i <;> rfl)
  have hmain := ambient_subspace_not_generically_unique embed
    (fun p q h ↦ by
      funext i; fin_cases i
      · exact congrFun (congrFun h 0) 0
      · exact congrFun (congrFun h 0) 1
      · exact congrFun (congrFun h 1) 0
      · exact congrFun (congrFun h 1) 1)
    ⟨X 0 * X 3 - X 1 * X 2,
      fun h0 ↦ by have := congrArg (eval ![(1 : K), 0, 0, 1]) h0; simp at this,
      fun p ↦ by simp [embed, Matrix.det_fin_two_of]⟩
    (fun p x y _ _ ↦
      ⟨⟨![p 0, x * p 1, p 2, x * p 3], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleU]⟩,
       ⟨![p 0, y * p 1, p 2, y * p 3], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleV]⟩,
       ⟨![x⁻¹ * p 0, x⁻¹ * p 1, y⁻¹ * p 2, y⁻¹ * p 3], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleW]⟩⟩)
    (fun p ex ey eu ev ↦
      ⟨![ex / eu * p 0, ey / eu * p 1, ex / ev * p 2, ey / ev * p 3],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, tlrScale]⟩)
    e ⟨e, hev⟩ R
  simpa only [embed, hev] using hmain

/-- **2. Lower Borel `B₂ᵀ` no-go:** over any algebraically closed field `K`, NO polynomial `e(a, c, d)`
of ANY degree yields generically unique outputs for `[[a, 0, 0], [c, d, 0], [0, 0, e]]`. -/
theorem lowerBorel_poly_not_generically_unique [IsAlgClosed K]
    (e : MvPolynomial (Fin 3) K)
    (R : Quadruple (Fin 3 → K) → Quadruple (Fin 3 → K)) :
    ¬ Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Quadruple (Fin 3 → K),
        LocalEquation4 (fun p ↦ mkShapeA !![p 0, 0; p 1, p 2] (eval p e))
          (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
          q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) := by
  let embed : (Fin 3 → K) → Matrix (Fin 2) (Fin 2) K := fun p ↦ !![p 0, 0; p 1, p 2]
  let e4 : MvPolynomial (Fin 4) K := rename ![0, 2, 3] e
  have hev : ∀ p, evalMat e4 (embed p) = eval p e := fun p ↦ by
    unfold evalMat e4 embed; rw [eval_rename]
    exact congrArg (fun f ↦ eval f e) (by funext i; fin_cases i <;> rfl)
  have hmain := ambient_subspace_not_generically_unique embed
    (fun p q h ↦ by
      funext i; fin_cases i
      · exact congrFun (congrFun h 0) 0
      · exact congrFun (congrFun h 1) 0
      · exact congrFun (congrFun h 1) 1)
    ⟨X 0 * X 2,
      mul_ne_zero (X_ne_zero 0) (X_ne_zero 2),
      fun p ↦ by simp [embed, Matrix.det_fin_two_of]⟩
    (fun p x y _ _ ↦
      ⟨⟨![p 0, p 1, x * p 2], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleU]⟩,
       ⟨![p 0, p 1, y * p 2], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleV]⟩,
       ⟨![x⁻¹ * p 0, y⁻¹ * p 1, y⁻¹ * p 2], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleW]⟩⟩)
    (fun p ex ey eu ev ↦
      ⟨![ex / eu * p 0, ex / ev * p 1, ey / ev * p 2],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, tlrScale]⟩)
    e4 ⟨e, hev⟩ R
  simpa only [embed, hev] using hmain

/-- **3. Upper Borel `B₂` no-go:** over any algebraically closed field `K`, NO polynomial `e(a, b, d)`
of ANY degree yields generically unique outputs for `[[a, b, 0], [0, d, 0], [0, 0, e]]`. -/
theorem upperBorel_poly_not_generically_unique [IsAlgClosed K]
    (e : MvPolynomial (Fin 3) K)
    (R : Quadruple (Fin 3 → K) → Quadruple (Fin 3 → K)) :
    ¬ Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Quadruple (Fin 3 → K),
        LocalEquation4 (fun p ↦ mkShapeA !![p 0, p 1; 0, p 2] (eval p e))
          (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
          q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) := by
  let embed : (Fin 3 → K) → Matrix (Fin 2) (Fin 2) K := fun p ↦ !![p 0, p 1; 0, p 2]
  let e4 : MvPolynomial (Fin 4) K := rename ![0, 1, 3] e
  have hev : ∀ p, evalMat e4 (embed p) = eval p e := fun p ↦ by
    unfold evalMat e4 embed; rw [eval_rename]
    exact congrArg (fun f ↦ eval f e) (by funext i; fin_cases i <;> rfl)
  have hmain := ambient_subspace_not_generically_unique embed
    (fun p q h ↦ by
      funext i; fin_cases i
      · exact congrFun (congrFun h 0) 0
      · exact congrFun (congrFun h 0) 1
      · exact congrFun (congrFun h 1) 1)
    ⟨X 0 * X 2,
      mul_ne_zero (X_ne_zero 0) (X_ne_zero 2),
      fun p ↦ by simp [embed, Matrix.det_fin_two_of]⟩
    (fun p x y _ _ ↦
      ⟨⟨![p 0, x * p 1, x * p 2], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleU]⟩,
       ⟨![p 0, y * p 1, y * p 2], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleV]⟩,
       ⟨![x⁻¹ * p 0, x⁻¹ * p 1, y⁻¹ * p 2], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleW]⟩⟩)
    (fun p ex ey eu ev ↦
      ⟨![ex / eu * p 0, ey / eu * p 1, ey / ev * p 2],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, tlrScale]⟩)
    e4 ⟨e, hev⟩ R
  simpa only [embed, hev] using hmain

/-- **4. Full Diagonal no-go:** over any algebraically closed field `K`, NO polynomial `e(a, d)`
of ANY degree yields generically unique outputs for `[[a, 0, 0], [0, d, 0], [0, 0, e]]`. -/
theorem diagFull_poly_not_generically_unique [IsAlgClosed K]
    (e : MvPolynomial (Fin 2) K)
    (R : Quadruple (Fin 2 → K) → Quadruple (Fin 2 → K)) :
    ¬ Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (Fin 2 → K),
        LocalEquation4 (fun p ↦ mkShapeA !![p 0, 0; 0, p 1] (eval p e))
          (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
          q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) := by
  let embed : (Fin 2 → K) → Matrix (Fin 2) (Fin 2) K := fun p ↦ !![p 0, 0; 0, p 1]
  let e4 : MvPolynomial (Fin 4) K := rename ![0, 3] e
  have hev : ∀ p, evalMat e4 (embed p) = eval p e := fun p ↦ by
    unfold evalMat e4 embed; rw [eval_rename]
    exact congrArg (fun f ↦ eval f e) (by funext i; fin_cases i <;> rfl)
  have hmain := ambient_subspace_not_generically_unique embed
    (fun p q h ↦ by
      funext i; fin_cases i
      · exact congrFun (congrFun h 0) 0
      · exact congrFun (congrFun h 1) 1)
    ⟨X 0 * X 1,
      mul_ne_zero (X_ne_zero 0) (X_ne_zero 1),
      fun p ↦ by simp [embed, Matrix.det_fin_two_of]⟩
    (fun p x y _ _ ↦
      ⟨⟨![p 0, x * p 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleU]⟩,
       ⟨![p 0, y * p 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleV]⟩,
       ⟨![x⁻¹ * p 0, y⁻¹ * p 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleW]⟩⟩)
    (fun p ex ey eu ev ↦
      ⟨![ex / eu * p 0, ey / ev * p 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, tlrScale]⟩)
    e4 ⟨e, hev⟩ R
  simpa only [embed, hev] using hmain

/-- **5. Full Antidiagonal no-go:** over any algebraically closed field `K`, NO polynomial `e(b, c)`
of ANY degree yields generically unique outputs for `[[0, b, 0], [c, 0, 0], [0, 0, e]]`. -/
theorem antiDiagFull_poly_not_generically_unique [IsAlgClosed K]
    (e : MvPolynomial (Fin 2) K)
    (R : Quadruple (Fin 2 → K) → Quadruple (Fin 2 → K)) :
    ¬ Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (Fin 2 → K),
        LocalEquation4 (fun p ↦ mkShapeA !![0, p 0; p 1, 0] (eval p e))
          (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
          q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) := by
  let embed : (Fin 2 → K) → Matrix (Fin 2) (Fin 2) K := fun p ↦ !![0, p 0; p 1, 0]
  let e4 : MvPolynomial (Fin 4) K := rename ![1, 2] e
  have hev : ∀ p, evalMat e4 (embed p) = eval p e := fun p ↦ by
    unfold evalMat e4 embed; rw [eval_rename]
    exact congrArg (fun f ↦ eval f e) (by funext i; fin_cases i <;> rfl)
  have hmain := ambient_subspace_not_generically_unique embed
    (fun p q h ↦ by
      funext i; fin_cases i
      · exact congrFun (congrFun h 0) 1
      · exact congrFun (congrFun h 1) 0)
    ⟨-(X 0 * X 1),
      neg_ne_zero.mpr (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)),
      fun p ↦ by simp [embed, Matrix.det_fin_two_of]⟩
    (fun p x y _ _ ↦
      ⟨⟨![x * p 0, p 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleU]⟩,
       ⟨![y * p 0, p 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleV]⟩,
       ⟨![x⁻¹ * p 0, y⁻¹ * p 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, scaleW]⟩⟩)
    (fun p ex ey eu ev ↦
      ⟨![ey / eu * p 0, ex / ev * p 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [embed, tlrScale]⟩)
    e4 ⟨e, hev⟩ R
  simpa only [embed, hev] using hmain

end AmbientGroups

/-! ### Part 3: Exact Transpose and Anti-Transpose Mirrors of `a1LowerTri` and `a1Full` -/

section Mirrors

variable {K : Type*} [Field K]

/-- Upper-triangular `a = 1` block `[[1, b, 0], [0, d, 0], [0, 0, e(b, d)]]`. -/
def a1UpperTriBlock (e : K × K → K) (l : K × K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, l.1, 0; 0, l.2, 0; 0, 0, e l]

theorem a1UpperTriBlock_eq_transpose (e : K × K → K) (l : K × K) :
    a1UpperTriBlock e l = (a1LowerTriBlock e l)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a1UpperTriBlock, a1LowerTriBlock]

/-- **Arbitrary-degree `a1UpperTri` no-go (exact transpose mirror of `a1LowerTri_poly_not_birational`):**
over any algebraically closed field `K` of characteristic zero, NO polynomial `e(b, d)` of ANY
degree makes `[[1, b, 0], [0, d, 0], [0, 0, e(b, d)]]` two-sided birational! -/
theorem a1UpperTri_poly_not_birational [IsAlgClosed K] [CharZero K]
    (e : MvPolynomial (Fin 2) K)
    (R R' : Quadruple (K × K) → Quadruple (K × K))
    (huniq : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (a1UpperTriBlock (eval2 e))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))))
    (hinv : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q : Quadruple (K × K),
        LocalEquation4 (a1UpperTriBlock (eval2 e)) q
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
          q = R' ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) :
    False := by
  have hfn : a1UpperTriBlock (eval2 e) = fun l ↦ (a1LowerTriBlock (eval2 e) l)ᵀ :=
    funext (a1UpperTriBlock_eq_transpose (eval2 e))
  have h1 : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (eval2 e))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = R' ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) :=
    hinv.mono fun x hx q' ↦ by
      rw [localEquation4_transpose_iff, ← hfn]; exact hx q'
  have h2 : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (eval2 e)) q
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
          q = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) :=
    huniq.mono fun x hx q ↦ by
      rw [localEquation4_transpose_iff, ← hfn]; exact hx q
  exact a1LowerTri_poly_not_birational e R' R h1 h2

/-- Reversing the 4 slots in `Fin 4 × Fin m` for `antiTranspose` mirrors. -/
private def revSlotsM (m : ℕ) : Equiv.Perm (Fin 4 × Fin m) where
  toFun p := (![3, 2, 1, 0] p.1, p.2)
  invFun p := (![3, 2, 1, 0] p.1, p.2)
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> rfl

/-- `ShapeA'` mirror of `a1LowerTri`: `[[e(c, d), 0, 0], [0, d, 0], [0, c, 1]]`. -/
def shapeA'D1LowerTriBlock (e : K × K → K) (l : K × K) : Matrix (Fin 3) (Fin 3) K :=
  !![e l, 0, 0; 0, l.2, 0; 0, l.1, 1]

/-- `ShapeA'` mirror of `a1Full`: `[[e(b, c, d), 0, 0], [0, d, b], [0, c, 1]]`. -/
noncomputable def shapeA'D1FullBlock (e : MvPolynomial (Fin 3) K) (l : K × K × K) :
    Matrix (Fin 3) (Fin 3) K :=
  !![eval ![l.1, l.2.1, l.2.2] e, 0, 0; 0, l.2.2, l.1; 0, l.2.1, 1]

theorem shapeA'D1LowerTriBlock_eq_antiTranspose (e : K × K → K) (l : K × K) :
    shapeA'D1LowerTriBlock e l = antiTranspose (a1LowerTriBlock e l) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shapeA'D1LowerTriBlock, a1LowerTriBlock, antiTranspose,
      SGaugeN4.ZeroPatternClassification.rev3]

theorem shapeA'D1FullBlock_eq_antiTranspose (e : MvPolynomial (Fin 3) K) (l : K × K × K) :
    shapeA'D1FullBlock e l = antiTranspose (a1FullBlock e l) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shapeA'D1FullBlock, a1FullBlock, ShapeAArbitraryDeg.eval3, antiTranspose,
      SGaugeN4.ZeroPatternClassification.rev3]

/-- **Arbitrary-degree `ShapeA'` `d = 1` lower-triangular no-go** (exact `antiTranspose` mirror of
`a1LowerTri_poly_not_birational`). -/
theorem shapeA'_d1LowerTri_poly_not_birational [IsAlgClosed K] [CharZero K]
    (e : MvPolynomial (Fin 2) K)
    (R R' : Quadruple (K × K) → Quadruple (K × K))
    (huniq : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (shapeA'D1LowerTriBlock (eval2 e))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))))
    (hinv : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q : Quadruple (K × K),
        LocalEquation4 (shapeA'D1LowerTriBlock (eval2 e)) q
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
          q = R' ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) :
    False := by
  have hfn : shapeA'D1LowerTriBlock (eval2 e) = fun l ↦ antiTranspose (a1LowerTriBlock (eval2 e) l) :=
    funext (shapeA'D1LowerTriBlock_eq_antiTranspose (eval2 e))
  have hcomp : ∀ {P : (Fin 4 × Fin 2 → K) → Prop}, Generically P →
      Generically (fun x ↦ P (x ∘ revSlotsM 2)) := by
    intro P ⟨D, hD, H⟩
    exact ⟨rename (revSlotsM 2) D, fun h0 ↦
      hD (rename_injective _ (revSlotsM 2).injective (by rw [h0, map_zero])),
      fun x hx ↦ H _ (by rwa [eval_rename] at hx)⟩
  let Rrev : Quadruple (K × K) → Quadruple (K × K) := fun q ↦ revQuad (R (revQuad q))
  let R'rev : Quadruple (K × K) → Quadruple (K × K) := fun q ↦ revQuad (R' (revQuad q))
  have h1 : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (eval2 e))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = Rrev ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) :=
    (hcomp huniq).mono fun x hx q' ↦ by
      rw [localEquation4_antiTranspose_iff, ← hfn]
      have hq : ((x (revSlotsM 2 (0, 0)), x (revSlotsM 2 (0, 1))),
          (x (revSlotsM 2 (1, 0)), x (revSlotsM 2 (1, 1))),
          (x (revSlotsM 2 (2, 0)), x (revSlotsM 2 (2, 1))),
          (x (revSlotsM 2 (3, 0)), x (revSlotsM 2 (3, 1)))) =
        revQuad ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) := rfl
      have := hx (revQuad q')
      simp only [Function.comp_apply, hq] at this
      rw [this]
      constructor
      · intro h; simp [Rrev, ← h]
      · intro h; simp [Rrev] at h; rw [h]; simp
  have h2 : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (eval2 e)) q
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
          q = R'rev ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) :=
    (hcomp hinv).mono fun x hx q ↦ by
      rw [localEquation4_antiTranspose_iff, ← hfn]
      have hq : ((x (revSlotsM 2 (0, 0)), x (revSlotsM 2 (0, 1))),
          (x (revSlotsM 2 (1, 0)), x (revSlotsM 2 (1, 1))),
          (x (revSlotsM 2 (2, 0)), x (revSlotsM 2 (2, 1))),
          (x (revSlotsM 2 (3, 0)), x (revSlotsM 2 (3, 1)))) =
        revQuad ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) := rfl
      have := hx (revQuad q)
      simp only [Function.comp_apply, hq] at this
      rw [this]
      constructor
      · intro h; simp [R'rev, ← h]
      · intro h; simp [R'rev] at h; rw [h]; simp
  exact a1LowerTri_poly_not_birational e Rrev R'rev h1 h2

/-- **Arbitrary-degree `ShapeA'` `d = 1` full no-go** (exact `antiTranspose` mirror of
`a1Full_poly_not_generically_unique`). -/
theorem shapeA'_d1Full_poly_not_generically_unique [IsAlgClosed K] [CharZero K]
    (e : MvPolynomial (Fin 3) K)
    (R : Quadruple (K × K × K) → Quadruple (K × K × K)) :
    ¬ Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Quadruple (K × K × K),
        LocalEquation4 (shapeA'D1FullBlock e)
          ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
           (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) q' ↔
          q' = R ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
                  (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) := by
  intro huniq
  have hfn : shapeA'D1FullBlock e = fun l ↦ antiTranspose (a1FullBlock e l) :=
    funext (shapeA'D1FullBlock_eq_antiTranspose e)
  have hcomp : ∀ {P : (Fin 4 × Fin 3 → K) → Prop}, Generically P →
      Generically (fun x ↦ P (x ∘ revSlotsM 3)) := by
    intro P ⟨D, hD, H⟩
    exact ⟨rename (revSlotsM 3) D, fun h0 ↦
      hD (rename_injective _ (revSlotsM 3).injective (by rw [h0, map_zero])),
      fun x hx ↦ H _ (by rwa [eval_rename] at hx)⟩
  let Rrev : Quadruple (K × K × K) → Quadruple (K × K × K) := fun q ↦ revQuad (R (revQuad q))
  have h1 : Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Quadruple (K × K × K),
        LocalEquation4 (a1FullBlock e)
          ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
           (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) q' ↔
          q' = Rrev ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
                     (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) :=
    (hcomp huniq).mono fun x hx q' ↦ by
      rw [localEquation4_antiTranspose_iff, ← hfn]
      have hq : ((x (revSlotsM 3 (0, 0)), x (revSlotsM 3 (0, 1)), x (revSlotsM 3 (0, 2))),
          (x (revSlotsM 3 (1, 0)), x (revSlotsM 3 (1, 1)), x (revSlotsM 3 (1, 2))),
          (x (revSlotsM 3 (2, 0)), x (revSlotsM 3 (2, 1)), x (revSlotsM 3 (2, 2))),
          (x (revSlotsM 3 (3, 0)), x (revSlotsM 3 (3, 1)), x (revSlotsM 3 (3, 2)))) =
        revQuad ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
                 (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) := rfl
      have := hx (revQuad q')
      simp only [Function.comp_apply, hq] at this
      rw [this]
      constructor
      · intro h; simp [Rrev, ← h]
      · intro h; simp [Rrev] at h; rw [h]; simp
  exact a1Full_poly_not_generically_unique e Rrev h1

end Mirrors

/-! ### Part 4: Integral-Domain Decoupling & Complete `d = 1` / `SL₂` / `{det B = a}` / `{det B = d}` Analysis -/

section OneDimFibreDecoupling

variable {K : Type*} [Field K]

/-- **Integral-Domain Decoupling Lemma:** over an infinite field `K`, if a finite family of
polynomials `P : α → MvPolynomial (Fin m) K` (indexed by `S : Finset α`) covers a nonempty
Zariski-open set `{D ≠ 0}` (i.e. every point `t` with `D(t) ≠ 0` is a root of some `P s`, `s ∈ S`),
then there exists a SINGLE fixed `s₀ ∈ S` such that `P s₀ = 0` identically! -/
theorem exists_identically_zero_of_finset_cover [Infinite K] {α : Type*} {m : ℕ}
    (S : Finset α) (P : α → MvPolynomial (Fin m) K) {D : MvPolynomial (Fin m) K} (hD : D ≠ 0)
    (hcov : ∀ t : Fin m → K, eval t D ≠ 0 → ∃ s ∈ S, eval t (P s) = 0) :
    ∃ s₀ ∈ S, P s₀ = 0 := by
  have hprod : D * ∏ s ∈ S, P s = 0 := by
    refine MvPolynomial.funext fun t ↦ ?_
    rw [map_mul, map_zero]
    by_cases hDt : eval t D = 0
    · rw [hDt, zero_mul]
    · obtain ⟨s, hs, hPs⟩ := hcov t hDt
      rw [map_prod, Finset.prod_eq_zero hs hPs, mul_zero]
  have hfin : ∏ s ∈ S, P s = 0 := (mul_eq_zero.mp hprod).resolve_left hD
  exact Finset.prod_eq_zero_iff.mp hfin

/-- **Exact determinant identities in `ShapeA`:**
1. On `SL₂` (`det B = 1`), `det B(r) = 1 ↔ e(u) * e(v) = e(x) * e(y)`.
2. On `{det B = a}` (`det B = B 0 0 ≠ 0`), `det B(r) = a(r) ↔ e(v) = e(y)`.
3. On `{det B = d}` (`det B = B 1 1 ≠ 0`), `det B(r) = d(r) ↔ e(u) = e(x)`.
4. On `{d = 1}` (`B 1 1 = 1`), `d(r) = 1 ↔ e(v) = e(y)`. -/
theorem sl2Full_det_eq_one_iff {X Y Z T U V W R : Matrix (Fin 2) (Fin 2) K}
    {ex ey ez et eu ev ew er : K}
    (hsol : LocalEquation4 id (mkShapeA X ex, mkShapeA Y ey, mkShapeA Z ez, mkShapeA T et)
      (mkShapeA U eu, mkShapeA V ev, mkShapeA W ew, mkShapeA R er))
    (hdetT : T.det = 1) (heu : eu ≠ 0) (hev : ev ≠ 0) :
    R.det = 1 ↔ eu * ev = ex * ey := by
  have hA : ∀ M : Matrix (Fin 3) (Fin 3) K, True := fun _ ↦ trivial
  have hdecomp := (shapeA_localEquation4_iff (fun p : Matrix (Fin 2) (Fin 2) K × K ↦ mkShapeA p.1 p.2)
    (fun p ↦ mkShapeA_isShapeA p.1 p.2) ((X, ex), (Y, ey), (Z, ez), (T, et))
    ((U, eu), (V, ev), (W, ew), (R, er))).mp hsol
  obtain ⟨-, h00, h01, h10, h11, -⟩ := hdecomp
  simp only [mkShapeA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hdet_mul : eu * ev * R.det = ex * ey * T.det := by
    simp only [Matrix.det_fin_two]
    calc eu * ev * (R 0 0 * R 1 1 - R 0 1 * R 1 0)
        = (eu * R 0 0) * (ev * R 1 1) - (eu * R 0 1) * (ev * R 1 0) := by ring
      _ = (ex * T 0 0) * (ey * T 1 1) - (ey * T 0 1) * (ex * T 1 0) := by rw [h00, h01, h10, h11]
      _ = ex * ey * (T 0 0 * T 1 1 - T 0 1 * T 1 0) := by ring
  rw [hdetT, mul_one] at hdet_mul
  constructor
  · intro hR; rw [hR, mul_one] at hdet_mul; exact hdet_mul
  · intro he; rw [he] at hdet_mul
    have hmul : ex * ey * (R.det - 1) = 0 := by linear_combination hdet_mul
    have hexy : ex * ey ≠ 0 := by rw [← he]; exact mul_ne_zero heu hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hexy)

theorem detEqA_iff {X Y Z T U V W R : Matrix (Fin 2) (Fin 2) K}
    {ex ey ez et eu ev ew er : K}
    (hsol : LocalEquation4 id (mkShapeA X ex, mkShapeA Y ey, mkShapeA Z ez, mkShapeA T et)
      (mkShapeA U eu, mkShapeA V ev, mkShapeA W ew, mkShapeA R er))
    (hdetT : T.det = T 0 0) (haT : T 0 0 ≠ 0) (hex : ex ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0) :
    R.det = R 0 0 ↔ ev = ey := by
  have hdecomp := (shapeA_localEquation4_iff (fun p : Matrix (Fin 2) (Fin 2) K × K ↦ mkShapeA p.1 p.2)
    (fun p ↦ mkShapeA_isShapeA p.1 p.2) ((X, ex), (Y, ey), (Z, ez), (T, et))
    ((U, eu), (V, ev), (W, ew), (R, er))).mp hsol
  obtain ⟨-, h00, h01, h10, h11, -⟩ := hdecomp
  simp only [mkShapeA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hdet_mul : eu * ev * R.det = ex * ey * T.det := by
    simp only [Matrix.det_fin_two]
    calc eu * ev * (R 0 0 * R 1 1 - R 0 1 * R 1 0)
        = (eu * R 0 0) * (ev * R 1 1) - (eu * R 0 1) * (ev * R 1 0) := by ring
      _ = (ex * T 0 0) * (ey * T 1 1) - (ey * T 0 1) * (ex * T 1 0) := by rw [h00, h01, h10, h11]
      _ = ex * ey * (T 0 0 * T 1 1 - T 0 1 * T 1 0) := by ring
  rw [hdetT] at hdet_mul
  constructor
  · intro hR
    rw [hR] at hdet_mul
    have hfac : (ex * T 0 0) * (ev - ey) = 0 := by
      calc (ex * T 0 0) * (ev - ey)
          = (eu * R 0 0) * ev - ex * ey * T 0 0 := by rw [h00]; ring
        _ = eu * ev * R 0 0 - ex * ey * T 0 0 := by ring
        _ = 0 := sub_eq_zero.mpr hdet_mul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hex haT))
  · intro hevy
    rw [hevy] at hdet_mul
    have hfac : eu * ey * (R.det - R 0 0) = 0 := by
      calc eu * ey * (R.det - R 0 0)
          = eu * ey * R.det - ey * (eu * R 0 0) := by ring
        _ = ex * ey * T 0 0 - ey * (ex * T 0 0) := by rw [hdet_mul, h00]
        _ = 0 := by ring
    have hey_ne : ey ≠ 0 := hevy ▸ hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero heu hey_ne))

theorem detEqD_iff {X Y Z T U V W R : Matrix (Fin 2) (Fin 2) K}
    {ex ey ez et eu ev ew er : K}
    (hsol : LocalEquation4 id (mkShapeA X ex, mkShapeA Y ey, mkShapeA Z ez, mkShapeA T et)
      (mkShapeA U eu, mkShapeA V ev, mkShapeA W ew, mkShapeA R er))
    (hdetT : T.det = T 1 1) (hdT : T 1 1 ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0) :
    R.det = R 1 1 ↔ eu = ex := by
  have hdecomp := (shapeA_localEquation4_iff (fun p : Matrix (Fin 2) (Fin 2) K × K ↦ mkShapeA p.1 p.2)
    (fun p ↦ mkShapeA_isShapeA p.1 p.2) ((X, ex), (Y, ey), (Z, ez), (T, et))
    ((U, eu), (V, ev), (W, ew), (R, er))).mp hsol
  obtain ⟨-, h00, h01, h10, h11, -⟩ := hdecomp
  simp only [mkShapeA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hdet_mul : eu * ev * R.det = ex * ey * T.det := by
    simp only [Matrix.det_fin_two]
    calc eu * ev * (R 0 0 * R 1 1 - R 0 1 * R 1 0)
        = (eu * R 0 0) * (ev * R 1 1) - (eu * R 0 1) * (ev * R 1 0) := by ring
      _ = (ex * T 0 0) * (ey * T 1 1) - (ey * T 0 1) * (ex * T 1 0) := by rw [h00, h01, h10, h11]
      _ = ex * ey * (T 0 0 * T 1 1 - T 0 1 * T 1 0) := by ring
  rw [hdetT] at hdet_mul
  constructor
  · intro hR
    rw [hR] at hdet_mul
    have hfac : (ey * T 1 1) * (eu - ex) = 0 := by
      calc (ey * T 1 1) * (eu - ex)
          = (ev * R 1 1) * eu - ex * ey * T 1 1 := by rw [h11]; ring
        _ = eu * ev * R 1 1 - ex * ey * T 1 1 := by ring
        _ = 0 := sub_eq_zero.mpr hdet_mul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hey hdT))
  · intro heux
    rw [heux] at hdet_mul
    have hfac : ex * ev * (R.det - R 1 1) = 0 := by
      calc ex * ev * (R.det - R 1 1)
          = ex * ev * R.det - ex * (ev * R 1 1) := by ring
        _ = ex * ey * T 1 1 - ex * (ey * T 1 1) := by rw [hdet_mul, h11]
        _ = 0 := by ring
    have hex_ne : ex ≠ 0 := heux ▸ heu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hex_ne hev))

/-- **Exact 1-parameter fibre scaling for `SL₂`:** preserves `LocalEquation` and `det = 1`. -/
def sl2ScaleU (s : K) (U : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![s * U 0 0, s⁻¹ * U 0 1; s * U 1 0, s⁻¹ * U 1 1]

def sl2ScaleV (s : K) (V : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![s⁻¹ * V 0 0, V 0 1; V 1 0, s * V 1 1]

def sl2ScaleW (s : K) (W : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![s * W 0 0, s * W 0 1; s⁻¹ * W 1 0, s⁻¹ * W 1 1]

theorem fwdProd_sl2Scale {s : K} (hs : s ≠ 0) (U V W : Matrix (Fin 2) (Fin 2) K) :
    emb12 (sl2ScaleU s U) * emb13 (sl2ScaleV s V) * emb23 (sl2ScaleW s W) =
      emb12 U * emb13 V * emb23 W := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [emb12, emb13, emb23, sl2ScaleU, sl2ScaleV, sl2ScaleW, Matrix.mul_apply,
      Fin.sum_univ_three]; try (field_simp [hs]; try ring))

theorem det_sl2ScaleU {s : K} (hs : s ≠ 0) (U : Matrix (Fin 2) (Fin 2) K) :
    (sl2ScaleU s U).det = U.det := by
  simp only [Matrix.det_fin_two, sl2ScaleU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp [hs]

theorem det_sl2ScaleV {s : K} (hs : s ≠ 0) (V : Matrix (Fin 2) (Fin 2) K) :
    (sl2ScaleV s V).det = V.det := by
  simp only [Matrix.det_fin_two, sl2ScaleV, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp [hs]

theorem det_sl2ScaleW {s : K} (hs : s ≠ 0) (W : Matrix (Fin 2) (Fin 2) K) :
    (sl2ScaleW s W).det = W.det := by
  simp only [Matrix.det_fin_two, sl2ScaleW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp [hs]

/-- **Exact 1-parameter fibre scaling for `{det B = a}` and `d = 1`:**
`U(s) = U * diag(s, 1)`, `V(s) = diag(s⁻¹, 1) * V`, `W(s) = W` preserves `LocalEquation`,
preserves `{det B = a}`, preserves `{d = 1}`, and leaves `W` completely unchanged! -/
def detAScaleU (s : K) (U : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![s * U 0 0, U 0 1; s * U 1 0, U 1 1]

def detAScaleV (s : K) (V : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![s⁻¹ * V 0 0, s⁻¹ * V 0 1; V 1 0, V 1 1]

theorem fwdProd_detAScale {s : K} (hs : s ≠ 0) (U V W : Matrix (Fin 2) (Fin 2) K) :
    emb12 (detAScaleU s U) * emb13 (detAScaleV s V) * emb23 W =
      emb12 U * emb13 V * emb23 W := by
  have h12 : emb12 (detAScaleU s U) * emb13 (detAScaleV s V) = emb12 U * emb13 V := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [emb12, emb13, detAScaleU, detAScaleV, Matrix.mul_apply, Fin.sum_univ_three];
       try (field_simp [hs]))
  rw [h12]

/-- **Master No-Backward-Coupling Theorem for 1-dim-fibre `t`-independent constraint classes:**
whenever a `ShapeA` family `L` on a chart `Fin m → K` has a `t`-independent finite candidate set
`Cand : Finset (Triple (Fin m → K))` for `(u, v, w)` at a fixed `(x, y, z)`, and for each candidate
`(u, v, w) ∈ Cand` the remaining condition `LocalEquation4 L (x, y, z, t) (u, v, w, r(t))` is cut out
by a polynomial `P(u, v, w) : MvPolynomial (Fin m) K` (on a Zariski-open `D ≠ 0` in `t`), then
**ANY** output map `R` that is unique on `{D ≠ 0}` has **`(u, v, w)` STRICTLY CONSTANT in `t`
(zero backward coupling `t → (u, v, w)`)**! -/
theorem decoupled_of_finite_candidates_and_unique [Infinite K] {m : ℕ}
    (L : (Fin m → K) → Matrix (Fin 3) (Fin 3) K)
    (R : Quadruple (Fin m → K) → Quadruple (Fin m → K))
    (x y z : Fin m → K)
    (Cand : Finset (Triple (Fin m → K)))
    (P : Triple (Fin m → K) → MvPolynomial (Fin m) K)
    (rMap : Triple (Fin m → K) → (Fin m → K) → (Fin m → K))
    {D : MvPolynomial (Fin m) K} (hD : D ≠ 0)
    (huniq : ∀ t : Fin m → K, eval t D ≠ 0 →
      ∀ q', LocalEquation4 L (x, y, z, t) q' ↔ q' = R (x, y, z, t))
    (hmem : ∀ t : Fin m → K, eval t D ≠ 0 →
      ((R (x, y, z, t)).1, (R (x, y, z, t)).2.1, (R (x, y, z, t)).2.2.1) ∈ Cand ∧
      eval t (P ((R (x, y, z, t)).1, (R (x, y, z, t)).2.1, (R (x, y, z, t)).2.2.1)) = 0)
    (hsol_of_zero : ∀ uvw ∈ Cand, ∀ t : Fin m → K, eval t D ≠ 0 →
      eval t (P uvw) = 0 →
      LocalEquation4 L (x, y, z, t) (uvw.1, uvw.2.1, uvw.2.2, rMap uvw t)) :
    ∃ uvw₀ ∈ Cand, ∀ t : Fin m → K, eval t D ≠ 0 →
      ((R (x, y, z, t)).1, (R (x, y, z, t)).2.1, (R (x, y, z, t)).2.2.1) = uvw₀ := by
  obtain ⟨uvw₀, huvw₀, hP0⟩ := exists_identically_zero_of_finset_cover Cand P hD
    (fun t ht ↦ ⟨_, (hmem t ht).1, (hmem t ht).2⟩)
  refine ⟨uvw₀, huvw₀, fun t ht ↦ ?_⟩
  have hsol : LocalEquation4 L (x, y, z, t) (uvw₀.1, uvw₀.2.1, uvw₀.2.2, rMap uvw₀ t) :=
    hsol_of_zero uvw₀ huvw₀ t ht (by rw [hP0, map_zero])
  have heq := (huniq t ht _).mp hsol
  have h1 : uvw₀.1 = (R (x, y, z, t)).1 := congrArg Prod.fst heq
  have h2 : uvw₀.2.1 = (R (x, y, z, t)).2.1 := congrArg (fun q ↦ q.2.1) heq
  have h3 : uvw₀.2.2 = (R (x, y, z, t)).2.2.1 := congrArg (fun q ↦ q.2.2.1) heq
  ext1
  · exact h1.symm
  · exact Prod.ext h2.symm h3.symm

/-- **Exact `SL2LowerTri` monomial non-uniqueness (`e(a, c) = k * a ^ m`):**
in `B(a, c) = [[a, 0], [c, a⁻¹]]` with `e(a, c) = k * a ^ m` (`k ≠ 0`, `m : ℤ`) over ANY field `K`
with `(2 : K) ≠ 0`:
- If `m = 0` or `m = 1`: `sl2Scale` for ANY `s ≠ 0` preserves `LocalEquation4` (1-parameter free fibre)!
- For ALL `m : ℤ`: `sl2Scale (-1)` (`s = -1`, sending `(a_u, c_u, a_v, c_v, a_w, c_w, a_r, c_r)` to
  `(-a_u, -c_u, -a_v, c_v, -a_w, -c_w, (-1)^m * a_r, (-1)^m * c_r)`) ALWAYS preserves `LocalEquation4`
  (because `m * (1 - m)` is ALWAYS EVEN!), producing a SECOND DISTINCT SOLUTION whenever `a_u ≠ 0`! -/
theorem sl2LowerTri_monomial_involution {k : K} (_hk : k ≠ 0) (m : ℤ)
    {x y z t u v w r : K × K}
    (_hx : x.1 ≠ 0) (_hy : y.1 ≠ 0) (_hz : z.1 ≠ 0) (_ht : t.1 ≠ 0)
    (_hu : u.1 ≠ 0) (_hv : v.1 ≠ 0) (_hw : w.1 ≠ 0) (_hr : r.1 ≠ 0)
    (hsol : LocalEquation4 (fun l : K × K ↦ !![l.1, 0, 0; l.2, l.1⁻¹, 0; 0, 0, k * l.1 ^ m])
      (x, y, z, t) (u, v, w, r)) :
    let sign : K := (-1 : K) ^ m
    LocalEquation4 (fun l : K × K ↦ !![l.1, 0, 0; l.2, l.1⁻¹, 0; 0, 0, k * l.1 ^ m])
      (x, y, z, t)
      ((-u.1, -u.2), (-v.1, v.2), (-w.1, -w.2), (sign * r.1, sign * r.2)) := by
  intro sign
  have hA : ∀ l : K × K, IsShapeA !![l.1, 0, 0; l.2, l.1⁻¹, 0; 0, 0, k * l.1 ^ m] := fun l ↦ by
    simp [IsShapeA]
  rw [shapeA_localEquation4_iff _ hA] at hsol ⊢
  obtain ⟨h3, h00, h01, h10, h11, h55⟩ := hsol
  have hsign_sq : sign * sign = 1 := by
    simp only [sign, ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
    have h2 : m + m = 2 * m := by ring
    rw [h2, zpow_mul]; norm_num
  have hsign_pow : sign ^ m = sign := by
    have hdiff : ∃ q : ℤ, m * m = m + 2 * q := by
      rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨2 * q * q - q, by rw [hq]; ring⟩
      · exact ⟨2 * q * q + q, by rw [hq]; ring⟩
    obtain ⟨q, hq⟩ := hdiff
    change ((-1 : K) ^ m) ^ m = (-1 : K) ^ m
    rw [← zpow_mul, hq, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_mul]
    norm_num
  have hneg_pow : ∀ a : K, (-a) ^ m = sign * a ^ m := fun a ↦ by
    rw [show -a = (-1 : K) * a by ring, mul_zpow]
  have hsign_pow2 : ∀ a : K, (sign * a) ^ m = sign * a ^ m := fun a ↦ by
    rw [mul_zpow, hsign_pow]
  have hsign_inv : sign⁻¹ = sign := by
    have hne : sign ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsign_sq; exact zero_ne_one hsign_sq
    exact inv_eq_of_mul_eq_one_left hsign_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hscale := fwdProd_sl2Scale (s := (-1 : K)) (by norm_num)
      (topLeft !![u.1, 0, 0; u.2, u.1⁻¹, 0; 0, 0, k * u.1 ^ m])
      (topLeft !![v.1, 0, 0; v.2, v.1⁻¹, 0; 0, 0, k * v.1 ^ m])
      (topLeft !![w.1, 0, 0; w.2, w.1⁻¹, 0; 0, 0, k * w.1 ^ m])
    have hu_eq : sl2ScaleU (-1) (topLeft !![u.1, 0, 0; u.2, u.1⁻¹, 0; 0, 0, k * u.1 ^ m]) =
        topLeft !![-u.1, 0, 0; -u.2, (-u.1)⁻¹, 0; 0, 0, k * (-u.1) ^ m] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ScaleU, topLeft]
    have hv_eq : sl2ScaleV (-1) (topLeft !![v.1, 0, 0; v.2, v.1⁻¹, 0; 0, 0, k * v.1 ^ m]) =
        topLeft !![-v.1, 0, 0; v.2, (-v.1)⁻¹, 0; 0, 0, k * (-v.1) ^ m] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ScaleV, topLeft]
    have hw_eq : sl2ScaleW (-1) (topLeft !![w.1, 0, 0; w.2, w.1⁻¹, 0; 0, 0, k * w.1 ^ m]) =
        topLeft !![-w.1, 0, 0; -w.2, (-w.1)⁻¹, 0; 0, 0, k * (-w.1) ^ m] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ScaleW, topLeft]
    simp only [LocalEquation] at h3 ⊢
    rw [← hu_eq, ← hv_eq, ← hw_eq, hscale]; exact h3
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h00 ⊢
    rw [hneg_pow]
    calc k * (sign * u.1 ^ m) * (sign * r.1) = (sign * sign) * (k * u.1 ^ m * r.1) := by ring
      _ = k * x.1 ^ m * t.1 := by rw [hsign_sq, one_mul, h00]
  · simp
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h10 ⊢
    rw [hneg_pow]
    calc k * (sign * v.1 ^ m) * (sign * r.2) = (sign * sign) * (k * v.1 ^ m * r.2) := by ring
      _ = k * x.1 ^ m * t.2 := by rw [hsign_sq, one_mul, h10]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h11 ⊢
    rw [hneg_pow, mul_inv, hsign_inv]
    calc k * (sign * v.1 ^ m) * (sign * r.1⁻¹) = (sign * sign) * (k * v.1 ^ m * r.1⁻¹) := by ring
      _ = k * y.1 ^ m * t.1⁻¹ := by rw [hsign_sq, one_mul, h11]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h55 ⊢
    rw [hneg_pow, hsign_pow2]
    calc k * (sign * w.1 ^ m) * (k * (sign * r.1 ^ m)) =
          (sign * sign) * (k * w.1 ^ m * (k * r.1 ^ m)) := by ring
      _ = k * z.1 ^ m * (k * t.1 ^ m) := by rw [hsign_sq, one_mul, h55]

/-- **Corollary: `SL2LowerTri` with `e(a, c) = k * a ^ m` is NEVER unique** over any field with `2 ≠ 0`! -/
theorem sl2LowerTri_monomial_not_unique {k : K} (hk : k ≠ 0) (m : ℤ) (h2 : (2 : K) ≠ 0)
    {x y z t u v w r : K × K}
    (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) (hz : z.1 ≠ 0) (ht : t.1 ≠ 0)
    (hu : u.1 ≠ 0) (hv : v.1 ≠ 0) (hw : w.1 ≠ 0) (hr : r.1 ≠ 0)
    (hsol : LocalEquation4 (fun l : K × K ↦ !![l.1, 0, 0; l.2, l.1⁻¹, 0; 0, 0, k * l.1 ^ m])
      (x, y, z, t) (u, v, w, r)) :
    ∃ q' : Quadruple (K × K), q' ≠ (u, v, w, r) ∧
      LocalEquation4 (fun l : K × K ↦ !![l.1, 0, 0; l.2, l.1⁻¹, 0; 0, 0, k * l.1 ^ m])
        (x, y, z, t) q' := by
  refine ⟨((-u.1, -u.2), (-v.1, v.2), (-w.1, -w.2), ((-1 : K) ^ m * r.1, (-1 : K) ^ m * r.2)), ?_,
    sl2LowerTri_monomial_involution hk m hx hy hz ht hu hv hw hr hsol⟩
  intro heq
  have h1 : -u.1 = u.1 := congrArg (fun q : Quadruple (K × K) ↦ q.1.1) heq
  have h2u : (2 : K) * u.1 = 0 := by linear_combination -h1
  exact mul_ne_zero h2 hu h2u

/-- **Exact `SL2Full` single-weight `(m, 0)` involution:**
if `e : Matrix (Fin 2) (Fin 2) K → K` satisfies `e(sl2ScaleU (-1) M) = (-1)^m * e M`,
`e(sl2ScaleV (-1) M) = (-1)^m * e M`, `e(sl2ScaleW (-1) M) = (-1)^m * e M`, and
`e(tlrScale ex ey ((-1)^m * eu) ((-1)^m * ev) T) = (-1)^m * e(tlrScale ex ey eu ev T)` (which holds
for EVERY `T²`-weight `(m, 0)` function on `SL₂`, in particular `e = k * a^m` or `a^m * P(ad)`!),
then `sl2Scale (-1)` produces a **SECOND DISTINCT SOLUTION** over every field with `2 ≠ 0`! -/
theorem sl2Full_weight_m0_not_unique (e : Matrix (Fin 2) (Fin 2) K → K) (m : ℤ) (h2 : (2 : K) ≠ 0)
    (heU_s : ∀ M, e (sl2ScaleU (-1) M) = (-1 : K) ^ m * e M)
    (heV_s : ∀ M, e (sl2ScaleV (-1) M) = (-1 : K) ^ m * e M)
    (heW_s : ∀ M, e (sl2ScaleW (-1) M) = (-1 : K) ^ m * e M)
    (heR_s : ∀ M, e (!![(-1 : K) ^ m * M 0 0, (-1 : K) ^ m * M 0 1;
                         (-1 : K) ^ m * M 1 0, (-1 : K) ^ m * M 1 1]) = (-1 : K) ^ m * e M)
    {X Y Z T U V W R : Matrix (Fin 2) (Fin 2) K}
    (hU : U ≠ 0)
    (hsol : LocalEquation4 (fun M ↦ mkShapeA M (e M)) (X, Y, Z, T) (U, V, W, R)) :
    ∃ q' : Quadruple (Matrix (Fin 2) (Fin 2) K), q' ≠ (U, V, W, R) ∧
      LocalEquation4 (fun M ↦ mkShapeA M (e M)) (X, Y, Z, T) q' := by
  let sign : K := (-1 : K) ^ m
  have hsign_sq : sign * sign = 1 := by
    simp only [sign, ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
    rw [show m + m = 2 * m by ring, zpow_mul]; norm_num
  let R' : Matrix (Fin 2) (Fin 2) K :=
    !![sign * R 0 0, sign * R 0 1; sign * R 1 0, sign * R 1 1]
  refine ⟨(sl2ScaleU (-1) U, sl2ScaleV (-1) V, sl2ScaleW (-1) W, R'), ?_, ?_⟩
  · intro heq
    have hUeq : sl2ScaleU (-1) U = U := congrArg Prod.fst heq
    apply hU; ext i j
    have hij := congrFun (congrFun hUeq i) j
    have hneg : -U i j = U i j := by
      fin_cases i <;> fin_cases j <;> simp [sl2ScaleU] at hij ⊢ <;> exact hij
    exact (mul_eq_zero.mp (by linear_combination -hneg : (2 : K) * U i j = 0)).resolve_left h2
  · have hA : ∀ M, IsShapeA (mkShapeA M (e M)) := fun M ↦ mkShapeA_isShapeA M (e M)
    rw [shapeA_localEquation4_iff _ hA] at hsol ⊢
    obtain ⟨h3, h00, h01, h10, h11, h55⟩ := hsol
    have htop : (fun M ↦ topLeft (mkShapeA M (e M))) = id := funext fun M ↦ topLeft_mkShapeA _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [LocalEquation, topLeft_mkShapeA] at h3 ⊢
      rw [fwdProd_sl2Scale (by norm_num)]; exact h3
    · simp only [mkShapeA, R', heU_s, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one] at h00 ⊢
      calc sign * e U * (sign * R 0 0) = (sign * sign) * (e U * R 0 0) := by ring
        _ = e X * T 0 0 := by rw [hsign_sq, one_mul, h00]
    · simp only [mkShapeA, R', heU_s, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one] at h01 ⊢
      calc sign * e U * (sign * R 0 1) = (sign * sign) * (e U * R 0 1) := by ring
        _ = e Y * T 0 1 := by rw [hsign_sq, one_mul, h01]
    · simp only [mkShapeA, R', heV_s, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one] at h10 ⊢
      calc sign * e V * (sign * R 1 0) = (sign * sign) * (e V * R 1 0) := by ring
        _ = e X * T 1 0 := by rw [hsign_sq, one_mul, h10]
    · simp only [mkShapeA, R', heV_s, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one] at h11 ⊢
      calc sign * e V * (sign * R 1 1) = (sign * sign) * (e V * R 1 1) := by ring
        _ = e Y * T 1 1 := by rw [hsign_sq, one_mul, h11]
    · simp only [mkShapeA_22, R', heW_s] at h55 ⊢
      have hR_ev : e !![sign * R 0 0, sign * R 0 1; sign * R 1 0, sign * R 1 1] = sign * e R :=
        heR_s R
      rw [hR_ev]
      calc sign * e W * (sign * e R) = (sign * sign) * (e W * e R) := by ring
        _ = e Z * e T := by rw [hsign_sq, one_mul, h55]

/-- **Sharp `d1LowerTri` decoupling theorem:**
in `A(a, c) = [[a, 0, 0], [c, 1, 0], [0, 0, e(a, c)]]` for ANY polynomial `e : MvPolynomial (Fin 2) K`
over an infinite field `K`:
- `w = z` and `e(v) = e(y)` ALWAYS hold (`v.2 = x.1 * y.2 + x.2 * z.2` is also independent of `t`!).
- If `e(v.1, v.2)` is constant in `v.1` (i.e. `e` is independent of `a`), then:
  * if `e` is constant, `v.1` is completely free (1-parameter scaling fibre, NEVER unique!);
  * if `e(c)` is non-constant, `e(v.2) = e(y.2)` fails generically (NO generic output!).
- If `e` depends on `a`, then at every generic `(x, y, z)` the univariate equation
  `e(v_a, x_a y_c + x_c z_c) = e(y)` has ONLY FINITELY MANY roots `v_a`, independent of `t`,
  so by `decoupled_of_finite_candidates_and_unique`, **every generically unique local map has
  `(u, v, w)` STRICTLY INDEPENDENT of `t` (zero backward coupling)**! -/
def d1LowerTriBlock (e : K × K → K) (l : K × K) : Matrix (Fin 3) (Fin 3) K :=
  !![l.1, 0, 0; l.2, 1, 0; 0, 0, e l]

theorem d1LowerTri_localEquation4_iff (e : K × K → K) (q q' : Quadruple (K × K)) :
    LocalEquation4 (d1LowerTriBlock e) q q' ↔
      q'.1.1 * q'.2.1.1 = q.1.1 * q.2.1.1 ∧
      q'.1.2 * q'.2.1.1 = q.1.2 * q.2.2.1.1 ∧
      q'.2.1.2 = q.1.1 * q.2.1.2 + q.1.2 * q.2.2.1.2 ∧
      q'.2.2.1 = q.2.2.1 ∧
      e q'.1 * q'.2.2.2.1 = e q.1 * q.2.2.2.1 ∧
      e q'.2.1 * q'.2.2.2.2 = e q.1 * q.2.2.2.2 ∧
      e q'.2.1 = e q.2.1 ∧
      e q'.2.2.1 * e q'.2.2.2 = e q.2.2.1 * e q.2.2.2 := by
  have hA : ∀ l, IsShapeA (d1LowerTriBlock e l) := fun l ↦ by simp [IsShapeA, d1LowerTriBlock]
  rw [shapeA_localEquation4_iff _ hA]
  have h3_iff : LocalEquation (fun l ↦ topLeft (d1LowerTriBlock e l))
      (q.1, q.2.1, q.2.2.1) (q'.1, q'.2.1, q'.2.2.1) ↔
      q'.1.1 * q'.2.1.1 = q.1.1 * q.2.1.1 ∧
      q'.1.2 * q'.2.1.1 = q.1.2 * q.2.2.1.1 ∧
      q'.2.1.2 = q.1.1 * q.2.1.2 + q.1.2 * q.2.2.1.2 ∧
      q'.2.2.1 = q.2.2.1 := by
    simp only [LocalEquation]
    constructor
    · intro h
      have eij := fun i j ↦ congrFun (congrFun h i) j
      have h00 := eij 0 0; have h10 := eij 1 0; have h11 := eij 1 1
      have h20 := eij 2 0; have h21 := eij 2 1
      simp [emb12, emb13, emb23, topLeft, d1LowerTriBlock] at h00 h10 h11 h20 h21
      refine ⟨by linear_combination h00, by linear_combination h10,
        by linear_combination h20, Prod.ext h11 h21⟩
    · rintro ⟨h00, h10, h20, hw⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [emb12, emb13, emb23, topLeft, d1LowerTriBlock, h00, h10, h20, hw] <;> ring
  rw [h3_iff]
  simp only [d1LowerTriBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one]
  tauto

/-- **No backward coupling in `d1LowerTri`:** if `e : MvPolynomial (Fin 2) K` has a unique output map
`R` on `{D ≠ 0}` at a fixed `(x, y, z)` (with `x.1, y.1, e(x), e(y), e(z) ≠ 0`), then EITHER
`a ↦ e(a, x.1 * y.2 + x.2 * z.2) - e(y)` is the zero polynomial (in which case generic uniqueness
already fails by scaling `(u.1, u.2, v.1)`!) OR `(u, v, w)` is **STRICTLY CONSTANT IN `t`** on
`{D ≠ 0}`! -/
theorem d1LowerTri_decoupled_of_unique [Infinite K]
    (e : MvPolynomial (Fin 2) K)
    (R : Quadruple (K × K) → Quadruple (K × K))
    (x y z : K × K) (hx : x.1 ≠ 0) (hy : y.1 ≠ 0)
    (hex : eval2 e x ≠ 0) (hey : eval2 e y ≠ 0) (hez : eval2 e z ≠ 0)
    {D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (huniq : ∀ t : K × K, eval ![t.1, t.2] D ≠ 0 →
      ∀ q', LocalEquation4 (d1LowerTriBlock (eval2 e)) (x, y, z, t) q' ↔ q' = R (x, y, z, t)) :
    let vc := x.1 * y.2 + x.2 * z.2
    let sliceA : Polynomial K := aeval ![Polynomial.X, Polynomial.C vc] e - Polynomial.C (eval2 e y)
    sliceA ≠ 0 →
    ∃ uvw₀ : Triple (K × K), ∀ t : K × K, eval ![t.1, t.2] D ≠ 0 →
      ((R (x, y, z, t)).1, (R (x, y, z, t)).2.1, (R (x, y, z, t)).2.2.1) = uvw₀ := by
  classical
  intro vc sliceA hsl
  -- Every root va ≠ 0 of sliceA with e(x.1*y.1/va, x.2*z.1/va) ≠ 0 gives a candidate (u, v, w)
  let mkUVW : K → Triple (K × K) := fun va ↦
    ((x.1 * y.1 / va, x.2 * z.1 / va), (va, vc), z)
  let rootsGood : Finset K :=
    sliceA.roots.toFinset.filter fun va ↦ va ≠ 0 ∧ eval2 e (x.1 * y.1 / va, x.2 * z.1 / va) ≠ 0
  let Cand : Finset (Triple (K × K)) := rootsGood.image mkUVW
  -- For each uvw = (u, v, w) ∈ Cand, r(t) = (e(x)/e(u) * t.1, e(x)/e(y) * t.2) and
  -- the remaining equation e(w) * e(r) = e(z) * e(t) (with w = z, e(z) ≠ 0) is simply e(r(t)) - e(t) = 0!
  let P : Triple (K × K) → MvPolynomial (Fin 2) K := fun uvw ↦
    aeval ![C (eval2 e x / eval2 e uvw.1) * X 0, C (eval2 e x / eval2 e y) * X 1] e - e
  let rMap : Triple (K × K) → (Fin 2 → K) → (Fin 2 → K) := fun uvw t ↦
    ![eval2 e x / eval2 e uvw.1 * t 0, eval2 e x / eval2 e y * t 1]
  have hP_eval : ∀ uvw t, eval t (P uvw) =
      eval2 e (eval2 e x / eval2 e uvw.1 * t 0, eval2 e x / eval2 e y * t 1) - eval2 e (t 0, t 1) := by
    intro uvw t
    have haev : ∀ p : MvPolynomial (Fin 2) K,
        eval t (aeval ![C (eval2 e x / eval2 e uvw.1) * X 0, C (eval2 e x / eval2 e y) * X 1] p) =
          eval ![eval2 e x / eval2 e uvw.1 * t 0, eval2 e x / eval2 e y * t 1] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, aeval_X, eval_X, hp]
        fin_cases i <;> simp
    have ht_eq : t = ![t 0, t 1] := by funext i; fin_cases i <;> rfl
    simp only [P, map_sub]
    rw [haev]; simp only [eval2, ← ht_eq]
  have hsl_eval : ∀ va : K, sliceA.eval va = eval2 e (va, vc) - eval2 e y := fun va ↦ by
    have haev : ∀ p : MvPolynomial (Fin 2) K,
        (aeval ![Polynomial.X, Polynomial.C vc] p).eval va = eval ![va, vc] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, Polynomial.eval_mul, aeval_X, eval_X, hp]
        fin_cases i <;> simp
    simp [sliceA, haev, eval2]
  -- Apply Integral-Domain Decoupling Lemma on the guard D * X 0 (so t.1 ≠ 0, ensuring e(u) ≠ 0!)
  let D' : MvPolynomial (Fin 2) K := D * X 0
  have hD' : D' ≠ 0 := mul_ne_zero hD (X_ne_zero 0)
  have hcov : ∀ t : Fin 2 → K, eval t D' ≠ 0 → ∃ uvw ∈ Cand, eval t (P uvw) = 0 := by
    intro t ht
    simp only [D', map_mul, eval_X, mul_ne_zero_iff] at ht
    obtain ⟨hDt, ht0⟩ := ht
    have hDt' : eval ![(t 0, t 1).1, (t 0, t 1).2] D ≠ 0 := by
      have : ![(t 0, t 1).1, (t 0, t 1).2] = t := by funext i; fin_cases i <;> rfl
      rwa [this]
    have hsol := (huniq (t 0, t 1) hDt' (R (x, y, z, (t 0, t 1)))).mpr rfl
    rw [d1LowerTri_localEquation4_iff] at hsol
    obtain ⟨huv1, huv2, hv2, hw, hr1, hr2, hev, hwr⟩ := hsol
    set va := (R (x, y, z, (t 0, t 1))).2.1.1
    have hva_ne : va ≠ 0 := by
      intro h0; rw [h0, mul_zero] at huv1
      exact mul_ne_zero hx hy huv1.symm
    have hu1 : (R (x, y, z, (t 0, t 1))).1.1 = x.1 * y.1 / va :=
      eq_div_of_mul_eq hva_ne huv1
    have hu2 : (R (x, y, z, (t 0, t 1))).1.2 = x.2 * z.1 / va :=
      eq_div_of_mul_eq hva_ne huv2
    have hu_eq : (R (x, y, z, (t 0, t 1))).1 = (x.1 * y.1 / va, x.2 * z.1 / va) :=
      Prod.ext hu1 hu2
    have hv_eq : (R (x, y, z, (t 0, t 1))).2.1 = (va, vc) := Prod.ext rfl hv2
    have heu_ne : eval2 e (x.1 * y.1 / va, x.2 * z.1 / va) ≠ 0 := by
      rw [← hu_eq]
      intro h0; rw [h0, zero_mul] at hr1
      exact mul_ne_zero hex ht0 hr1.symm
    have hva_mem : va ∈ rootsGood := by
      simp only [rootsGood, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hsl,
        Polynomial.IsRoot.def]
      refine ⟨?_, hva_ne, heu_ne⟩
      rw [hsl_eval, ← hv_eq, hev, sub_self]
    refine ⟨mkUVW va, Finset.mem_image_of_mem mkUVW hva_mem, ?_⟩
    rw [hP_eval]
    have hr1' : (R (x, y, z, (t 0, t 1))).2.2.2.1 =
        eval2 e x / eval2 e (mkUVW va).1 * t 0 := by
      have heu_ne' : eval2 e (mkUVW va).1 ≠ 0 := heu_ne
      have : eval2 e (mkUVW va).1 * (R (x, y, z, (t 0, t 1))).2.2.2.1 = eval2 e x * t 0 := by
        simpa [mkUVW, ← hu_eq] using hr1
      field_simp [heu_ne']; linear_combination this
    have hr2' : (R (x, y, z, (t 0, t 1))).2.2.2.2 = eval2 e x / eval2 e y * t 1 := by
      rw [hev] at hr2
      field_simp [hey]; linear_combination hr2
    have hr_eq : (R (x, y, z, (t 0, t 1))).2.2.2 =
        (eval2 e x / eval2 e (mkUVW va).1 * t 0, eval2 e x / eval2 e y * t 1) :=
      Prod.ext hr1' hr2'
    rw [hw, hr_eq] at hwr
    have hfac : eval2 e z * (eval2 e (eval2 e x / eval2 e (mkUVW va).1 * t 0,
        eval2 e x / eval2 e y * t 1) - eval2 e (t 0, t 1)) = 0 := by linear_combination hwr
    exact (mul_eq_zero.mp hfac).resolve_left hez
  obtain ⟨uvw₀, huvw₀, hP0⟩ := exists_identically_zero_of_finset_cover Cand P hD' hcov
  obtain ⟨va₀, hva₀, rfl⟩ := Finset.mem_image.mp huvw₀
  simp only [rootsGood, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hsl,
    Polynomial.IsRoot.def] at hva₀
  obtain ⟨hva_rt, hva_ne, heu_ne⟩ := hva₀
  refine ⟨mkUVW va₀, fun t ht ↦ ?_⟩
  let r₀ : K × K := (eval2 e x / eval2 e (mkUVW va₀).1 * t.1, eval2 e x / eval2 e y * t.2)
  have hsol₀ : LocalEquation4 (d1LowerTriBlock (eval2 e)) (x, y, z, t)
      ((mkUVW va₀).1, (mkUVW va₀).2.1, (mkUVW va₀).2.2, r₀) := by
    rw [d1LowerTri_localEquation4_iff]
    have hev₀ : eval2 e (va₀, vc) = eval2 e y := by
      rw [hsl_eval] at hva_rt; exact sub_eq_zero.mp hva_rt
    have her₀ : eval2 e r₀ = eval2 e t := by
      have h := congrArg (eval ![t.1, t.2]) hP0
      rw [hP_eval, map_zero] at h
      exact sub_eq_zero.mp (by simpa [r₀] using h)
    refine ⟨?_, ?_, rfl, rfl, ?_, ?_, hev₀, ?_⟩
    · simp only [mkUVW]; exact div_mul_cancel₀ _ hva_ne
    · simp only [mkUVW]; exact div_mul_cancel₀ _ hva_ne
    · simp only [r₀]
      have heu_ne' : eval2 e (mkUVW va₀).1 ≠ 0 := heu_ne
      field_simp [heu_ne']
    · simp only [mkUVW, r₀, hev₀]; field_simp [hey]
    · simp only [mkUVW, her₀]
  have heq := (huniq t ht _).mp hsol₀
  have h1 : (mkUVW va₀).1 = (R (x, y, z, t)).1 := congrArg Prod.fst heq
  have h2 : (mkUVW va₀).2.1 = (R (x, y, z, t)).2.1 := congrArg (fun q ↦ q.2.1) heq
  have h3 : (mkUVW va₀).2.2 = (R (x, y, z, t)).2.2.1 := congrArg (fun q ↦ q.2.2.1) heq
  exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)

end OneDimFibreDecoupling

/-! ### Part 5: Complete No-Go for Monomial Antidiagonal Curves (`[[0, t, 0], [t^k, 0, 0], [0, 0, t^m]]`) -/

section MonomialAntidiag

variable {K : Type*} [Field K]

/-- Monomial antidiagonal `ShapeA` block `[[0, t, 0], [t^k, 0, 0], [0, 0, t^m]]` for `k, m : ℤ`. -/
def monoAntiBlock (k m : ℤ) (t : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, t, 0; t ^ k, 0, 0; 0, 0, t ^ m]

theorem monoAntiBlock_isShapeA (k m : ℤ) (t : K) : IsShapeA (monoAntiBlock k m t) := by
  simp [IsShapeA, monoAntiBlock]

/-- Exact scalar equations of `LocalEquation4` for `monoAntiBlock k m` on nonzero labels. -/
theorem monoAnti_localEquation4_iff (k m : ℤ) {x y z t u v w r : K}
    (_hx : x ≠ 0) (hy : y ≠ 0) (_hz : z ≠ 0) (_ht : t ≠ 0)
    (_hu : u ≠ 0) (_hv : v ≠ 0) (_hw : w ≠ 0) (_hr : r ≠ 0) :
    LocalEquation4 (monoAntiBlock k m) (x, y, z, t) (u, v, w, r) ↔
      u * w = y ∧
      v = x * z ∧
      u ^ m * r = y ^ m * t ∧
      v ^ m * r ^ k = x ^ m * t ^ k ∧
      w ^ m * r ^ m = z ^ m * t ^ m := by
  rw [shapeA_localEquation4_iff _ (monoAntiBlock_isShapeA k m)]
  have h3_iff : LocalEquation (fun s ↦ topLeft (monoAntiBlock k m s)) (x, y, z) (u, v, w) ↔
      u * w = y ∧ v = x * z := by
    simp only [LocalEquation]
    constructor
    · intro h
      have h02 := congrFun (congrFun h 0) 2
      have h11 := congrFun (congrFun h 1) 1
      simp [emb12, emb13, emb23, topLeft, monoAntiBlock] at h02 h11
      have h11' : (u * w) ^ k * v = y ^ k * (x * z) := by
        rw [mul_zpow]; linear_combination h11
      rw [h02] at h11'
      exact ⟨h02, mul_left_cancel₀ (zpow_ne_zero k hy) h11'⟩
    · rintro ⟨huw, hvxz⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [emb12, emb13, emb23, topLeft, monoAntiBlock, huw, hvxz]
      · rw [mul_right_comm, ← mul_zpow, huw]; ring
      · rw [mul_comm x z, mul_zpow]
  rw [h3_iff]
  simp only [monoAntiBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero]
  tauto

/-- **Exact involution when `k = -(m + 1)`:** replacing `(u, v, w, r)` by
`(-u, v, -w, (-1)^m * r)` preserves `LocalEquation4` for ALL `m : ℤ`, using ONLY that
`m * (m + 1)` is even! -/
theorem monoAnti_involution (m : ℤ) {x y z t u v w r : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hr : r ≠ 0)
    (hsol : LocalEquation4 (monoAntiBlock (-(m + 1)) m) (x, y, z, t) (u, v, w, r)) :
    LocalEquation4 (monoAntiBlock (-(m + 1)) m) (x, y, z, t)
      (-u, v, -w, (-1 : K) ^ m * r) := by
  let sign : K := (-1 : K) ^ m
  have hsign_ne : sign ≠ 0 := zpow_ne_zero m (by norm_num)
  have hsign_sq : sign * sign = 1 := by
    simp only [sign, ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
    rw [show m + m = 2 * m by ring, zpow_mul]; norm_num
  have hsign_even : ∀ n : ℤ, Even n → (-1 : K) ^ n = 1 := by
    rintro n ⟨q, rfl⟩
    rw [show q + q = 2 * q by ring, zpow_mul]; norm_num
  have hmeven : Even (m * (m + 1)) := by
    rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q * (2 * q + 1), by rw [hq]; ring⟩
    · exact ⟨(2 * q + 1) * (q + 1), by rw [hq]; ring⟩
  have hsign_mk : sign ^ (-(m + 1)) = 1 := by
    simp only [sign, ← zpow_mul, zpow_neg, hsign_even _ hmeven, inv_one]
  have hsign_m : sign ^ m = sign := by
    have hev : Even (m * m - m) := by
      rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨2 * q * q - q, by rw [hq]; ring⟩
      · exact ⟨2 * q * q + q, by rw [hq]; ring⟩
    simp only [sign, ← zpow_mul]
    rw [show m * m = m + (m * m - m) by ring, zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
      hsign_even _ hev, mul_one]
  rw [monoAnti_localEquation4_iff (-(m + 1)) m hx hy hz ht hu hv hw hr] at hsol
  rw [monoAnti_localEquation4_iff (-(m + 1)) m hx hy hz ht (neg_ne_zero.mpr hu) hv
    (neg_ne_zero.mpr hw) (mul_ne_zero hsign_ne hr)]
  obtain ⟨huw, hvxz, hr1, hr2, hr3⟩ := hsol
  refine ⟨by linear_combination huw, hvxz, ?_, ?_, ?_⟩
  · rw [show -u = (-1 : K) * u by ring, mul_zpow]
    calc sign * u ^ m * (sign * r) = (sign * sign) * (u ^ m * r) := by ring
      _ = y ^ m * t := by rw [hsign_sq, one_mul, hr1]
  · rw [mul_zpow, hsign_mk, one_mul]; exact hr2
  · rw [show -w = (-1 : K) * w by ring, mul_zpow, mul_zpow, hsign_m]
    calc sign * w ^ m * (sign * r ^ m) = (sign * sign) * (w ^ m * r ^ m) := by ring
      _ = z ^ m * t ^ m := by rw [hsign_sq, one_mul, hr3]

/-- **Generic solvability for `monoAntiBlock k m` with `m ≠ 0` forces `m ≠ -1` and `k = -(m + 1)`:**
over every infinite field `K`! -/
theorem monoAnti_solvable_forces_k [Infinite K] (k m : ℤ) (hm0 : m ≠ 0)
    (hout : Generically fun x : Fin 4 → K ↦
      ∃ u v w r : K, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ r ≠ 0 ∧
        LocalEquation4 (monoAntiBlock k m) (x 0, x 1, x 2, x 3) (u, v, w, r)) :
    m ≠ -1 ∧ k = -(m + 1) := by
  classical
  let G : MvPolynomial (Fin 4) K := X 0 * X 1 * X 2 * X 3
  have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    (X_ne_zero 2)) (X_ne_zero 3)
  obtain ⟨D, hD, H⟩ := hout.and ⟨G, hG, fun x hx ↦ hx⟩
  -- Every point with eval x D ≠ 0 satisfies z ^ (m * (k + m + 1)) = 1 (when m ≠ -1) or z ^ (-1) = 1!
  have hpow : ∀ x : Fin 4 → K, eval x D ≠ 0 →
      (x 2) ^ (m * (k + m + 1)) = 1 := by
    intro x hx
    obtain ⟨⟨u, v, w, r, hu, hv, hw, hr, hsol⟩, hGx⟩ := H x hx
    simp only [G, map_mul, eval_X, mul_ne_zero_iff] at hGx
    obtain ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩ := hGx
    rw [monoAnti_localEquation4_iff k m hx0 hx1 hx2 hx3 hu hv hw hr] at hsol
    obtain ⟨huw, hvxz, hr1, hr2, hr3⟩ := hsol
    -- Let ratio = y / u. Then r = ratio^m * t, w = ratio.
    set ratio : K := x 1 / u
    have hratio : ratio ≠ 0 := div_ne_zero hx1 hu
    have hr_eq : r = ratio ^ m * x 3 := by
      have h1 : u ^ m * r = (ratio * u) ^ m * x 3 := by
        rw [div_mul_cancel₀ _ hu]; exact hr1
      rw [mul_zpow] at h1
      have h2 : u ^ m * r = u ^ m * (ratio ^ m * x 3) := by linear_combination h1
      exact mul_left_cancel₀ (zpow_ne_zero m hu) h2
    have hw_eq : w = ratio := eq_div_of_mul_eq hu (by linear_combination huw)
    -- From hr2: (x*z)^m * (ratio^m * t)^k = x^m * t^k  ==>  z^m * ratio^(m*k) = 1
    have heq1 : x 2 ^ m * ratio ^ (m * k) = 1 := by
      rw [hvxz, hr_eq, mul_zpow, mul_zpow, ← zpow_mul] at hr2
      have h1 : (x 0 ^ m * x 3 ^ k) * (x 2 ^ m * ratio ^ (m * k)) = (x 0 ^ m * x 3 ^ k) * 1 := by
        linear_combination hr2
      exact mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero m hx0) (zpow_ne_zero k hx3)) h1
    -- From hr3: ratio^m * (ratio^m * t)^m = z^m * t^m  ==>  ratio^(m*(m+1)) = z^m
    have heq2 : ratio ^ (m * (m + 1)) = x 2 ^ m := by
      rw [hw_eq, hr_eq, mul_zpow, ← zpow_mul] at hr3
      have h1 : x 3 ^ m * (ratio ^ (m * (m + 1))) = x 3 ^ m * (x 2 ^ m) := by
        rw [show m * (m + 1) = m + m * m by ring, zpow_add₀ hratio]
        linear_combination hr3
      exact mul_left_cancel₀ (zpow_ne_zero m hx3) h1
    -- Raise heq1 to (m+1) and substitute heq2^k:
    --   1 = (z^m * ratio^(m*k))^(m+1) = z^(m*(m+1)) * (ratio^(m*(m+1)))^k = z^(m*(m+1)) * z^(m*k) = z^(m*(k+m+1))!
    have h1 := congrArg (· ^ (m + 1)) heq1
    rw [one_zpow, mul_zpow, ← zpow_mul, ← zpow_mul] at h1
    have hcomm : m * k * (m + 1) = (m * (m + 1)) * k := by ring
    have hrk : ratio ^ (m * k * (m + 1)) = (x 2 ^ m) ^ k := by
      rw [hcomm, zpow_mul, heq2]
    rw [hrk, ← zpow_mul, ← zpow_add₀ hx2] at h1
    rw [show m * (k + m + 1) = m * (m + 1) + m * k by ring]
    exact h1
  -- Since z^(m*(k+m+1)) = 1 on a nonempty Zariski-open set over an infinite field, the exponent MUST be 0!
  have hexp0 : m * (k + m + 1) = 0 := by
    by_contra hne
    -- Pick a point x₀ with eval x₀ D ≠ 0, then slice in variable 2 (z)!
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hD
    let Dz : Polynomial K := aeval ![Polynomial.C (x₀ 0), Polynomial.C (x₀ 1), Polynomial.X, Polynomial.C (x₀ 3)] D
    have hDz_eval : ∀ z : K, Dz.eval z = eval ![x₀ 0, x₀ 1, z, x₀ 3] D := fun z ↦ by
      have haev : ∀ p : MvPolynomial (Fin 4) K,
          (aeval ![Polynomial.C (x₀ 0), Polynomial.C (x₀ 1), Polynomial.X, Polynomial.C (x₀ 3)] p).eval z =
            eval ![x₀ 0, x₀ 1, z, x₀ 3] p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, Polynomial.eval_mul, aeval_X, eval_X, hp]
          fin_cases i <;> simp
      exact haev D
    have hDz_ne : Dz ≠ 0 := by
      intro h0
      have h := hDz_eval (x₀ 2)
      rw [h0, Polynomial.eval_zero] at h
      have hx0eq : ![x₀ 0, x₀ 1, x₀ 2, x₀ 3] = x₀ := by funext i; fin_cases i <;> rfl
      rw [hx0eq] at h
      exact hx₀ h.symm
    let n : ℕ := (m * (k + m + 1)).natAbs
    have hn_pos : 1 ≤ n := Int.natAbs_pos.mpr hne
    let Zpoly : Polynomial K := Polynomial.X ^ n - 1
    have hZpoly_ne : Zpoly ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp [Zpoly, zero_pow (by omega : n ≠ 0)] at this
    obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset ({0} ∪ Dz.roots.toFinset ∪ Zpoly.roots.toFinset)
    have hz0_ne : z₀ ≠ 0 := fun h ↦ hz₀ (by simp [h])
    have hDz0 : Dz.eval z₀ ≠ 0 := fun h ↦ hz₀ (by
      simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hDz_ne]
      exact Or.inl (Or.inr h))
    have hZ0 : Zpoly.eval z₀ ≠ 0 := fun h ↦ hz₀ (by
      simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hZpoly_ne]
      exact Or.inr h)
    have hpow_z0 := hpow ![x₀ 0, x₀ 1, z₀, x₀ 3] (by rwa [← hDz_eval])
    simp only [Matrix.cons_val] at hpow_z0
    -- z₀ ^ (m * (k + m + 1)) = 1 implies z₀ ^ n = 1!
    have hzn1 : z₀ ^ n = 1 := by
      rcases Int.natAbs_eq (m * (k + m + 1)) with hpos | hneg
      · rw [hpos, zpow_natCast] at hpow_z0; exact hpow_z0
      · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hpow_z0; exact hpow_z0
    exact hZ0 (by simp [Zpoly, hzn1])
  have hk_eq : k = -(m + 1) := by
    have h1 : k + m + 1 = 0 := (mul_eq_zero.mp hexp0).resolve_left hm0
    omega
  have hm_ne : m ≠ -1 := by
    intro hm1
    subst hm1
    have hk0 : k = 0 := by omega
    subst hk0
    have hX2_ne : (X 2 - 1 : MvPolynomial (Fin 4) K) ≠ 0 := by
      intro h0; have := congrArg (eval (fun _ ↦ (0 : K))) h0; simp at this
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero (mul_ne_zero hD hX2_ne)
    rw [map_mul, map_sub, eval_X, map_one] at hx₀
    obtain ⟨⟨u, v, w, r, hu, hv, hw, hr, hsol⟩, hGx⟩ := H x₀ (left_ne_zero_of_mul hx₀)
    simp only [G, map_mul, eval_X, mul_ne_zero_iff] at hGx
    obtain ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩ := hGx
    rw [monoAnti_localEquation4_iff 0 (-1) hx0 hx1 hx2 hx3 hu hv hw hr] at hsol
    obtain ⟨-, hvxz, -, hr2, -⟩ := hsol
    rw [hvxz, zpow_zero, zpow_zero, mul_one, mul_one, mul_zpow] at hr2
    have h1 : x₀ 0 ^ (-1 : ℤ) * (x₀ 2 ^ (-1 : ℤ) - 1) = 0 := by linear_combination hr2
    have h2 : x₀ 2 ^ (-1 : ℤ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (zpow_ne_zero _ hx0))
    have h3 : x₀ 2 = 1 := by simpa using h2
    exact right_ne_zero_of_mul hx₀ (sub_eq_zero.mpr h3)
  exact ⟨hm_ne, hk_eq⟩

/-- **Complete Monomial Antidiagonal No-Go:**
over every infinite field `K` with `(2 : K) ≠ 0`, NO pair `(k, m) : ℤ × ℤ` gives generically unique
nonzero local outputs for `[[0, t, 0], [t^k, 0, 0], [0, 0, t^m]]`! -/
theorem monomial_antidiag_not_generically_unique [Infinite K] (h2 : (2 : K) ≠ 0) (k m : ℤ)
    (R : Quadruple K → Quadruple K) :
    ¬ Generically fun x : Fin 4 → K ↦
      (R (x 0, x 1, x 2, x 3)).1 ≠ 0 ∧ (R (x 0, x 1, x 2, x 3)).2.1 ≠ 0 ∧
      (R (x 0, x 1, x 2, x 3)).2.2.1 ≠ 0 ∧ (R (x 0, x 1, x 2, x 3)).2.2.2 ≠ 0 ∧
      ∀ q' : Quadruple K,
        q'.1 ≠ 0 → q'.2.1 ≠ 0 → q'.2.2.1 ≠ 0 → q'.2.2.2 ≠ 0 →
        (LocalEquation4 (monoAntiBlock k m) (x 0, x 1, x 2, x 3) q' ↔
          q' = R (x 0, x 1, x 2, x 3)) := by
  intro huniq
  let G : MvPolynomial (Fin 4) K := X 0 * X 1 * X 2 * X 3
  have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    (X_ne_zero 2)) (X_ne_zero 3)
  by_cases hm0 : m = 0
  · -- m = 0 (e ≡ 1): scaling (u, w) -> (-u, -w) preserves LocalEquation4!
    subst hm0
    obtain ⟨D, hD, H⟩ := huniq.and ⟨G, hG, fun x hx ↦ hx⟩
    obtain ⟨x, hx⟩ := exists_eval_ne_zero hD
    obtain ⟨⟨hu, hv, hw, hr, hux⟩, hGx⟩ := H x hx
    simp only [G, map_mul, eval_X, mul_ne_zero_iff] at hGx
    obtain ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩ := hGx
    set q' := R (x 0, x 1, x 2, x 3)
    have hsol := (hux q' hu hv hw hr).mpr rfl
    rw [monoAnti_localEquation4_iff k 0 hx0 hx1 hx2 hx3 hu hv hw hr] at hsol
    have hsol2 : LocalEquation4 (monoAntiBlock k 0) (x 0, x 1, x 2, x 3)
        (-q'.1, q'.2.1, -q'.2.2.1, q'.2.2.2) := by
      rw [monoAnti_localEquation4_iff k 0 hx0 hx1 hx2 hx3 (neg_ne_zero.mpr hu) hv
        (neg_ne_zero.mpr hw) hr]
      obtain ⟨huw, hvxz, hr1, hr2, hr3⟩ := hsol
      exact ⟨by linear_combination huw, hvxz, by simpa using hr1, by simpa using hr2, by simp⟩
    have heq := (hux (-q'.1, q'.2.1, -q'.2.2.1, q'.2.2.2)
      (neg_ne_zero.mpr hu) hv (neg_ne_zero.mpr hw) hr).mp hsol2
    have hu_eq : -q'.1 = q'.1 := congrArg Prod.fst heq
    exact mul_ne_zero h2 hu (by linear_combination -hu_eq : (2 : K) * q'.1 = 0)
  · -- m ≠ 0: generic solvability forces k = -(m + 1), then monoAnti_involution refutes uniqueness!
    have hout : Generically fun x : Fin 4 → K ↦
        ∃ u v w r : K, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ r ≠ 0 ∧
          LocalEquation4 (monoAntiBlock k m) (x 0, x 1, x 2, x 3) (u, v, w, r) :=
      huniq.mono fun x ⟨hu, hv, hw, hr, hux⟩ ↦
        ⟨_, _, _, _, hu, hv, hw, hr, (hux _ hu hv hw hr).mpr rfl⟩
    obtain ⟨-, hk⟩ := monoAnti_solvable_forces_k k m hm0 hout
    subst hk
    obtain ⟨D, hD, H⟩ := huniq.and ⟨G, hG, fun x hx ↦ hx⟩
    obtain ⟨x, hx⟩ := exists_eval_ne_zero hD
    obtain ⟨⟨hu, hv, hw, hr, hux⟩, hGx⟩ := H x hx
    simp only [G, map_mul, eval_X, mul_ne_zero_iff] at hGx
    obtain ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩ := hGx
    set q' := R (x 0, x 1, x 2, x 3)
    have hsol := (hux q' hu hv hw hr).mpr rfl
    have hsol2 := monoAnti_involution m hx0 hx1 hx2 hx3 hu hv hw hr hsol
    have hsign_ne : (-1 : K) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)
    have heq := (hux (-q'.1, q'.2.1, -q'.2.2.1, (-1 : K) ^ m * q'.2.2.2)
      (neg_ne_zero.mpr hu) hv (neg_ne_zero.mpr hw) (mul_ne_zero hsign_ne hr)).mp hsol2
    have hu_eq : -q'.1 = q'.1 := congrArg Prod.fst heq
    exact mul_ne_zero h2 hu (by linear_combination -hu_eq : (2 : K) * q'.1 = 0)

end MonomialAntidiag

end IntegrableSystems.Simplex.OP6HigherN.ShapeAFibreNoGo
