module

public import IntegrableSystems.Simplex.OP3CharP.UniquePurelyInsep
public import IntegrableSystems.Simplex.TGL2BirCurveClass.Degree
public import IntegrableSystems.Simplex.TGL2BirCurveClass.BirationalForm
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Birational curve families in characteristic `p`: off-diagonal entries are Frobenius-linear

Over an algebraically closed field `K` of characteristic `p > 0`, let
`A(t) = [[a(t), b(t)], [c(t), d(t)]]` (`curveBlock a b c d`) be a polynomial curve family on
`𝔸¹` with `det A = a d - b c ≠ 0`. In characteristic zero (`TGL2BirCurveClass.Degree`), generic
uniqueness of the local output forces `deg c ≤ 1`. In characteristic `p`, Frobenius twists such
as `[[1, 0], [t^p, 1]]` have `deg c = p > 1` while remaining globally birational and satisfying
the tetrahedron equation.

This file proves the exact positive-characteristic analogue:

* `exists_expand_separable`: every nonconstant `c : K[X]` decomposes as `c = expand K (p ^ m) c̃`
  with `c̃.derivative ≠ 0` and `0 < c̃.natDegree`.
* `exists_affine_comp_of_frobenius_rational`: if `c.eval (v y) = α * c.eval y + β` (`α ≠ 0`) and
  `v` is Frobenius-rational on an infinite set `S`, then there exist `λ ≠ 0` and `μ` such that
  `c̃.comp (C λ * X + C μ) = C α * c̃ + C β`.
* `eq_of_comp_charP`: if `2 ≤ c̃.natDegree`, `c̃.derivative ≠ 0`, `α ≠ 0`, `λ ≠ 0`, and
  `c̃.comp (C λ * X + C μ) = C α * c̃ + C β`, then either
  `(¬ (p ∣ c̃.natDegree)) ∧ β = c̃.eval (charPTailRoot c̃) * (1 - α)` or
  `(p ∣ c̃.natDegree) ∧ α ^ (c̃.natDegree - (c̃.derivative.natDegree + 1)) = 1`.
* `not_generically_unique_of_zero_diag_charP`: `a = d = 0` has no generically unique output in
  every characteristic `p > 0` (including `p = 2`).
* `frobenius_linear_lowerLeft_of_generic`: generic forward uniqueness forces
  `∃ m c₁ c₀, c = C c₁ * X ^ (p ^ m) + C c₀`.
* `frobenius_linear_upperRight_of_generic`: generic reverse uniqueness forces
  `∃ n b₁ b₀, b = C b₁ * X ^ (p ^ n) + C b₀`.
* `frobenius_linear_hirota_upper_of_generic`, `frobenius_linear_hirota_lower_of_generic`: the
  exact Frobenius-linear classification for the Hirota families `[[a, 1], [1, 0]]` and
  `[[0, 1], [1, d]]`.
* `birationalClaim_hyp_frobenius_linear`: the exact form for the hypotheses of
  `TGL2Birational.BirationalClaim K 1`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP3CharP

open Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf mapTriple)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification
  (curveBlock exists_polynomial_of_aeval false_of_generically aeval_eq_of_infinite)
open IntegrableSystems.Simplex.TGL2BirCurveClass
  (UniqueAt entry31 entry13 entry32 entry21 entry22 generically_eval_ne_zero
    infinite_of_finite_not infinite_inter_ne_zero localEquation_swap_of_zero
    localEquation_antidiag transpose_curveBlock
    generically_slice_mid generically_slice_first inTriple_mid inTriple_first
    toPoly toPoly_injective lbl unlbl tripleOf_comp_fst localEquation_lbl mapTriple_lbl_unlbl)

section FrobeniusTools

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Over an algebraically closed field of char `p`, the Frobenius endomorphism is bijective. -/
theorem frobenius_bijective [IsAlgClosed K] : Function.Bijective (frobenius K p) := by
  refine ⟨frobenius_inj K p, fun a ↦ ?_⟩
  have hdeg : (X ^ p - C a : K[X]).degree ≠ 0 := by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hnd : (X ^ p - C a : K[X]).natDegree = p := by
      rw [natDegree_sub_C, natDegree_X_pow]
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ p - C a) hdeg
  refine ⟨r, ?_⟩
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  exact hr

/-- Over an algebraically closed field of char `p`, `iterateFrobenius K p k` is bijective. -/
theorem iterateFrobenius_bijective [IsAlgClosed K] (k : ℕ) :
    Function.Bijective (iterateFrobenius K p k) := by
  have hfn : (iterateFrobenius K p k : K → K) = (frobenius K p)^[k] := by
    induction k with
    | zero => funext x; simp
    | succ k ih =>
      funext x
      rw [Function.iterate_succ_apply', ← ih, iterateFrobenius_def, iterateFrobenius_def,
        frobenius_def, pow_succ, pow_mul]
  rw [hfn]
  exact (frobenius_bijective (K := K) (p := p)).iterate k

/-- The `k`-th iterate of Frobenius as a ring automorphism of an algebraically closed field `K`. -/
noncomputable def frobEquiv [IsAlgClosed K] (k : ℕ) : K ≃+* K :=
  RingEquiv.ofBijective (iterateFrobenius K p k) (iterateFrobenius_bijective k)

/-- The inverse of the `k`-th iterate of Frobenius on an algebraically closed field `K`. -/
noncomputable def frobInv [IsAlgClosed K] (k : ℕ) : K ≃+* K :=
  (frobEquiv (K := K) (p := p) k).symm

@[simp]
theorem frobInv_pow [IsAlgClosed K] (k : ℕ) (x : K) :
    (frobInv (K := K) (p := p) k x) ^ (p ^ k) = x := by
  change (frobEquiv (K := K) (p := p) k) ((frobEquiv (K := K) (p := p) k).symm x) = x
  exact (frobEquiv (K := K) (p := p) k).apply_symm_apply x

@[simp]
theorem frobInv_apply_pow [IsAlgClosed K] (k : ℕ) (x : K) :
    frobInv (K := K) (p := p) k (x ^ (p ^ k)) = x := by
  change (frobEquiv (K := K) (p := p) k).symm ((frobEquiv (K := K) (p := p) k) x) = x
  exact (frobEquiv (K := K) (p := p) k).symm_apply_apply x

/-- Every nonconstant polynomial over a field of char `p` factors as `expand K (p ^ m) cs`
with `cs.derivative ≠ 0` and `0 < cs.natDegree`. -/
theorem exists_expand_separable :
    ∀ c : K[X], 0 < c.natDegree →
      ∃ (m : ℕ) (cs : K[X]), c = expand K (p ^ m) cs ∧ cs.derivative ≠ 0 ∧ 0 < cs.natDegree := by
  intro c
  induction hn : c.natDegree using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    intro hpos
    by_cases hd : c.derivative = 0
    · have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hce : expand K p (contract p c) = c := expand_contract p hd hp0
      have hdeg : c.natDegree = (contract p c).natDegree * p := by
        conv_lhs => rw [← hce]
        exact natDegree_expand p (contract p c)
      have hpos' : 0 < (contract p c).natDegree := by
        by_contra h0
        have : (contract p c).natDegree = 0 := by omega
        rw [this, zero_mul] at hdeg
        omega
      have hlt : (contract p c).natDegree < n := by
        rw [← hn, hdeg]
        exact lt_mul_of_one_lt_right hpos' hp1
      obtain ⟨m, cs, hcm, hcd, hcpos⟩ := ih _ hlt (contract p c) rfl hpos'
      refine ⟨m + 1, cs, ?_, hcd, hcpos⟩
      rw [← hce, hcm, expand_expand, pow_succ']
    · exact ⟨0, c, by simp, hd, by omega⟩

/-- Evaluating a `p ^ r`-th power of a polynomial equals evaluating its Frobenius-mapped
polynomial at `x ^ (p ^ r)`. -/
theorem eval_map_iterateFrobenius (f : K[X]) (r : ℕ) (x : K) :
    (f.map (iterateFrobenius K p r)).eval (x ^ (p ^ r)) = (f.eval x) ^ (p ^ r) := by
  have h := congrArg (eval x) (map_iterateFrobenius_expand (R := K) p f r)
  simpa [map_expand, expand_eval] using h

/-- If `f.derivative ≠ 0` and `f.comp W = expand K (p ^ k) Q`, then `W = expand K (p ^ k) W₀`. -/
theorem exists_expand_of_comp_eq_expand {f Q : K[X]} (hf : f.derivative ≠ 0) :
    ∀ (k : ℕ) (W : K[X]), f.comp W = expand K (p ^ k) Q →
      ∃ W₀ : K[X], W = expand K (p ^ k) W₀ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  intro k
  induction k with
  | zero => intro W _; exact ⟨W, by simp⟩
  | succ k ih =>
    intro W hW
    have hderiv_rhs : (expand K (p ^ (k + 1)) Q).derivative = 0 := by
      rw [pow_succ', expand_mul, derivative_expand]
      simp
    have hderiv_lhs : (f.comp W).derivative = 0 := by rw [hW, hderiv_rhs]
    rw [derivative_comp] at hderiv_lhs
    have hWd : W.derivative = 0 := by
      by_cases hW0 : W.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hW0, derivative_C]
      · have hcomp_ne : f.derivative.comp W ≠ 0 := by
          intro h0
          by_cases hfd0 : f.derivative.natDegree = 0
          · rw [eq_C_of_natDegree_eq_zero hfd0, C_comp] at h0
            exact hf (by rw [eq_C_of_natDegree_eq_zero hfd0, h0])
          · have hnd := congrArg natDegree h0
            rw [natDegree_comp, natDegree_zero] at hnd
            exact mul_ne_zero hfd0 hW0 hnd
        exact (mul_eq_zero.mp hderiv_lhs).resolve_right hcomp_ne
    have hWc : expand K p (contract p W) = W := expand_contract p hWd hp0
    have hcomp_exp : expand K p (f.comp (contract p W)) = expand K p (expand K (p ^ k) Q) := by
      have h1 : expand K p (f.comp (contract p W)) = f.comp (expand K p (contract p W)) := by
        rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc]
      rw [h1, hWc, hW, pow_succ', expand_mul]
    have hstep : f.comp (contract p W) = expand K (p ^ k) Q := expand_injective hppos hcomp_exp
    obtain ⟨W₀, hW₀⟩ := ih (contract p W) hstep
    refine ⟨W₀, ?_⟩
    rw [← hWc, hW₀, expand_expand, pow_succ']

/-- **Frobenius-rational solution of `c(v(y)) = α c(y) + β` yields an affine substitution on `cs`.** -/
theorem exists_affine_comp_of_frobenius_rational [IsAlgClosed K]
    {c cs : K[X]} {m : ℕ} (hc_eq : c = expand K (p ^ m) cs) (hcsd : cs.derivative ≠ 0)
    (hcspos : 0 < cs.natDegree) {α β : K} (hα : α ≠ 0)
    (v : K → K) (e : ℕ) (N D : K[X]) (hD : D ≠ 0)
    (hS : {y | D.eval y ≠ 0 ∧ c.eval (v y) = α * c.eval y + β ∧
      (v y) ^ (p ^ e) * D.eval y = N.eval y}.Infinite) :
    ∃ lam mu : K, lam ≠ 0 ∧ cs.comp (C lam * X + C mu) = C α * cs + C β := by
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  set k : ℕ := max e m
  set r : ℕ := k - m
  set s : ℕ := k - e
  have hmr : m + r = k := Nat.add_sub_cancel' (le_max_right e m)
  have hes : e + s = k := Nat.add_sub_cancel' (le_max_left e m)
  set cr : K[X] := cs.map (iterateFrobenius K p r)
  have hcr_deg : cr.natDegree = cs.natDegree :=
    natDegree_map_eq_of_injective (iterateFrobenius_bijective (K := K) (p := p) r).1 _
  have hcr_pos : 0 < cr.natDegree := by omega
  have hcr_d : cr.derivative ≠ 0 := by
    dsimp only [cr]
    rw [derivative_map]
    intro h0
    apply hcsd
    exact map_injective _ (iterateFrobenius_bijective (K := K) (p := p) r).1
      (by rwa [Polynomial.map_zero])
  have hDs : D ^ (p ^ s) ≠ 0 := pow_ne_zero _ hD
  have hset : {y | (D ^ (p ^ s)).eval y ≠ 0 ∧
      cr.eval ((N ^ (p ^ s)).eval y / (D ^ (p ^ s)).eval y) =
        ((C α * c + C β) ^ (p ^ r)).eval y}.Infinite := by
    refine hS.mono fun y hy ↦ ?_
    obtain ⟨hDy, hcv, hvy⟩ := hy
    have hDsy : (D ^ (p ^ s)).eval y ≠ 0 := by
      rw [eval_pow]; exact pow_ne_zero _ hDy
    refine ⟨hDsy, ?_⟩
    have hvk : (v y) ^ (p ^ k) = (N ^ (p ^ s)).eval y / (D ^ (p ^ s)).eval y := by
      rw [← hes, pow_add, pow_mul, eval_pow, eval_pow, ← div_pow]
      congr 1
      rw [← hvy, mul_div_cancel_right₀ _ hDy]
    rw [← hvk, ← hmr, pow_add, pow_mul, eval_map_iterateFrobenius]
    have hceval : cs.eval ((v y) ^ (p ^ m)) = c.eval (v y) := by
      rw [hc_eq, expand_eval]
    rw [hceval, hcv]
    simp [eval_pow]
  have hV := aeval_eq_of_infinite hDs hset
  obtain ⟨W, -, hW⟩ := exists_polynomial_of_aeval hcr_pos hV
  have hrhs : (C α * c + C β) ^ (p ^ r) =
      expand K (p ^ k) (C (α ^ (p ^ r)) * cr + C (β ^ (p ^ r))) := by
    have h1 : C α * c + C β = expand K (p ^ m) (C α * cs + C β) := by
      rw [hc_eq, map_add, map_mul, expand_C, expand_C]
    rw [h1, ← map_iterateFrobenius_expand (R := K) p _ r, map_expand, map_expand, expand_expand,
      ← pow_add, add_comm r m, hmr]
    congr 1
    simp [cr, iterateFrobenius_def]
  rw [hrhs] at hW
  obtain ⟨W₀, hW₀⟩ := exists_expand_of_comp_eq_expand hcr_d k W hW
  have hcomp_cr : cr.comp W₀ = C (α ^ (p ^ r)) * cr + C (β ^ (p ^ r)) := by
    refine expand_injective (pow_pos hppos k) ?_
    have h1 : expand K (p ^ k) (cr.comp W₀) = cr.comp (expand K (p ^ k) W₀) := by
      rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc]
    rw [h1, ← hW₀, hW]
  let finv : K →+* K := (frobInv (K := K) (p := p) r).toRingHom
  have hcr_inv : cr.map finv = cs := by
    rw [Polynomial.map_map]
    have hcomp : finv.comp (iterateFrobenius K p r) = RingHom.id K := by
      ext x
      exact frobInv_apply_pow r x
    rw [hcomp, Polynomial.map_id]
  set U : K[X] := W₀.map finv
  have hU : cs.comp U = C α * cs + C β := by
    have hm := congrArg (Polynomial.map finv) hcomp_cr
    rw [Polynomial.map_comp, hcr_inv, Polynomial.map_add, Polynomial.map_mul,
      map_C, map_C, hcr_inv] at hm
    have hα' : finv (α ^ (p ^ r)) = α := frobInv_apply_pow r α
    have hβ' : finv (β ^ (p ^ r)) = β := frobInv_apply_pow r β
    rwa [hα', hβ'] at hm
  have hdegU : U.natDegree = 1 := by
    have e := congrArg natDegree hU
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul hα] at e
    exact Nat.eq_of_mul_eq_mul_left hcspos (by rw [e, mul_one])
  obtain ⟨lam, mu, hUeq⟩ := exists_eq_X_add_C_of_natDegree_le_one hdegU.le
  have hlam : lam ≠ 0 := by
    rintro rfl
    rw [hUeq] at hdegU
    simp at hdegU
  exact ⟨lam, mu, hlam, by rwa [← hUeq]⟩

end FrobeniusTools

section FunctionalEq

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Degree bound for `C lam * X + C mu`. -/
lemma natDegree_affine_le_one (lam mu : K) : (C lam * X + C mu).natDegree ≤ 1 := by
  rw [natDegree_add_C]
  exact (natDegree_C_mul_le _ _).trans (by simp)

/-- Leading coefficient of `(C lam * X + C mu) ^ n`. -/
lemma coeff_pow_affine_top (lam mu : K) (n : ℕ) :
    ((C lam * X + C mu) ^ n).coeff n = lam ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (C lam * X + C mu) ^ n * (C lam * X) = C lam * ((C lam * X + C mu) ^ n * X) := by
      ring
    rw [pow_succ, mul_add, hmul, coeff_add, coeff_C_mul, coeff_mul_X, coeff_mul_C]
    have hzero : ((C lam * X + C mu) ^ n).coeff (n + 1) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      calc ((C lam * X + C mu) ^ n).natDegree
          ≤ n * (C lam * X + C mu).natDegree := natDegree_pow_le
        _ ≤ n * 1 := Nat.mul_le_mul_left n (natDegree_affine_le_one lam mu)
        _ < n + 1 := by omega
    rw [ih, hzero, zero_mul, add_zero, pow_succ']

/-- Sub-leading coefficient of `(C lam * X + C mu) ^ n` for `1 ≤ n`. -/
lemma coeff_pow_affine_pred (lam mu : K) :
    ∀ n : ℕ, 1 ≤ n → ((C lam * X + C mu) ^ n).coeff (n - 1) = (n : K) * lam ^ (n - 1) * mu := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [Nat.add_sub_cancel]
      have hmul : (C lam * X + C mu) ^ n * (C lam * X) = C lam * ((C lam * X + C mu) ^ n * X) := by
        ring
      rw [pow_succ, mul_add, hmul, coeff_add, coeff_C_mul, coeff_mul_C]
      have hX : ((C lam * X + C mu) ^ n * X).coeff n = ((C lam * X + C mu) ^ n).coeff (n - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        have e := coeff_mul_X ((C lam * X + C mu) ^ n) k
        rwa [show k + 1 = n by omega, show k = n - 1 by omega] at e
      rw [hX, ih hn, coeff_pow_affine_top]
      have hpow : lam ^ (n - 1) * lam = lam ^ n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hcast : ((n + 1 : ℕ) : K) = (n : K) + 1 := by simp
      rw [hcast]
      linear_combination (n : K) * mu * hpow

/-- Leading coefficient of `f.comp (C lam * X + C mu)`. -/
lemma coeff_comp_affine_top (f : K[X]) (lam mu : K) :
    (f.comp (C lam * X + C mu)).coeff f.natDegree = f.leadingCoeff * lam ^ f.natDegree := by
  rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
  by_cases hf : f = 0
  · simp [hf]
  have hmem : f.natDegree ∈ f.support := mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hf)
  rw [Finset.sum_eq_single f.natDegree]
  · rw [coeff_C_mul, coeff_pow_affine_top, leadingCoeff]
  · intro i hi hne
    have hlt : i < f.natDegree := lt_of_le_of_ne (le_natDegree_of_mem_supp i hi) hne
    have hzc : ((C lam * X + C mu) ^ i).coeff f.natDegree = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      calc ((C lam * X + C mu) ^ i).natDegree
          ≤ i * (C lam * X + C mu).natDegree := natDegree_pow_le
        _ ≤ i * 1 := Nat.mul_le_mul_left i (natDegree_affine_le_one lam mu)
        _ < f.natDegree := by omega
    rw [coeff_C_mul, hzc, mul_zero]
  · intro hnot; exact (hnot hmem).elim

/-- Sub-leading coefficient of `f.comp (C lam * X + C mu)` for `1 ≤ f.natDegree`. -/
lemma coeff_comp_affine_pred (f : K[X]) (hf : 1 ≤ f.natDegree) (lam mu : K) :
    (f.comp (C lam * X + C mu)).coeff (f.natDegree - 1) =
      f.leadingCoeff * (f.natDegree : K) * lam ^ (f.natDegree - 1) * mu +
        f.coeff (f.natDegree - 1) * lam ^ (f.natDegree - 1) := by
  rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
  have hsub : f.support ⊆ Finset.range (f.natDegree + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))
  rw [Finset.sum_subset hsub (fun i _ hi ↦ by
    rw [notMem_support_iff.mp hi, C_0, zero_mul, coeff_zero])]
  have hsplit : Finset.range (f.natDegree + 1) =
      insert f.natDegree (insert (f.natDegree - 1) (Finset.range (f.natDegree - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hrest : ∑ i ∈ Finset.range (f.natDegree - 1),
      (C (f.coeff i) * (C lam * X + C mu) ^ i).coeff (f.natDegree - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : i < f.natDegree - 1 := Finset.mem_range.mp hi
    have hzc : ((C lam * X + C mu) ^ i).coeff (f.natDegree - 1) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      calc ((C lam * X + C mu) ^ i).natDegree
          ≤ i * (C lam * X + C mu).natDegree := natDegree_pow_le
        _ ≤ i * 1 := Nat.mul_le_mul_left i (natDegree_affine_le_one lam mu)
        _ < f.natDegree - 1 := by omega
    rw [coeff_C_mul, hzc, mul_zero]
  rw [hrest, add_zero, coeff_C_mul, coeff_C_mul, coeff_pow_affine_pred lam mu f.natDegree hf,
    coeff_pow_affine_top, leadingCoeff]
  ring

/-- The characteristic-`p` tail root `-c_{d-1} / (d c_d)` (meaningful when `¬ (p ∣ d)`). -/
noncomputable def charPTailRoot (f : K[X]) : K :=
  -f.coeff (f.natDegree - 1) / ((f.natDegree : K) * f.leadingCoeff)

/-- **Functional equation `f(λ t + μ) = α f(t) + β` in characteristic `p`.** -/
theorem eq_of_comp_charP {f : K[X]} (hm : 2 ≤ f.natDegree) (hfd : f.derivative ≠ 0)
    {α β lam mu : K} (_hα : α ≠ 0) (hlam : lam ≠ 0)
    (h : f.comp (C lam * X + C mu) = C α * f + C β) :
    lam ^ f.natDegree = α ∧
    (((f.natDegree : K) ≠ 0 →
        lam * charPTailRoot f + mu = charPTailRoot f ∧ β = f.eval (charPTailRoot f) * (1 - α)) ∧
      ((f.natDegree : K) = 0 →
        f.derivative.natDegree + 1 < f.natDegree ∧
          α ^ (f.natDegree - (f.derivative.natDegree + 1)) = 1)) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hm
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have htop : lam ^ f.natDegree = α := by
    have e := congrArg (fun q : K[X] ↦ q.coeff f.natDegree) h
    rw [coeff_comp_affine_top, coeff_add, coeff_C_mul, coeff_C_of_ne_zero (by omega), add_zero,
      ← leadingCoeff] at e
    exact mul_left_cancel₀ hlc (by linear_combination e)
  refine ⟨htop, ?_, ?_⟩
  · intro hdne
    have e := congrArg (fun q : K[X] ↦ q.coeff (f.natDegree - 1)) h
    rw [coeff_comp_affine_pred f (by omega), coeff_add, coeff_C_mul,
      coeff_C_of_ne_zero (by omega), add_zero] at e
    have hpow : lam ^ (f.natDegree - 1) * lam = α := by
      rw [← htop]
      conv_rhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ]
    have hlp : lam ^ (f.natDegree - 1) ≠ 0 := pow_ne_zero _ hlam
    have hlin : f.leadingCoeff * (f.natDegree : K) * mu + f.coeff (f.natDegree - 1) =
        lam * f.coeff (f.natDegree - 1) := by
      apply mul_left_cancel₀ hlp
      linear_combination e - f.coeff (f.natDegree - 1) * hpow
    have hfix : lam * charPTailRoot f + mu = charPTailRoot f := by
      unfold charPTailRoot
      have hden : (f.natDegree : K) * f.leadingCoeff ≠ 0 := mul_ne_zero hdne hlc
      field_simp [hden]
      linear_combination hlin
    have hβ : β = f.eval (charPTailRoot f) * (1 - α) := by
      have ev := congrArg (eval (charPTailRoot f)) h
      simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hfix] at ev
      linear_combination -ev
    exact ⟨hfix, hβ⟩
  · intro hd0
    have hlt : f.derivative.natDegree + 1 < f.natDegree := by
      have hle : f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
      have hne : f.derivative.natDegree ≠ f.natDegree - 1 := by
        intro heq
        have hlc_d : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
          rw [← heq]
          exact leadingCoeff_ne_zero.mpr hfd
        have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by
          have h1 : ((f.natDegree - 1 : ℕ) : K) + ((1 : ℕ) : K) = (f.natDegree : K) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
          simpa using h1
        rw [coeff_derivative, hcast, hd0, mul_zero] at hlc_d
        exact hlc_d rfl
      omega
    have hd_eq : C lam * (f.derivative.comp (C lam * X + C mu)) = C α * f.derivative := by
      have e := congrArg derivative h
      rw [derivative_comp, derivative_add, derivative_C_mul_X, derivative_C, add_zero,
        derivative_add, derivative_C_mul, derivative_C, add_zero] at e
      linear_combination e
    set k : ℕ := f.derivative.natDegree + 1
    have hk : lam ^ k = α := by
      have e := congrArg (fun q : K[X] ↦ q.coeff f.derivative.natDegree) hd_eq
      rw [coeff_C_mul, coeff_comp_affine_top, coeff_C_mul, ← leadingCoeff] at e
      have hlcd : f.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hfd
      have e' : f.derivative.leadingCoeff * (lam ^ k) = f.derivative.leadingCoeff * α := by
        simp only [k, pow_succ']
        linear_combination e
      exact mul_left_cancel₀ hlcd e'
    have hlam_pow : lam ^ (f.natDegree - k) = 1 := by
      have e : lam ^ k * lam ^ (f.natDegree - k) = lam ^ k * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, htop, hk]
      exact mul_left_cancel₀ (pow_ne_zero k hlam) e
    refine ⟨hlt, ?_⟩
    rw [← hk, ← pow_mul, mul_comm, pow_mul, hlam_pow, one_pow]

/-- If `g.comp (C lam * X) = C α * g` and `lam ^ j ≠ lam ^ g.natDegree` for all `j < g.natDegree`,
then `g = C g.leadingCoeff * X ^ g.natDegree`. -/
lemma eq_C_mul_X_pow_of_scale {g : K[X]} {lam α : K} (hg : g ≠ 0)
    (h : g.comp (C lam * X) = C α * g)
    (hsep : ∀ j < g.natDegree, lam ^ j ≠ lam ^ g.natDegree) :
    g = C g.leadingCoeff * X ^ g.natDegree := by
  have hcomp_coeff : ∀ j, (g.comp (C lam * X)).coeff j = g.coeff j * lam ^ j := by
    intro j
    rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
    have hcoeff_term : ∀ i, (C (g.coeff i) * (C lam * X) ^ i).coeff j =
        if i = j then g.coeff j * lam ^ j else 0 := by
      intro i
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    simp_rw [hcoeff_term]
    by_cases hj : j ∈ g.support
    · rw [Finset.sum_eq_single j (fun i _ hne ↦ ite_eq_right hne) (fun h0 ↦ (h0 hj).elim),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (fun (heq : i = j) ↦ hj (heq ▸ hi))),
        notMem_support_iff.mp hj, zero_mul]
  have hα : α = lam ^ g.natDegree := by
    have e := congrArg (fun q : K[X] ↦ q.coeff g.natDegree) h
    rw [hcomp_coeff, coeff_C_mul, ← leadingCoeff] at e
    exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hg) (by linear_combination -e)
  ext j
  rw [coeff_C_mul_X_pow]
  split_ifs with hij
  · subst hij; rfl
  · by_cases hlt : j < g.natDegree
    · have e := congrArg (fun q : K[X] ↦ q.coeff j) h
      rw [hcomp_coeff, coeff_C_mul, hα] at e
      have e' : g.coeff j * (lam ^ j - lam ^ g.natDegree) = 0 := by linear_combination e
      exact (mul_eq_zero.mp e').resolve_right (sub_ne_zero.mpr (hsep j hlt))
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hij))

/-- A nonconstant polynomial avoids `0` and all `k`-th roots of unity (`1 ≤ k ≤ M`) generically. -/
lemma generically_eval_pow_ne_one [Infinite K] {c : K[X]} (hc : 0 < c.natDegree) (M : ℕ) (i : Fin 2) :
    Generically fun pt : Fin 2 → K ↦
      c.eval (pt i) ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ M → (c.eval (pt i)) ^ k ≠ 1 := by
  have hc0 : c ≠ 0 := ne_zero_of_natDegree_gt hc
  induction M with
  | zero =>
    exact (generically_eval_ne_zero hc0 i).mono fun pt hpt ↦ ⟨hpt, fun k hk1 hk0 ↦ by omega⟩
  | succ M ih =>
    have hck : c ^ (M + 1) - 1 ≠ 0 := by
      intro h0
      have e := congrArg natDegree h0
      rw [show (1 : K[X]) = C 1 from C_1.symm, natDegree_sub_C, natDegree_pow, natDegree_zero] at e
      have : 0 < (M + 1) * c.natDegree := Nat.mul_pos (Nat.succ_pos M) hc
      omega
    refine (ih.and (generically_eval_ne_zero hck i)).mono fun pt ⟨⟨h0, hM⟩, hsucc⟩ ↦ ⟨h0, ?_⟩
    intro k hk1 hkM
    rcases Nat.eq_or_lt_of_le hkM with rfl | hlt
    · intro h1
      apply hsucc
      simp [h1]
    · exact hM k hk1 (Nat.lt_succ_iff.mp hlt)

/-- Pigeonhole on an infinite set mapping into a finite set. -/
lemma exists_infinite_fiber {α β : Type*} {S : Set α} (hS : S.Infinite) {T : Set β} (hT : T.Finite)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) :
    ∃ t ∈ T, {x | x ∈ S ∧ f x = t}.Infinite := by
  by_contra hne
  push Not at hne
  refine hS ((hT.biUnion fun t ht ↦ hne t ht).subset fun x hx ↦ ?_)
  exact Set.mem_biUnion (hf x hx) ⟨hx, rfl⟩

/-- If `c` is nonconstant and for generic `(y, z)` the first slice satisfies `c(v(x)) = c(z) c(x)`
with Frobenius-rational `v`, then `c = C c.leadingCoeff * (X - C r_c) ^ c.natDegree`. -/
theorem eq_pow_linear_of_first_slice [IsAlgClosed K] {c : K[X]} (hc : 0 < c.natDegree)
    (v : (Fin 2 → K) → K → K)
    (hslice : Generically fun pt : Fin 2 → K ↦
      ∃ (S : Set K), S.Infinite ∧
        (∀ x ∈ S, c.eval (v pt x) = c.eval (pt 1) * c.eval x) ∧
        ∃ (e : ℕ) (N D : K[X]), D ≠ 0 ∧
          ∀ x ∈ S, D.eval x ≠ 0 → (v pt x) ^ (p ^ e) * D.eval x = N.eval x) :
    ∃ r_c : K, c = C c.leadingCoeff * (X - C r_c) ^ c.natDegree := by
  obtain ⟨m, cs, hc_eq, hcsd, hcspos⟩ := exists_expand_separable (p := p) c hc
  obtain ⟨pt, ⟨S, hS, hcv, e, N, D, hD, hvy⟩, hz0, hzpow⟩ :=
    (hslice.and (generically_eval_pow_ne_one hc cs.natDegree 1)).exists_point
  obtain ⟨lam, mu, hlam, hcomp⟩ := exists_affine_comp_of_frobenius_rational (p := p) hc_eq hcsd hcspos
    hz0 (v pt) e N D hD ((infinite_inter_ne_zero hS hD).mono
      (s := {x | x ∈ S ∧ D.eval x ≠ 0}) fun x hx ↦
      ⟨hx.2, by rw [hcv x hx.1, add_zero], hvy x hx.1 hx.2⟩)
  have hcs_pow : ∃ t₀ : K, cs = C cs.leadingCoeff * (X - C t₀) ^ cs.natDegree := by
    by_cases hm2 : 2 ≤ cs.natDegree
    · obtain ⟨htop, hndvd, hdvd⟩ := eq_of_comp_charP hm2 hcsd hz0 hlam hcomp
      rw [C_0, add_zero] at hcomp
      by_cases hd0 : (cs.natDegree : K) = 0
      · obtain ⟨hlt, h1⟩ := hdvd hd0
        exact (hzpow _ (by omega) (by omega) h1).elim
      · obtain ⟨hfix, -⟩ := hndvd hd0
        set t₀ := charPTailRoot cs
        set g : K[X] := cs.comp (X + C t₀)
        have hg_deg : g.natDegree = cs.natDegree := by
          rw [natDegree_comp, natDegree_X_add_C, mul_one]
        have hg_lc : g.leadingCoeff = cs.leadingCoeff := by
          have e := coeff_comp_affine_top cs 1 t₀
          rw [one_pow, mul_one, C_1, one_mul] at e
          rw [leadingCoeff, hg_deg]
          exact e
        have hg_scale : g.comp (C lam * X) = C (c.eval (pt 1)) * g := by
          have hsub : (C lam * X + C mu).comp (X + C t₀) = (X + C t₀).comp (C lam * X) := by
            simp only [add_comp, mul_comp, C_comp, X_comp]
            have : C (lam * t₀ + mu) = C t₀ := congrArg C hfix
            rw [mul_add, ← C_mul, add_assoc, ← C_add, this]
          calc g.comp (C lam * X) = cs.comp ((X + C t₀).comp (C lam * X)) := by rw [comp_assoc]
            _ = cs.comp ((C lam * X + C mu).comp (X + C t₀)) := by rw [hsub]
            _ = (cs.comp (C lam * X + C mu)).comp (X + C t₀) := by rw [← comp_assoc]
            _ = (C (c.eval (pt 1)) * cs).comp (X + C t₀) := by rw [hcomp]
            _ = C (c.eval (pt 1)) * g := by rw [mul_comp, C_comp]
        have hg0 : g ≠ 0 := by
          intro h0; rw [h0, natDegree_zero] at hg_deg; omega
        have hg_eq := eq_C_mul_X_pow_of_scale hg0 hg_scale fun j hj ↦ by
          rw [hg_deg] at hj ⊢
          intro hjeq
          have hd_j : lam ^ (cs.natDegree - j) = 1 := by
            have e : lam ^ j * lam ^ (cs.natDegree - j) = lam ^ j * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj), mul_one, ← hjeq]
            exact mul_left_cancel₀ (pow_ne_zero j hlam) e
          apply hzpow (cs.natDegree - j) (by omega) (by omega)
          rw [← htop, ← pow_mul, mul_comm, pow_mul, hd_j, one_pow]
        refine ⟨t₀, ?_⟩
        have hcomp_back : g.comp (X - C t₀) = cs := by
          simp [g, comp_assoc]
        conv_lhs => rw [← hcomp_back, hg_eq, hg_lc, hg_deg]
        simp
    · have hd1 : cs.natDegree = 1 := by omega
      obtain ⟨c₁, c₀, hcs1⟩ := exists_eq_X_add_C_of_natDegree_le_one hd1.le
      have hc₁ : c₁ ≠ 0 := by
        rintro rfl; rw [hcs1] at hd1; simp at hd1
      have hlc : cs.leadingCoeff = c₁ := by
        rw [leadingCoeff, hd1, hcs1]
        simp
      refine ⟨-c₀ / c₁, ?_⟩
      rw [hd1, pow_one, hlc, hcs1, mul_sub, ← C_mul]
      have : -(c₁ * (-c₀ / c₁)) = c₀ := by field_simp [hc₁]
      rw [sub_eq_add_neg, ← C_neg, this]
  obtain ⟨t₀, ht₀⟩ := hcs_pow
  set r_c : K := frobInv (K := K) (p := p) m t₀
  refine ⟨r_c, ?_⟩
  have hlc_c : c.leadingCoeff = cs.leadingCoeff := by
    rw [hc_eq, leadingCoeff_expand (pow_pos (Fact.out : p.Prime).pos m)]
  have hdeg_c : c.natDegree = cs.natDegree * p ^ m := by
    rw [hc_eq, natDegree_expand]
  rw [hlc_c, hdeg_c]
  conv_lhs => rw [hc_eq, ht₀]
  rw [map_mul, expand_C, map_pow, map_sub, expand_X, expand_C,
    mul_comm cs.natDegree (p ^ m), pow_mul, sub_pow_expChar_pow, ← C_pow]
  simp [r_c]

end FunctionalEq

section MainDegree

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [IsAlgClosed K] in
/-- Exact characterization of `LocalEquation (curveBlock 0 b c 0)`. -/
theorem localEquation_zero_diag_iff (b c : K[X]) (x y z u v w : K) :
    LocalEquation (curveBlock 0 b c 0) (x, y, z) (u, v, w) ↔
      b.eval u * b.eval w = b.eval y ∧
      c.eval u * b.eval v * c.eval w = b.eval x * c.eval y * b.eval z ∧
      c.eval v = c.eval x * c.eval z := by
  constructor
  · intro h
    have e1 := entry13 0 b c 0 h
    have e2 := entry22 0 b c 0 h
    have e3 := entry31 0 b c 0 h
    simp only [eval_zero, zero_mul, zero_add] at e1 e2 e3
    exact ⟨e1.symm, by linear_combination e2, e3⟩
  · rintro ⟨h1, h2, h3⟩
    unfold LocalEquation
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock] <;>
      first | linear_combination h1 | linear_combination h2 | linear_combination h3

include p in
/-- **`a = d = 0`: no generically unique output in ANY characteristic `p > 0` (including `p = 2`).** -/
theorem not_generically_unique_of_zero_diag_charP (b c : K[X]) (hb : b ≠ 0) (hc : c ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock 0 b c 0) R (q 0, q 1, q 2)) :
    False := by
  classical
  have hsurj : ∀ {f : K[X]}, 0 < f.natDegree → Function.Surjective f.eval := by
    intro f hf y
    have hdeg : (f - C y).degree ≠ 0 := by
      intro h0
      have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      rw [natDegree_sub_C] at this
      omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f - C y) hdeg
    exact ⟨x, sub_eq_zero.mp (by simpa [IsRoot] using hx)⟩
  have huw_at : ∀ {x y z : K}, UniqueAt (curveBlock 0 b c 0) R (x, y, z) →
      (R (x, y, z)).2.2 = (R (x, y, z)).1 := fun hU ↦
    congrArg Prod.fst ((hU _).mp (localEquation_swap_of_zero b c ((hU _).mpr rfl)))
  by_cases hbd : b.natDegree = 0
  · have hb1 : b = 1 := by
      obtain ⟨pt, hU⟩ := (generically_slice_mid h).exists_point
      obtain ⟨y, hy⟩ := (infinite_of_finite_not hU).nonempty
      have e := entry13 0 b c 0 ((hy _).mpr rfl)
      rw [eq_C_of_natDegree_eq_zero hbd] at e ⊢
      simp only [eval_zero, zero_mul, zero_add, eval_C] at e
      have hb0 : b.coeff 0 ≠ 0 := fun h0 ↦ hb (by rw [eq_C_of_natDegree_eq_zero hbd, h0, C_0])
      rw [mul_left_cancel₀ hb0 (e.symm.trans (mul_one _).symm), C_1]
    subst hb1
    by_cases hcd : c.natDegree = 0
    · obtain ⟨pt, hU⟩ := (generically_slice_mid h).exists_point
      obtain ⟨y, hy⟩ := (infinite_of_finite_not hU).nonempty
      have e := entry22 0 1 c 0 ((hy _).mpr rfl)
      rw [eq_C_of_natDegree_eq_zero hcd] at e
      simp only [eval_zero, eval_one, zero_mul, zero_add, add_zero, one_mul, mul_one, eval_C] at e
      have hc0 : c.coeff 0 ≠ 0 := fun h0 ↦ hc (by rw [eq_C_of_natDegree_eq_zero hcd, h0, C_0])
      have hc1 : c = 1 := by
        rw [eq_C_of_natDegree_eq_zero hcd, mul_left_cancel₀ hc0 (e.trans (mul_one _).symm), C_1]
      subst hc1
      have h0 := (hy (0, 0, 0)).mp (localEquation_antidiag _ _)
      have h1 := (hy (1, 0, 0)).mp (localEquation_antidiag _ _)
      exact zero_ne_one (congrArg Prod.fst (h0.trans h1.symm))
    · have hcpos : 0 < c.natDegree := Nat.pos_of_ne_zero hcd
      obtain ⟨q, hU⟩ := h.exists_point
      set u := (R (q 0, q 1, q 2)).1
      set v := (R (q 0, q 1, q 2)).2.1
      have hloc := (localEquation_zero_diag_iff 1 c (q 0) (q 1) (q 2) u v (R (q 0, q 1, q 2)).2.2).mp
        ((hU _).mpr rfl)
      rw [huw_at hU] at hloc
      have hinf := infinite_inter_ne_zero (Set.infinite_univ.sdiff (Set.finite_singleton u)) hc
      obtain ⟨u', ⟨_, hu'ne⟩, hcu'⟩ := hinf.nonempty
      obtain ⟨w', hw'⟩ := hsurj hcpos (c.eval u * c.eval u / c.eval u')
      dsimp only at hw'
      have hloc' : LocalEquation (curveBlock 0 1 c 0) (q 0, q 1, q 2) (u', v, w') := by
        rw [localEquation_zero_diag_iff]
        refine ⟨by simp, ?_, hloc.2.2⟩
        simp only [eval_one, mul_one, one_mul] at hloc ⊢
        rw [hw', mul_div_cancel₀ _ hcu']
        exact hloc.2.1
      exact hu'ne (congrArg Prod.fst ((hU _).mp hloc'))
  · have hbpos : 0 < b.natDegree := Nat.pos_of_ne_zero hbd
    by_cases hcd : c.natDegree = 0
    · have hc1 : c = 1 := by
        obtain ⟨q, hU⟩ := h.exists_point
        have e := entry31 0 b c 0 ((hU _).mpr rfl)
        rw [eq_C_of_natDegree_eq_zero hcd] at e ⊢
        simp only [eval_zero, zero_mul, zero_add, eval_C] at e
        have hc0 : c.coeff 0 ≠ 0 := fun h0 ↦ hc (by rw [eq_C_of_natDegree_eq_zero hcd, h0, C_0])
        rw [mul_left_cancel₀ hc0 (e.symm.trans (mul_one _).symm), C_1]
      subst hc1
      obtain ⟨q, hU⟩ := h.exists_point
      set u := (R (q 0, q 1, q 2)).1
      set v := (R (q 0, q 1, q 2)).2.1
      have hloc := (localEquation_zero_diag_iff b 1 (q 0) (q 1) (q 2) u v (R (q 0, q 1, q 2)).2.2).mp
        ((hU _).mpr rfl)
      rw [huw_at hU] at hloc
      have hinf := infinite_inter_ne_zero (Set.infinite_univ.sdiff (Set.finite_singleton u)) hb
      obtain ⟨u', ⟨_, hu'ne⟩, hbu'⟩ := hinf.nonempty
      obtain ⟨w', hw'⟩ := hsurj hbpos (b.eval u * b.eval u / b.eval u')
      dsimp only at hw'
      have hloc' : LocalEquation (curveBlock 0 b 1 0) (q 0, q 1, q 2) (u', v, w') := by
        rw [localEquation_zero_diag_iff]
        refine ⟨?_, ?_, by simp⟩
        · rw [hw', mul_div_cancel₀ _ hbu']; exact hloc.1
        · simp only [eval_one, one_mul, mul_one] at hloc ⊢; exact hloc.2.1
      exact hu'ne (congrArg Prod.fst ((hU _).mp hloc'))
    · have hcpos : 0 < c.natDegree := Nat.pos_of_ne_zero hcd
      -- Step A: `c = C c.leadingCoeff * (X - C r_c) ^ c.natDegree`.
      obtain ⟨r_c, hc_form⟩ := eq_pow_linear_of_first_slice (p := p) hcpos
        (fun pt x ↦ (R (x, pt 0, pt 1)).2.1)
        ((generically_slice_first h).mono fun pt hfin ↦ by
          set S := {x : K | UniqueAt (curveBlock 0 b c 0) R (x, pt 0, pt 1)}
          have hS : S.Infinite := infinite_of_finite_not hfin
          obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) 0 b c 0
            ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
            (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
          simp only [inTriple_first] at H
          refine ⟨S, hS, fun x hx ↦ ?_, e, N, D, hD, fun x hx hDx ↦ H x hx hDx⟩
          have e31 := entry31 0 b c 0 ((hx _).mpr rfl)
          simp only [eval_zero, zero_mul, zero_add] at e31
          rw [e31, mul_comm])
      -- Step B: `b = C b.leadingCoeff * (X - C r_c) ^ b.natDegree` with the SAME root `r_c`!
      have hb_form : b = C b.leadingCoeff * (X - C r_c) ^ b.natDegree := by
        obtain ⟨pt, hfin, ⟨hby, hcy⟩, hbz, hcz0, hczpow⟩ :=
          ((generically_slice_first h).and
            (((generically_eval_ne_zero hb 0).and (generically_eval_ne_zero hc 0)).and
              ((generically_eval_ne_zero hb 1).and
                (generically_eval_pow_ne_one hcpos b.natDegree 1)))).exists_point
        set S := {x : K | UniqueAt (curveBlock 0 b c 0) R (x, pt 0, pt 1)}
        have hS : S.Infinite := infinite_of_finite_not hfin
        have hb2_ne : b ^ 2 - C (b.eval (pt 0)) ≠ 0 := by
          intro h0
          have e := congrArg natDegree h0
          rw [natDegree_sub_C, natDegree_pow, natDegree_zero] at e
          omega
        obtain ⟨u₀, -, hS₁⟩ := exists_infinite_fiber hS ((b ^ 2 - C (b.eval (pt 0))).rootSet_finite K)
          (fun x ↦ (R (x, pt 0, pt 1)).1) fun x hx ↦ by
            have hloc := (localEquation_zero_diag_iff b c x (pt 0) (pt 1) _ _ _).mp ((hx _).mpr rfl)
            rw [huw_at hx] at hloc
            exact mem_rootSet.mpr ⟨hb2_ne, by simp [sq, hloc.1]⟩
        set S₁ : Set K := {x | x ∈ S ∧ (R (x, pt 0, pt 1)).1 = u₀}
        set S₁' : Set K := {x | x ∈ S₁ ∧ x ≠ r_c}
        have hS₁' : S₁'.Infinite := (hS₁.sdiff (Set.finite_singleton r_c)).mono fun x hx ↦ hx
        have hXC_ne : X ^ c.natDegree - C (c.eval (pt 1)) ≠ 0 := by
          intro h0
          have e := congrArg natDegree h0
          rw [natDegree_sub_C, natDegree_X_pow, natDegree_zero] at e
          omega
        obtain ⟨lam, hlam_mem, hS₂⟩ := exists_infinite_fiber hS₁'
          ((X ^ c.natDegree - C (c.eval (pt 1))).rootSet_finite K)
          (fun x ↦ ((R (x, pt 0, pt 1)).2.1 - r_c) / (x - r_c)) fun x ⟨⟨hxS, _⟩, hxr⟩ ↦ by
            have hloc := (localEquation_zero_diag_iff b c x (pt 0) (pt 1) _ _ _).mp ((hxS _).mpr rfl)
            have hc_ev : ∀ t : K, c.eval t = c.leadingCoeff * (t - r_c) ^ c.natDegree := fun t ↦ by
              conv_lhs => rw [hc_form]
              simp
            have h3 := hloc.2.2
            rw [hc_ev (R (x, pt 0, pt 1)).2.1, hc_ev x] at h3
            have hlc_c : c.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hc
            have hpow : ((R (x, pt 0, pt 1)).2.1 - r_c) ^ c.natDegree =
                c.eval (pt 1) * (x - r_c) ^ c.natDegree := by
              apply mul_left_cancel₀ hlc_c
              linear_combination h3
            refine mem_rootSet.mpr ⟨hXC_ne, ?_⟩
            simp only [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
              sub_eq_zero, div_pow, hpow]
            exact mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hxr))
        set S₂ : Set K := {x | x ∈ S₁' ∧ ((R (x, pt 0, pt 1)).2.1 - r_c) / (x - r_c) = lam}
        have hlam_pow : lam ^ c.natDegree = c.eval (pt 1) := by
          have hmem := (mem_rootSet.mp hlam_mem).2
          simpa [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using hmem
        have hlam0 : lam ≠ 0 := fun h0 ↦ hcz0 (by rw [← hlam_pow, h0, zero_pow hcpos.ne'])
        have hv_eq : ∀ x ∈ S₂, (R (x, pt 0, pt 1)).2.1 = lam * (x - r_c) + r_c := by
          intro x ⟨⟨_, hxr⟩, hxdiv⟩
          have hxr0 : x - r_c ≠ 0 := sub_ne_zero.mpr hxr
          have := (div_eq_iff hxr0).mp hxdiv
          linear_combination this
        have hcu0 : c.eval u₀ ≠ 0 := by
          intro h0
          have hb_zero : b = 0 := eq_zero_of_infinite_isRoot b (hS₂.mono fun x hx ↦ by
            have hloc := (localEquation_zero_diag_iff b c x (pt 0) (pt 1) _ _ _).mp
              ((hx.1.1.1 _).mpr rfl)
            rw [huw_at hx.1.1.1, hx.1.1.2, h0, zero_mul, zero_mul] at hloc
            have e : b.eval x * (c.eval (pt 0) * b.eval (pt 1)) = 0 := by linear_combination -hloc.2.1
            exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero hcy hbz))
          exact hb hb_zero
        set αb : K := c.eval (pt 0) * b.eval (pt 1) / (c.eval u₀ * c.eval u₀)
        have hb_comp : b.comp (C lam * (X - C r_c) + C r_c) = C αb * b := by
          have hdiff : b.comp (C lam * (X - C r_c) + C r_c) - C αb * b = 0 := by
            refine eq_zero_of_infinite_isRoot _ (hS₂.mono fun x hx ↦ ?_)
            have hloc := (localEquation_zero_diag_iff b c x (pt 0) (pt 1) _ _ _).mp
              ((hx.1.1.1 _).mpr rfl)
            rw [huw_at hx.1.1.1, hx.1.1.2, hv_eq x hx] at hloc
            show (b.comp (C lam * (X - C r_c) + C r_c) - C αb * b).IsRoot x
            simp only [IsRoot, eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X, sub_eq_zero]
            have hc2 : c.eval u₀ * c.eval u₀ ≠ 0 := mul_ne_zero hcu0 hcu0
            have e := hloc.2.1
            unfold αb
            field_simp [hc2]
            linear_combination e
          exact sub_eq_zero.mp hdiff
        set g : K[X] := b.comp (X + C r_c)
        have hg_deg : g.natDegree = b.natDegree := by
          rw [natDegree_comp, natDegree_X_add_C, mul_one]
        have hg_lc : g.leadingCoeff = b.leadingCoeff := by
          have e := coeff_comp_affine_top b 1 r_c
          rw [one_pow, mul_one, C_1, one_mul] at e
          rw [leadingCoeff, hg_deg]
          exact e
        have hg_scale : g.comp (C lam * X) = C αb * g := by
          have hsub : (C lam * (X - C r_c) + C r_c).comp (X + C r_c) = (X + C r_c).comp (C lam * X) := by
            simp only [add_comp, mul_comp, sub_comp, C_comp, X_comp]
            ring
          calc g.comp (C lam * X) = b.comp ((X + C r_c).comp (C lam * X)) := by rw [comp_assoc]
            _ = b.comp ((C lam * (X - C r_c) + C r_c).comp (X + C r_c)) := by rw [hsub]
            _ = (b.comp (C lam * (X - C r_c) + C r_c)).comp (X + C r_c) := by rw [← comp_assoc]
            _ = (C αb * b).comp (X + C r_c) := by rw [hb_comp]
            _ = C αb * g := by rw [mul_comp, C_comp]
        have hg0 : g ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hg_deg; omega
        have hg_eq := eq_C_mul_X_pow_of_scale hg0 hg_scale fun j hj ↦ by
          rw [hg_deg] at hj ⊢
          intro hjeq
          have hd_j : lam ^ (b.natDegree - j) = 1 := by
            have e : lam ^ j * lam ^ (b.natDegree - j) = lam ^ j * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj), mul_one, ← hjeq]
            exact mul_left_cancel₀ (pow_ne_zero j hlam0) e
          apply hczpow (b.natDegree - j) (by omega) (by omega)
          rw [← hlam_pow, ← pow_mul, mul_comm, pow_mul, hd_j, one_pow]
        have hcomp_back : g.comp (X - C r_c) = b := by simp [g, comp_assoc]
        conv_lhs => rw [← hcomp_back, hg_eq, hg_lc, hg_deg]
        simp
      -- Step C: Rescale `(u - r_c, w - r_c)` by `(t, t⁻¹)` for `t ≠ 0, 1` to break uniqueness!
      obtain ⟨pt, hfin⟩ := (generically_slice_mid h).exists_point
      have hS := infinite_inter_ne_zero (infinite_of_finite_not hfin) hb
      obtain ⟨y, hyU, hby⟩ := hS.nonempty
      set u := (R (pt 0, y, pt 1)).1
      set v := (R (pt 0, y, pt 1)).2.1
      have hloc := (localEquation_zero_diag_iff b c (pt 0) y (pt 1) u v (R (pt 0, y, pt 1)).2.2).mp
        ((hyU _).mpr rfl)
      rw [huw_at hyU] at hloc
      have hur : u ≠ r_c := by
        intro heq
        apply hby
        rw [← hloc.1, hb_form, heq]
        simp [zero_pow hbpos.ne']
      obtain ⟨t, _, ht⟩ := (Set.infinite_univ.sdiff (({0, 1} : Set K).toFinite)).nonempty
      have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
      have ht1 : t ≠ 1 := fun h1 ↦ ht (by simp [h1])
      set u' : K := r_c + t * (u - r_c)
      set w' : K := r_c + t⁻¹ * (u - r_c)
      have hprod : (u' - r_c) * (w' - r_c) = (u - r_c) * (u - r_c) := by
        simp only [u', w', add_sub_cancel_left]
        field_simp [ht0]
      have hbu' : b.eval u' * b.eval w' = b.eval u * b.eval u := by
        rw [hb_form]
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
        have : (u' - r_c) ^ b.natDegree * (w' - r_c) ^ b.natDegree =
            (u - r_c) ^ b.natDegree * (u - r_c) ^ b.natDegree := by
          rw [← mul_pow, ← mul_pow, hprod]
        linear_combination b.leadingCoeff * b.leadingCoeff * this
      have hcu' : c.eval u' * c.eval w' = c.eval u * c.eval u := by
        rw [hc_form]
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
        have : (u' - r_c) ^ c.natDegree * (w' - r_c) ^ c.natDegree =
            (u - r_c) ^ c.natDegree * (u - r_c) ^ c.natDegree := by
          rw [← mul_pow, ← mul_pow, hprod]
        linear_combination c.leadingCoeff * c.leadingCoeff * this
      have hloc' : LocalEquation (curveBlock 0 b c 0) (pt 0, y, pt 1) (u', v, w') := by
        rw [localEquation_zero_diag_iff]
        refine ⟨hbu'.trans hloc.1, ?_, hloc.2.2⟩
        linear_combination b.eval v * hcu' + hloc.2.1
      have hu'eq : u' = u := congrArg Prod.fst ((hyU _).mp hloc')
      have : (t - 1) * (u - r_c) = 0 := by
        simp only [u'] at hu'eq
        linear_combination hu'eq
      exact (mul_eq_zero.mp this).elim (sub_ne_zero.mpr ht1) (sub_ne_zero.mpr hur)

/-- **`a ≠ 0`, `d ≠ 0` in char `p`: `c` is Frobenius-linear.** -/
theorem frobenius_linear_of_diag_ne_zero (a b c d : K[X]) (ha : a ≠ 0) (hd : d ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c d) R (q 0, q 1, q 2)) :
    ∃ (m : ℕ) (c₁ c₀ : K), c = C c₁ * X ^ (p ^ m) + C c₀ := by
  by_cases hc0 : c.natDegree = 0
  · exact ⟨0, 0, c.coeff 0, by rw [eq_C_of_natDegree_eq_zero hc0]; simp⟩
  have hcpos : 0 < c.natDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨m, cs, hc_eq, hcsd, hcspos⟩ := exists_expand_separable (p := p) c hcpos
  by_cases hm2 : 2 ≤ cs.natDegree
  · exfalso
    by_cases hdiv : (cs.natDegree : K) ≠ 0
    · -- `¬ (p ∣ deg cs)`: `c(x) c(z) = cs(t₀) (1 - a(x) d(z))` generically, killed by `false_of_generically`.
      refine false_of_generically (a := a) (d := d) hcpos (cs.eval (charPTailRoot cs))
        (((generically_slice_mid h).and
          ((generically_eval_ne_zero ha 0).and (generically_eval_ne_zero hd 1))).mono
            fun pt ⟨hfin, hax, hdz⟩ ↦ ?_)
      set S := {y : K | UniqueAt (curveBlock a b c d) R (pt 0, y, pt 1)}
      have hS : S.Infinite := infinite_of_finite_not hfin
      obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) a b c d
        ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
        (fun y hy ↦ by rw [inTriple_mid]; exact hy) 1
      simp only [inTriple_mid] at H
      have hα : a.eval (pt 0) * d.eval (pt 1) ≠ 0 := mul_ne_zero hax hdz
      obtain ⟨lam, mu, hlam, hcomp⟩ := exists_affine_comp_of_frobenius_rational (p := p)
        hc_eq hcsd hcspos hα (fun y ↦ (R (pt 0, y, pt 1)).2.1) e N D hD
        ((infinite_inter_ne_zero hS hD).mono (s := {y | y ∈ S ∧ D.eval y ≠ 0}) fun y hy ↦
          ⟨hy.2, by simpa using entry31 a b c d ((hy.1 _).mpr rfl), H y hy.1 hy.2⟩)
      exact ((eq_of_comp_charP hm2 hcsd hα hlam hcomp).2.1 hdiv).2
    · -- `p ∣ deg cs`: `(a(x) d(z)) ^ N = 1` generically -> `a, d` constant -> first slice kills it!
      push Not at hdiv
      set Npow : ℕ := cs.natDegree - (cs.derivative.natDegree + 1)
      have hmid_pow : Generically fun pt : Fin 2 → K ↦
          (a.eval (pt 0) * d.eval (pt 1)) ^ Npow = 1 ∧ 0 < Npow :=
        ((generically_slice_mid h).and
          ((generically_eval_ne_zero ha 0).and (generically_eval_ne_zero hd 1))).mono
            fun pt ⟨hfin, hax, hdz⟩ ↦ by
          set S := {y : K | UniqueAt (curveBlock a b c d) R (pt 0, y, pt 1)}
          have hS : S.Infinite := infinite_of_finite_not hfin
          obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) a b c d
            ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
            (fun y hy ↦ by rw [inTriple_mid]; exact hy) 1
          simp only [inTriple_mid] at H
          have hα : a.eval (pt 0) * d.eval (pt 1) ≠ 0 := mul_ne_zero hax hdz
          obtain ⟨lam, mu, hlam, hcomp⟩ := exists_affine_comp_of_frobenius_rational (p := p)
            hc_eq hcsd hcspos hα (fun y ↦ (R (pt 0, y, pt 1)).2.1) e N D hD
            ((infinite_inter_ne_zero hS hD).mono (s := {y | y ∈ S ∧ D.eval y ≠ 0}) fun y hy ↦
              ⟨hy.2, by simpa using entry31 a b c d ((hy.1 _).mpr rfl), H y hy.1 hy.2⟩)
          obtain ⟨hlt, h1⟩ := (eq_of_comp_charP hm2 hcsd hα hlam hcomp).2.2 hdiv
          exact ⟨h1, Nat.sub_pos_of_lt hlt⟩
      obtain ⟨_, -, hNpos⟩ := hmid_pow.exists_point
      -- Prove `a` and `d` are constant from `(a(x) d(z))^Npow = 1` generically.
      have hP0 : (Polynomial.aeval (MvPolynomial.X 0) a *
          Polynomial.aeval (MvPolynomial.X 1) d) ^ Npow - 1 = (0 : MvPolynomial (Fin 2) K) := by
        obtain ⟨G, hG, HG⟩ := hmid_pow
        set P : MvPolynomial (Fin 2) K :=
          (Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 1) d) ^ Npow - 1
        have hev (pt : Fin 2 → K) : MvPolynomial.eval pt P =
            (a.eval (pt 0) * d.eval (pt 1)) ^ Npow - 1 := by
          simp [P, TGL2BirCurveClass.eval_aeval_X]
        have hPG : P * G = 0 := MvPolynomial.funext fun pt ↦ by
          rw [map_mul, map_zero, hev]
          by_cases hg : MvPolynomial.eval pt G = 0
          · rw [hg, mul_zero]
          · rw [(HG pt hg).1, sub_self, zero_mul]
        exact (mul_eq_zero.mp hPG).resolve_right hG
      have hall : ∀ x z : K, (a.eval x * d.eval z) ^ Npow = 1 := fun x z ↦ by
        have e := congrArg (MvPolynomial.eval ![x, z]) hP0
        simp [TGL2BirCurveClass.eval_aeval_X, sub_eq_zero] at e
        exact e
      have ha_const : a.natDegree = 0 := by
        obtain ⟨z₀, hz₀⟩ := (infinite_inter_ne_zero Set.infinite_univ hd).nonempty
        have hpoly : (a * C (d.eval z₀)) ^ Npow - 1 = 0 :=
          Polynomial.funext fun x ↦ by simp [hall x z₀]
        have hdeg := congrArg natDegree hpoly
        rw [show (1 : K[X]) = C 1 from C_1.symm, natDegree_sub_C, natDegree_pow,
          natDegree_mul_C hz₀.2, natDegree_zero] at hdeg
        exact (Nat.mul_eq_zero.mp hdeg).resolve_left hNpos.ne'
      have hd_const : d.natDegree = 0 := by
        obtain ⟨x₀, hx₀⟩ := (infinite_inter_ne_zero Set.infinite_univ ha).nonempty
        have hpoly : (C (a.eval x₀) * d) ^ Npow - 1 = 0 :=
          Polynomial.funext fun z ↦ by simp [hall x₀ z]
        have hdeg := congrArg natDegree hpoly
        rw [show (1 : K[X]) = C 1 from C_1.symm, natDegree_sub_C, natDegree_pow,
          natDegree_C_mul hx₀.2, natDegree_zero] at hdeg
        exact (Nat.mul_eq_zero.mp hdeg).resolve_left hNpos.ne'
      -- Now switch to the FIRST slice: `c(v(x)) = c(z) * c(x) + (a₀ * d₀ * c(y))`!
      obtain ⟨pt, hfin, hcz0, hczpow⟩ :=
        ((generically_slice_first h).and
          (generically_eval_pow_ne_one hcpos Npow 1)).exists_point
      set S := {x : K | UniqueAt (curveBlock a b c d) R (x, pt 0, pt 1)}
      have hS : S.Infinite := infinite_of_finite_not hfin
      obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) a b c d
        ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
        (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
      simp only [inTriple_first] at H
      obtain ⟨lam, mu, hlam, hcomp⟩ := exists_affine_comp_of_frobenius_rational (p := p)
        hc_eq hcsd hcspos hcz0 (fun x ↦ (R (x, pt 0, pt 1)).2.1) e N D hD
        (β := a.coeff 0 * d.coeff 0 * c.eval (pt 0))
        ((infinite_inter_ne_zero hS hD).mono fun x hx ↦ by
          refine ⟨hx.2, ?_, H x hx.1 hx.2⟩
          have e31 := entry31 a b c d ((hx.1 _).mpr rfl)
          rw [eq_C_of_natDegree_eq_zero ha_const, eq_C_of_natDegree_eq_zero hd_const] at e31
          simp only [eval_C] at e31
          rw [e31]
          ring)
      obtain ⟨_, h1⟩ := (eq_of_comp_charP hm2 hcsd hcz0 hlam hcomp).2.2 hdiv
      exact hczpow Npow hNpos le_rfl h1
  · have hcs1 : cs.natDegree ≤ 1 := by omega
    obtain ⟨c₁, c₀, hcs_eq⟩ := exists_eq_X_add_C_of_natDegree_le_one hcs1
    refine ⟨m, c₁, c₀, ?_⟩
    rw [hc_eq, hcs_eq, map_add, map_mul, expand_C, expand_C, expand_X]

/-- Helper for the two one-zero-diagonal cases (`a = 0, d ≠ 0` and `d = 0, a ≠ 0`) in char `p`. -/
lemma false_of_one_zero_diag_charP {c cs : K[X]} {m : ℕ} (hc_eq : c = expand K (p ^ m) cs)
    (hcsd : cs.derivative ≠ 0) (hm2 : 2 ≤ cs.natDegree)
    -- First-slice data: `c(v(x)) = c(z) c(x)` with Frobenius-rational `v`
    (hfirst : Generically fun pt : Fin 2 → K ↦
      ∃ (S : Set K), S.Infinite ∧
        (∀ x ∈ S, ∃ v : K, c.eval v = c.eval (pt 1) * c.eval x) ∧
        ∃ (v : K → K) (e : ℕ) (N D : K[X]), D ≠ 0 ∧
          (∀ x ∈ S, c.eval (v x) = c.eval (pt 1) * c.eval x) ∧
          (∀ x ∈ S, D.eval x ≠ 0 → (v x) ^ (p ^ e) * D.eval x = N.eval x))
    -- Middle-slice data: `c(v(y))` constant, `e(v(y)) c(w(y)) = A c(y) + B` (`A, B ≠ 0`)
    (hmid : ∃ (S : Set K) (v w : K → K) (κ : K) (ef : K → K) (A B : K) (e : ℕ) (N D : K[X]),
      S.Infinite ∧ A ≠ 0 ∧ B ≠ 0 ∧ D ≠ 0 ∧
      (∀ y ∈ S, c.eval (v y) = κ) ∧
      (∀ y ∈ S, ef (v y) * c.eval (w y) = A * c.eval y + B) ∧
      (∀ y ∈ S, D.eval y ≠ 0 → (w y) ^ (p ^ e) * D.eval y = N.eval y)) :
    False := by
  have hcspos : 0 < cs.natDegree := by omega
  have hcpos : 0 < c.natDegree := by
    rw [hc_eq, natDegree_expand]
    exact Nat.mul_pos hcspos (pow_pos (Fact.out : p.Prime).pos m)
  -- Step 1: First slice rules out `p ∣ deg cs` and forces `cs(charPTailRoot cs) = 0`.
  have ⟨hndvd, ht0⟩ : (cs.natDegree : K) ≠ 0 ∧ cs.eval (charPTailRoot cs) = 0 := by
    obtain ⟨pt, ⟨S, hS, -, v, e, N, D, hD, hcv, hvy⟩, hz0, hzpow⟩ :=
      (hfirst.and (generically_eval_pow_ne_one hcpos cs.natDegree 1)).exists_point
    obtain ⟨lam, mu, hlam, hcomp⟩ := exists_affine_comp_of_frobenius_rational (p := p)
      hc_eq hcsd hcspos hz0 v e N D hD
      ((infinite_inter_ne_zero hS hD).mono (s := {x | x ∈ S ∧ D.eval x ≠ 0}) fun x hx ↦
        ⟨hx.2, by rw [hcv x hx.1, add_zero], hvy x hx.1 hx.2⟩)
    obtain ⟨-, hnd, hd⟩ := eq_of_comp_charP hm2 hcsd hz0 hlam hcomp
    by_cases hd0 : (cs.natDegree : K) = 0
    · obtain ⟨hlt, h1⟩ := hd hd0
      exact (hzpow _ (by omega) (by omega) h1).elim
    · obtain ⟨-, hβ⟩ := hnd hd0
      have h1 : c.eval (pt 1) ≠ 1 := by
        have := hzpow 1 le_rfl (by omega)
        simpa using this
      exact ⟨hd0, (mul_eq_zero.mp hβ.symm).resolve_right (sub_ne_zero.mpr (Ne.symm h1))⟩
  -- Step 2: Middle slice forces `B / ef(v₀) = cs(charPTailRoot cs) * (1 - A / ef(v₀)) = 0`, contradiction!
  obtain ⟨S, v, w, κ, ef, A, B, e, N, D, hS, hA, hB, hD, hv, heq, hw⟩ := hmid
  have hcκ : c - C κ ≠ 0 := by
    intro h0
    have e' := congrArg natDegree h0
    rw [natDegree_sub_C, natDegree_zero] at e'
    omega
  obtain ⟨v₀, -, hv₀⟩ := exists_infinite_fiber hS ((c - C κ).rootSet_finite K) v fun y hy ↦
    mem_rootSet.mpr ⟨hcκ, by simp [hv y hy]⟩
  by_cases hev : ef v₀ = 0
  · have hQ : C A * c + C B = 0 := eq_zero_of_infinite_isRoot _ (hv₀.mono fun y hy ↦ by
      have e' := heq y hy.1
      rw [hy.2, hev, zero_mul] at e'
      simp [IsRoot, ← e'])
    have hcoeff := congrArg (fun q : K[X] ↦ q.coeff c.natDegree) hQ
    simp only [coeff_add, coeff_C_mul, coeff_C_of_ne_zero hcpos.ne', coeff_zero, add_zero] at hcoeff
    exact mul_ne_zero hA (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hcpos)) hcoeff
  · obtain ⟨lam, mu, hlam, hcomp⟩ := exists_affine_comp_of_frobenius_rational (p := p)
      hc_eq hcsd hcspos (div_ne_zero hA hev) w e N D hD (β := B / ef v₀)
      ((infinite_inter_ne_zero hv₀ hD).mono fun y hy ↦ by
        refine ⟨hy.2, ?_, hw y hy.1.1 hy.2⟩
        have e' := heq y hy.1.1
        rw [hy.1.2] at e'
        field_simp [hev]
        linear_combination e')
    have hβ := ((eq_of_comp_charP hm2 hcsd (div_ne_zero hA hev) hlam hcomp).2.1 hndvd).2
    rw [ht0, zero_mul] at hβ
    exact div_ne_zero hB hev hβ

/-- **`a = 0`, `d ≠ 0` in char `p`: `c` is Frobenius-linear.** -/
theorem frobenius_linear_of_upperLeft_zero (b c d : K[X]) (hb : b ≠ 0) (hd : d ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock 0 b c d) R (q 0, q 1, q 2)) :
    ∃ (m : ℕ) (c₁ c₀ : K), c = C c₁ * X ^ (p ^ m) + C c₀ := by
  by_cases hc0 : c.natDegree = 0
  · exact ⟨0, 0, c.coeff 0, by rw [eq_C_of_natDegree_eq_zero hc0]; simp⟩
  have hcpos : 0 < c.natDegree := Nat.pos_of_ne_zero hc0
  have hc_ne : c ≠ 0 := ne_zero_of_natDegree_gt hcpos
  obtain ⟨m, cs, hc_eq, hcsd, hcspos⟩ := exists_expand_separable (p := p) c hcpos
  by_cases hm2 : 2 ≤ cs.natDegree
  · exfalso
    refine false_of_one_zero_diag_charP hc_eq hcsd hm2 ?_ ?_
    · exact (generically_slice_first h).mono fun pt hfin ↦ by
        set S := {x : K | UniqueAt (curveBlock 0 b c d) R (x, pt 0, pt 1)}
        have hS : S.Infinite := infinite_of_finite_not hfin
        obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) 0 b c d
          ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
          (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
        simp only [inTriple_first] at H
        have hcv : ∀ x ∈ S, c.eval (R (x, pt 0, pt 1)).2.1 = c.eval (pt 1) * c.eval x := by
          intro x hx
          have e31 := entry31 0 b c d ((hx _).mpr rfl)
          simp only [eval_zero, zero_mul, zero_add] at e31
          rw [e31, mul_comm]
        exact ⟨S, hS, fun x hx ↦ ⟨_, hcv x hx⟩, fun x ↦ (R (x, pt 0, pt 1)).2.1,
          e, N, D, hD, hcv, fun x hx hDx ↦ H x hx hDx⟩
    · obtain ⟨pt, hfin, ⟨hz, hx⟩, hz', hx'⟩ := ((generically_slice_mid h).and
        (((generically_eval_ne_zero hd 1).and (generically_eval_ne_zero hb 0)).and
          ((generically_eval_ne_zero hc_ne 1).and (generically_eval_ne_zero hd 0)))).exists_point
      set S := {y : K | UniqueAt (curveBlock 0 b c d) R (pt 0, y, pt 1)}
      have hS : S.Infinite := infinite_of_finite_not hfin
      obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) 0 b c d
        ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
        (fun y hy ↦ by rw [inTriple_mid]; exact hy) 2
      simp only [inTriple_mid] at H
      refine ⟨S, fun y ↦ (R (pt 0, y, pt 1)).2.1, fun y ↦ (R (pt 0, y, pt 1)).2.2,
        c.eval (pt 0) * c.eval (pt 1), d.eval, d.eval (pt 1) * b.eval (pt 0),
        c.eval (pt 1) * d.eval (pt 0), e, N, D, hS, mul_ne_zero hz hx, mul_ne_zero hz' hx', hD,
        fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy hDy ↦ H y hy hDy⟩
      · have e31 := entry31 0 b c d ((hy _).mpr rfl); simpa using e31
      · have e32 := entry32 0 b c d ((hy _).mpr rfl); simp only at e32; rw [e32]; ring
  · have hcs1 : cs.natDegree ≤ 1 := by omega
    obtain ⟨c₁, c₀, hcs_eq⟩ := exists_eq_X_add_C_of_natDegree_le_one hcs1
    exact ⟨m, c₁, c₀, by rw [hc_eq, hcs_eq, map_add, map_mul, expand_C, expand_C, expand_X]⟩

/-- **`d = 0`, `a ≠ 0` in char `p`: `c` is Frobenius-linear.** -/
theorem frobenius_linear_of_lowerRight_zero (a b c : K[X]) (ha : a ≠ 0) (hb : b ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c 0) R (q 0, q 1, q 2)) :
    ∃ (m : ℕ) (c₁ c₀ : K), c = C c₁ * X ^ (p ^ m) + C c₀ := by
  by_cases hc0 : c.natDegree = 0
  · exact ⟨0, 0, c.coeff 0, by rw [eq_C_of_natDegree_eq_zero hc0]; simp⟩
  have hcpos : 0 < c.natDegree := Nat.pos_of_ne_zero hc0
  have hc_ne : c ≠ 0 := ne_zero_of_natDegree_gt hcpos
  obtain ⟨m, cs, hc_eq, hcsd, hcspos⟩ := exists_expand_separable (p := p) c hcpos
  by_cases hm2 : 2 ≤ cs.natDegree
  · exfalso
    refine false_of_one_zero_diag_charP hc_eq hcsd hm2 ?_ ?_
    · exact (generically_slice_first h).mono fun pt hfin ↦ by
        set S := {x : K | UniqueAt (curveBlock a b c 0) R (x, pt 0, pt 1)}
        have hS : S.Infinite := infinite_of_finite_not hfin
        obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) a b c 0
          ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
          (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
        simp only [inTriple_first] at H
        have hcv : ∀ x ∈ S, c.eval (R (x, pt 0, pt 1)).2.1 = c.eval (pt 1) * c.eval x := by
          intro x hx
          have e31 := entry31 a b c 0 ((hx _).mpr rfl)
          simp only [eval_zero, mul_zero, zero_mul, zero_add] at e31
          rw [e31, mul_comm]
        exact ⟨S, hS, fun x hx ↦ ⟨_, hcv x hx⟩, fun x ↦ (R (x, pt 0, pt 1)).2.1,
          e, N, D, hD, hcv, fun x hx hDx ↦ H x hx hDx⟩
    · obtain ⟨pt, hfin, ⟨hz, hx⟩, hz', hx'⟩ := ((generically_slice_mid h).and
        (((generically_eval_ne_zero hb 1).and (generically_eval_ne_zero ha 0)).and
          ((generically_eval_ne_zero ha 1).and (generically_eval_ne_zero hc_ne 0)))).exists_point
      set S := {y : K | UniqueAt (curveBlock a b c 0) R (pt 0, y, pt 1)}
      have hS : S.Infinite := infinite_of_finite_not hfin
      obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_output (p := p) a b c 0
        ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
        (fun y hy ↦ by rw [inTriple_mid]; exact hy) 0
      simp only [inTriple_mid] at H
      refine ⟨S, fun y ↦ (R (pt 0, y, pt 1)).2.1, fun y ↦ (R (pt 0, y, pt 1)).1,
        c.eval (pt 0) * c.eval (pt 1), a.eval, b.eval (pt 1) * a.eval (pt 0),
        a.eval (pt 1) * c.eval (pt 0), e, N, D, hS, mul_ne_zero hz hx, mul_ne_zero hz' hx', hD,
        fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy hDy ↦ H y hy hDy⟩
      · have e31 := entry31 a b c 0 ((hy _).mpr rfl); simpa using e31
      · have e21 := entry21 a b c 0 ((hy _).mpr rfl); simp only at e21; rw [mul_comm, e21]; ring
  · have hcs1 : cs.natDegree ≤ 1 := by omega
    obtain ⟨c₁, c₀, hcs_eq⟩ := exists_eq_X_add_C_of_natDegree_le_one hcs1
    exact ⟨m, c₁, c₀, by rw [hc_eq, hcs_eq, map_add, map_mul, expand_C, expand_C, expand_X]⟩

/-- **Generic forward uniqueness in char `p` forces `c` to be Frobenius-linear.** -/
theorem frobenius_linear_lowerLeft_of_generic (a b c d : K[X]) (hdet : a * d - b * c ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c d) R (q 0, q 1, q 2)) :
    ∃ (m : ℕ) (c₁ c₀ : K), c = C c₁ * X ^ (p ^ m) + C c₀ := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    by_cases hd : d = 0
    · subst hd
      have hc : c ≠ 0 := by rintro rfl; simp at hdet
      exact (not_generically_unique_of_zero_diag_charP (p := p) b c hb hc R h).elim
    · exact frobenius_linear_of_upperLeft_zero b c d hb hd R h
  · by_cases hd : d = 0
    · subst hd
      have hb : b ≠ 0 := by rintro rfl; simp at hdet
      exact frobenius_linear_of_lowerRight_zero a b c ha hb R h
    · exact frobenius_linear_of_diag_ne_zero a b c d ha hd R h

/-- **Generic reverse uniqueness in char `p` forces `b` to be Frobenius-linear.** -/
theorem frobenius_linear_upperRight_of_generic (a b c d : K[X]) (hdet : a * d - b * c ≠ 0)
    (R' : Triple K → Triple K)
    (h' : Generically fun q : Fin 3 → K ↦ ∀ q₀,
      LocalEquation (curveBlock a b c d) q₀ (q 0, q 1, q 2) ↔ q₀ = R' (q 0, q 1, q 2)) :
    ∃ (n : ℕ) (b₁ b₀ : K), b = C b₁ * X ^ (p ^ n) + C b₀ := by
  refine frobenius_linear_lowerLeft_of_generic a c b d (by rw [mul_comm c b]; exact hdet) R'
    (h'.mono fun q hq q₀ ↦ ?_)
  rw [← transpose_curveBlock, TGL2BirCurve.localEquation_transpose]
  exact hq q₀

/-- A polynomial `f : K[X]` whose evaluation is injective on an infinite set `T ⊆ K` of outputs
`{v | ∀ v', f.eval v' = f.eval v → v' = v}` must be Frobenius-linear over algebraically closed `K`. -/
theorem frobenius_linear_of_infinite_unique_fiber {f : K[X]}
    (hT : {v : K | ∀ v' : K, f.eval v' = f.eval v → v' = v}.Infinite) :
    ∃ (m : ℕ) (f₁ f₀ : K), f = C f₁ * X ^ (p ^ m) + C f₀ := by
  by_cases hf0 : f.natDegree = 0
  · exact ⟨0, 0, f.coeff 0, by rw [eq_C_of_natDegree_eq_zero hf0]; simp⟩
  have hfpos : 0 < f.natDegree := Nat.pos_of_ne_zero hf0
  obtain ⟨m, fs, hf_eq, hfsd, hfspos⟩ := exists_expand_separable (p := p) f hfpos
  by_cases hm2 : 2 ≤ fs.natDegree
  · exfalso
    -- Avoid the finite set of critical points `{v | fs'.eval (v^(p^m)) = 0}`.
    have hcrit_ne : expand K (p ^ m) fs.derivative ≠ 0 :=
      (expand_ne_zero (pow_pos (Fact.out : p.Prime).pos m)).mpr hfsd
    obtain ⟨v, hv_uniq, hv_ncrit⟩ := (infinite_inter_ne_zero hT hcrit_ne).nonempty
    set r : K := v ^ (p ^ m)
    have hderiv_r : fs.derivative.eval r ≠ 0 := by
      simpa [expand_eval, r] using hv_ncrit
    set Q : K[X] := fs - C (fs.eval r)
    have hQr : Q.IsRoot r := by simp [Q, IsRoot]
    obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hQr
    have hQ_deg : Q.natDegree = fs.natDegree := natDegree_sub_C
    have hQ₁_ne : Q₁ ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ₁
      have := congrArg natDegree hQ₁
      rw [hQ_deg, natDegree_zero] at this
      omega
    have hQ₁_deg : Q₁.natDegree = fs.natDegree - 1 := by
      have e := congrArg natDegree hQ₁
      rw [hQ_deg, natDegree_mul (X_sub_C_ne_zero r) hQ₁_ne, natDegree_X_sub_C] at e
      omega
    have hQ₁_d0 : Q₁.degree ≠ 0 := by
      intro h0
      have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨r', hr'⟩ := IsAlgClosed.exists_root Q₁ hQ₁_d0
    have hr'_ne : r' ≠ r := by
      intro heq
      subst heq
      have hQd : Q.derivative = Q₁ + (X - C r) * Q₁.derivative := by
        rw [hQ₁, derivative_mul, derivative_X_sub_C, one_mul]
      have ev := congrArg (eval r) hQd
      simp only [Q, derivative_sub, derivative_C, sub_zero, eval_add, eval_mul, eval_sub,
        eval_X, eval_C, sub_self, zero_mul, add_zero, hr'.eq_zero] at ev
      exact hderiv_r ev
    set v' : K := frobInv (K := K) (p := p) m r'
    have hfv' : f.eval v' = f.eval v := by
      rw [hf_eq, expand_eval, expand_eval, frobInv_pow]
      have hQr' : Q.eval r' = 0 := by
        rw [hQ₁, eval_mul, hr'.eq_zero, mul_zero]
      simpa [Q, r, sub_eq_zero] using hQr'
    have hv'eq : v' = v := hv_uniq v' hfv'
    apply hr'_ne
    have := congrArg (fun t : K ↦ t ^ (p ^ m)) hv'eq
    simpa [v', r] using this
  · have hfs1 : fs.natDegree ≤ 1 := by omega
    obtain ⟨f₁, f₀, hfs_eq⟩ := exists_eq_X_add_C_of_natDegree_le_one hfs1
    exact ⟨m, f₁, f₀, by rw [hf_eq, hfs_eq, map_add, map_mul, expand_C, expand_C, expand_X]⟩

/-- **`[[a, 1], [1, 0]]` in char `p`: generic uniqueness forces `a` to be Frobenius-linear.** -/
theorem frobenius_linear_hirota_upper_of_generic (a : K[X]) (ha : 0 < a.natDegree)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a 1 1 0) R (q 0, q 1, q 2)) :
    ∃ (m : ℕ) (a₁ a₀ : K), a = C a₁ * X ^ (p ^ m) + C a₀ := by
  obtain ⟨pt, hfin⟩ := (generically_slice_first h).exists_point
  set S := {x : K | UniqueAt (curveBlock a 1 1 0) R (x, pt 0, pt 1)}
  have hS : S.Infinite := infinite_of_finite_not hfin
  refine frobenius_linear_of_infinite_unique_fiber (p := p) (f := a) ?_
  -- Every middle output `v(x)` for `x ∈ S` has unique `a`-fiber, and `{v(x) | x ∈ S}` is infinite!
  have hsub : (fun x ↦ (R (x, pt 0, pt 1)).2.1) '' S ⊆
      {v : K | ∀ v' : K, a.eval v' = a.eval v → v' = v} := by
    rintro _ ⟨x, hx, rfl⟩ v' hv'
    dsimp only at hv'
    set u := (R (x, pt 0, pt 1)).1
    set v := (R (x, pt 0, pt 1)).2.1
    set w := (R (x, pt 0, pt 1)).2.2
    have hblk : curveBlock a 1 1 0 v' = curveBlock a 1 1 0 v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [curveBlock, hv', v]
    have hloc' : LocalEquation (curveBlock a 1 1 0) (x, pt 0, pt 1) (u, v', w) := by
      have hloc := (hx _).mpr rfl
      unfold LocalEquation at hloc ⊢
      rwa [hblk]
    exact congrArg (fun t : Triple K ↦ t.2.1) ((hx _).mp hloc')
  refine Set.Infinite.mono hsub ?_
  -- If the image were finite, then `a(v(x)) = a(x) + a(pt 1)` would take finitely many values!
  by_contra hfin_im
  rw [Set.not_infinite] at hfin_im
  obtain ⟨v₀, -, hfib⟩ := exists_infinite_fiber hS hfin_im (fun x ↦ (R (x, pt 0, pt 1)).2.1)
    (fun x hx ↦ ⟨x, hx, rfl⟩)
  have hpoly : a - C (a.eval v₀ - a.eval (pt 1)) = 0 :=
    eq_zero_of_infinite_isRoot _ (hfib.mono fun x hx ↦ by
      have e := entry21 a 1 1 0 ((hx.1 _).mpr rfl)
      simp only [eval_one, one_mul, mul_one] at e
      rw [hx.2] at e
      show (a - C (a.eval v₀ - a.eval (pt 1))).IsRoot x
      simp only [IsRoot, eval_sub, eval_C]
      linear_combination -e)
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_sub_C, natDegree_zero] at hdeg
  omega

/-- **`[[0, 1], [1, d]]` in char `p`: generic uniqueness forces `d` to be Frobenius-linear.** -/
theorem frobenius_linear_hirota_lower_of_generic (d : K[X]) (hd : 0 < d.natDegree)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock 0 1 1 d) R (q 0, q 1, q 2)) :
    ∃ (m : ℕ) (d₁ d₀ : K), d = C d₁ * X ^ (p ^ m) + C d₀ := by
  obtain ⟨pt, hfin⟩ := (generically_slice_first h).exists_point
  set S := {x : K | UniqueAt (curveBlock 0 1 1 d) R (x, pt 0, pt 1)}
  have hS : S.Infinite := infinite_of_finite_not hfin
  refine frobenius_linear_of_infinite_unique_fiber (p := p) (f := d) ?_
  have hsub : (fun x ↦ (R (x, pt 0, pt 1)).2.1) '' S ⊆
      {v : K | ∀ v' : K, d.eval v' = d.eval v → v' = v} := by
    rintro _ ⟨x, hx, rfl⟩ v' hv'
    dsimp only at hv'
    set u := (R (x, pt 0, pt 1)).1
    set v := (R (x, pt 0, pt 1)).2.1
    set w := (R (x, pt 0, pt 1)).2.2
    have hblk : curveBlock 0 1 1 d v' = curveBlock 0 1 1 d v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [curveBlock, hv', v]
    have hloc' : LocalEquation (curveBlock 0 1 1 d) (x, pt 0, pt 1) (u, v', w) := by
      have hloc := (hx _).mpr rfl
      unfold LocalEquation at hloc ⊢
      rwa [hblk]
    exact congrArg (fun t : Triple K ↦ t.2.1) ((hx _).mp hloc')
  refine Set.Infinite.mono hsub ?_
  by_contra hfin_im
  rw [Set.not_infinite] at hfin_im
  obtain ⟨v₀, -, hfib⟩ := exists_infinite_fiber hS hfin_im (fun x ↦ (R (x, pt 0, pt 1)).2.1)
    (fun x hx ↦ ⟨x, hx, rfl⟩)
  have hpoly : d - C (d.eval v₀ - d.eval (pt 1)) = 0 :=
    eq_zero_of_infinite_isRoot _ (hfib.mono fun x hx ↦ by
      have e := entry32 0 1 1 d ((hx.1 _).mpr rfl)
      simp only [eval_one, one_mul, mul_one] at e
      rw [hx.2] at e
      show (d - C (d.eval v₀ - d.eval (pt 1))).IsRoot x
      simp only [IsRoot, eval_sub, eval_C]
      linear_combination -e)
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_sub_C, natDegree_zero] at hdeg
  omega

/-- **Frobenius-linear form of off-diagonal entries under the hypotheses of `BirationalClaim K 1`.** -/
theorem birationalClaim_hyp_frobenius_linear
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)) (hA : A.det ≠ 0)
    (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x))
    (hinv : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x)) :
    (∃ (m : ℕ) (c₁ c₀ : K), A 1 0 = MvPolynomial.C c₁ * MvPolynomial.X 0 ^ (p ^ m) + MvPolynomial.C c₀) ∧
    (∃ (n : ℕ) (b₁ b₀ : K), A 0 1 = MvPolynomial.C b₁ * MvPolynomial.X 0 ^ (p ^ n) + MvPolynomial.C b₀) := by
  set a := toPoly (A 0 0)
  set b := toPoly (A 0 1)
  set c := toPoly (A 1 0)
  set d := toPoly (A 1 1)
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    apply hA
    apply toPoly_injective
    rw [Matrix.det_fin_two]
    simp only [toPoly, map_sub, map_mul, map_zero]
    exact h0
  have hf : Function.Injective (Prod.fst : Fin 3 × Fin 1 → Fin 3) := fun _ _ h ↦
    Prod.ext h (Subsingleton.elim _ _)
  have hU : Generically fun q : Fin 3 → K ↦
      UniqueAt (curveBlock a b c d) (fun q ↦ unlbl (R (mapTriple lbl q))) (q 0, q 1, q 2) :=
    (TGL2BirCurveGeneric.generically_comp_injective _ hf hloc).mono fun x hx q' ↦ by
      rw [tripleOf_comp_fst] at hx
      show _ ↔ q' = unlbl (R (mapTriple lbl (x 0, x 1, x 2)))
      rw [← localEquation_lbl, hx]
      exact ⟨fun e ↦ by rw [← e]; rfl, fun e ↦ by rw [e, mapTriple_lbl_unlbl]⟩
  have hU' : Generically fun q : Fin 3 → K ↦ ∀ q₀,
      LocalEquation (curveBlock a b c d) q₀ (q 0, q 1, q 2) ↔
        q₀ = unlbl (R' (mapTriple lbl (q 0, q 1, q 2))) :=
    (TGL2BirCurveGeneric.generically_comp_injective _ hf hinv).mono fun x hx q₀ ↦ by
      rw [tripleOf_comp_fst] at hx
      rw [← localEquation_lbl, hx]
      exact ⟨fun e ↦ by rw [← e]; rfl, fun e ↦ by rw [e, mapTriple_lbl_unlbl]⟩
  obtain ⟨m, c₁, c₀, hc⟩ := frobenius_linear_lowerLeft_of_generic (p := p) a b c d hdet
    (fun q ↦ unlbl (R (mapTriple lbl q))) hU
  obtain ⟨n, b₁, b₀, hb⟩ := frobenius_linear_upperRight_of_generic (p := p) a b c d hdet
    (fun q ↦ unlbl (R' (mapTriple lbl q))) hU'
  refine ⟨⟨m, c₁, c₀, toPoly_injective ?_⟩, ⟨n, b₁, b₀, toPoly_injective ?_⟩⟩
  · simpa [toPoly, c] using hc
  · simpa [toPoly, b] using hb

end MainDegree

end IntegrableSystems.Simplex.OP3CharP
