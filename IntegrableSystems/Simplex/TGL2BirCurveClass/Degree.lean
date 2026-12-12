module

public import IntegrableSystems.Simplex.TGL2BirCurveClass.LocalSystem
public import IntegrableSystems.Simplex.TGL2BirCurve.Curves

/-!
# Birational curve families: the off-diagonal entries have degree at most one

Let `K` be an algebraically closed field of characteristic zero and
`A(t) = [[a(t), b(t)], [c(t), d(t)]]` (`curveBlock a b c d`) a polynomial family on the affine
line with `det A = a d - b c ≠ 0`. The hypotheses are generic uniqueness, exactly as in
`TGL2Birational.BirationalClaim K 1`: for generic input `(x, y, z) ∈ K³` the local equation has
exactly one output `R (x, y, z)` (`UniqueAt`), and for the reverse statement, for generic
output exactly one input.

* `natDegree_lowerLeft_le_one_of_generic`: generic forward uniqueness gives `deg c ≤ 1`.
* `natDegree_upperRight_le_one_of_generic`: generic reverse uniqueness gives `deg b ≤ 1`.

No rationality hypothesis is used: rationality of the local map along slices comes from
`exists_rational_output` (`LocalSystem.lean`, `UniqueRational.lean`). The proof splits by the
diagonal entries.

* `a ≠ 0`, `d ≠ 0` (`natDegree_lowerLeft_le_one_of_diag_ne_zero`): entry `(3,1)`,
  `c(v) = a(x) d(z) c(y) + c(x) c(z)`, through
  `TGL2BirCurveGeneric.Classification.natDegree_lowerLeft_le_one`.
* `a = 0`, `d ≠ 0` (`natDegree_lowerLeft_le_one_of_upperLeft_zero`): entry `(3,1)` becomes
  `c(v) = c(x) c(z)`. Along the first slice it is `c ∘ V = c(z) c`, which forces
  `c(t₀) = 0` at the point `t₀ = tailRoot c` when `deg c ≥ 2` (`tailRoot_eq_zero`). Along the
  middle slice `v` takes one value `v₀` infinitely often, and entry `(3,2)`,
  `d(v) c(w) = d(z) c(y) b(x) + c(z) d(x)`, becomes `c ∘ W = α c + β` with
  `β = c(z) d(x) / d(v₀) ≠ 0`, while `eq_of_comp` forces `β = c(t₀) (1 - α) = 0`
  (`false_of_tail_zero`).
* `d = 0`, `a ≠ 0` (`natDegree_lowerLeft_le_one_of_lowerRight_zero`): the same with entry
  `(2,1)`, `c(u) a(v) = b(z) c(y) a(x) + a(z) c(x)`.
* `a = d = 0` (`not_generically_unique_of_zero_diag`): no output is generically unique. The
  local equation is symmetric under `u ↔ w`, so the unique output has `u = w`; entries `(1,3)`
  and `(2,2)` give `b(u)² = b(y)` and `c(u)² b(v) = b(x) c(y) b(z)` along the middle slice,
  which force `b = 1` and then `c = 1` (`eq_one_of_sq`); the constant family `[[0, 1], [1, 0]]`
  has every output as a solution.

So in a birational polynomial curve family over an algebraically closed field of
characteristic zero both `b` and `c` are constant or of degree one; in particular `c` or `b`
is a coordinate of the curve unless both are constant.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveClass

open Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)

variable {K : Type*} [Field K]

section Entries

variable (a b c d : K[X]) {q q' : Triple K} (h : LocalEquation (curveBlock a b c d) q q')
include h

/-- Entry `(3,1)`: `c(v) = a(x) d(z) c(y) + c(x) c(z)`. -/
theorem entry31 : c.eval q'.2.1 =
    a.eval q.1 * d.eval q.2.2 * c.eval q.2.1 + c.eval q.1 * c.eval q.2.2 := by
  simpa [curveBlock] using entry_three_one (curveBlock a b c d) h

/-- Entry `(1,3)`: `b(y) = a(u) d(w) b(v) + b(u) b(w)`. -/
theorem entry13 : b.eval q.2.1 =
    a.eval q'.1 * d.eval q'.2.2 * b.eval q'.2.1 + b.eval q'.1 * b.eval q'.2.2 := by
  simpa [curveBlock] using entry_one_three (curveBlock a b c d) h

/-- Entry `(3,2)`: `d(v) c(w) = d(z) c(y) b(x) + c(z) d(x)`. -/
theorem entry32 : d.eval q'.2.1 * c.eval q'.2.2 =
    d.eval q.2.2 * c.eval q.2.1 * b.eval q.1 + c.eval q.2.2 * d.eval q.1 := by
  have e := congrFun (congrFun h 2) 1
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock] at e
  linear_combination e

/-- Entry `(2,1)`: `c(u) a(v) = b(z) c(y) a(x) + a(z) c(x)`. -/
theorem entry21 : c.eval q'.1 * a.eval q'.2.1 =
    b.eval q.2.2 * c.eval q.2.1 * a.eval q.1 + a.eval q.2.2 * c.eval q.1 := by
  have e := congrFun (congrFun h 1) 0
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock] at e
  linear_combination e

/-- Entry `(2,2)`: `d(u) a(w) + c(u) b(v) c(w) = b(z) c(y) b(x) + a(z) d(x)`. -/
theorem entry22 : d.eval q'.1 * a.eval q'.2.2 + c.eval q'.1 * b.eval q'.2.1 * c.eval q'.2.2 =
    b.eval q.2.2 * c.eval q.2.1 * b.eval q.1 + a.eval q.2.2 * d.eval q.1 := by
  have e := congrFun (congrFun h 1) 1
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock] at e
  linear_combination e

end Entries

section Helpers

theorem eval_aeval_X (a : K[X]) (i : Fin 2) (pt : Fin 2 → K) :
    MvPolynomial.eval pt (aeval (MvPolynomial.X i) a) = a.eval (pt i) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp

/-- A nonzero polynomial does not vanish at a generic coordinate. -/
theorem generically_eval_ne_zero [Infinite K] {a : K[X]} (ha : a ≠ 0) (i : Fin 2) :
    Generically fun pt : Fin 2 → K ↦ a.eval (pt i) ≠ 0 := by
  have hev := eval_aeval_X a i
  refine ⟨aeval (MvPolynomial.X i) a, fun h0 ↦ ha ?_, fun pt hpt ↦ by rwa [hev] at hpt⟩
  refine eq_zero_of_infinite_isRoot a (Set.infinite_univ.mono fun t _ ↦ ?_)
  have e := hev (fun _ ↦ t)
  rw [h0, map_zero] at e
  exact e.symm

omit [Field K] in
/-- The set where a slice property holds is infinite when its complement is finite. -/
theorem infinite_of_finite_not [Infinite K] {P : K → Prop} (h : {t | ¬ P t}.Finite) :
    {t | P t}.Infinite :=
  h.infinite_compl.mono fun _ ht ↦ not_not.mp ht

/-- Removing the roots of a nonzero polynomial from an infinite set leaves an infinite set. -/
theorem infinite_inter_ne_zero {S : Set K} (hS : S.Infinite) {D : K[X]} (hD : D ≠ 0) :
    {y | y ∈ S ∧ D.eval y ≠ 0}.Infinite := by
  refine (hS.sdiff (D.rootSet_finite K)).mono fun y hy ↦ ?_
  obtain ⟨hyS, hyD⟩ := hy
  exact ⟨hyS, fun h0 ↦ hyD ((mem_rootSet).mpr ⟨hD, by simpa using h0⟩)⟩

variable [CharZero K]

/-- `eq_of_comp` along a fibrewise rational solution. -/
theorem tail_eq_of_fibrewise {c : K[X]} (hm : 2 ≤ c.natDegree) {α β : K} (hα : α ≠ 0)
    (w : K → K) (N D : K[X]) (hD : D ≠ 0)
    (hS : {y | D.eval y ≠ 0 ∧ c.eval (w y) = α * c.eval y + β ∧
      w y * D.eval y = N.eval y}.Infinite) :
    β = c.eval (tailRoot c) * (1 - α) := by
  have hc : 0 < c.natDegree := by omega
  have hV := aeval_eq_of_infinite (c := c) (N := N) (D := D)
    (P := Polynomial.C α * c + Polynomial.C β) hD (hS.mono fun y hy ↦ by
      obtain ⟨hy0, hy, hv⟩ := hy
      refine ⟨hy0, ?_⟩
      rw [← hv, mul_div_cancel_right₀ _ hy0, hy]
      simp)
  obtain ⟨W, -, hW⟩ := exists_polynomial_of_aeval hc hV
  exact eq_of_comp hm hα hW

omit [CharZero K] in
/-- If `p(g(y))² = p(y)` along an infinite set on which `g` is rational, then `p = 1`. -/
theorem eq_one_of_sq {p : K[X]} (hp : p ≠ 0) (g : K → K) (S : Set K) (hS : S.Infinite)
    (N D : K[X]) (hD : D ≠ 0) (hg : ∀ y ∈ S, D.eval y ≠ 0 → g y * D.eval y = N.eval y)
    (hsq : ∀ y ∈ S, p.eval (g y) * p.eval (g y) = p.eval y) : p = 1 := by
  have hset : {y | D.eval y ≠ 0 ∧ (p * p).eval (N.eval y / D.eval y) = p.eval y}.Infinite := by
    refine (infinite_inter_ne_zero hS hD).mono fun y hy ↦ ?_
    obtain ⟨hyS, hD0⟩ := hy
    refine ⟨hD0, ?_⟩
    rw [← hg y hyS hD0, mul_div_cancel_right₀ _ hD0, eval_mul, hsq y hyS]
  have hV := aeval_eq_of_infinite hD hset
  have hdeg : p.natDegree = 0 := by
    by_contra hne
    have hpos : 0 < (p * p).natDegree := by
      rw [natDegree_mul hp hp]
      omega
    obtain ⟨W, -, hW⟩ := exists_polynomial_of_aeval hpos hV
    have e := congrArg natDegree hW
    rw [natDegree_comp, natDegree_mul hp hp] at e
    rcases Nat.eq_zero_or_pos W.natDegree with h0 | h0
    · rw [h0, mul_zero] at e
      omega
    · have hle : p.natDegree + p.natDegree ≤ (p.natDegree + p.natDegree) * W.natDegree :=
        Nat.le_mul_of_pos_right _ h0
      omega
  obtain ⟨y, hy⟩ := hS.nonempty
  have e := hsq y hy
  rw [eq_C_of_natDegree_eq_zero hdeg] at e ⊢
  simp only [eval_C] at e
  have hβ : p.coeff 0 ≠ 0 := by
    intro h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_0]
  rw [mul_left_cancel₀ hβ (e.trans (mul_one _).symm), C_1]

/-- **Step 1.** If `c(V(x)) = γ c(x)` along a fibrewise rational `V`, with `γ ≠ 0, 1`, then
`c` vanishes at `tailRoot c` (when `deg c ≥ 2`). -/
theorem tailRoot_eq_zero {c : K[X]} (hm : 2 ≤ c.natDegree) {γ : K} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (S : Set K) (hS : S.Infinite) (v : K → K) (N D : K[X]) (hD : D ≠ 0)
    (hv : ∀ x ∈ S, D.eval x ≠ 0 → v x * D.eval x = N.eval x)
    (heq : ∀ x ∈ S, c.eval (v x) = γ * c.eval x) : c.eval (tailRoot c) = 0 := by
  have key := tail_eq_of_fibrewise hm hγ0 v N D hD (β := 0)
    ((infinite_inter_ne_zero hS hD).mono fun x hx ↦ by
      obtain ⟨hxS, hD0⟩ := hx
      exact ⟨hD0, by rw [heq x hxS, add_zero], hv x hxS hD0⟩)
  exact (mul_eq_zero.mp key.symm).resolve_right (sub_ne_zero.mpr (Ne.symm hγ1))

/-- **Step 2.** Suppose `deg c ≥ 2`, `c(tailRoot c) = 0`, `c(v(y))` is constant on an infinite
set `S`, `w` is rational on `S`, and `e(v(y)) c(w(y)) = A c(y) + B` with `A, B ≠ 0`. This is
impossible. -/
theorem false_of_tail_zero {c : K[X]} (hm : 2 ≤ c.natDegree) (ht : c.eval (tailRoot c) = 0)
    (S : Set K) (hS : S.Infinite) (v w : K → K) (κ : K) (hv : ∀ y ∈ S, c.eval (v y) = κ)
    (N D : K[X]) (hD : D ≠ 0) (hw : ∀ y ∈ S, D.eval y ≠ 0 → w y * D.eval y = N.eval y)
    (e : K → K) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    (heq : ∀ y ∈ S, e (v y) * c.eval (w y) = A * c.eval y + B) : False := by
  classical
  have hc0 : 0 < c.natDegree := by omega
  -- `v` takes one value infinitely often
  have hT : (c - Polynomial.C κ).rootSet K |>.Finite := (c - Polynomial.C κ).rootSet_finite K
  have hcκ : c - Polynomial.C κ ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_sub_C, natDegree_zero] at this
    omega
  have hroot : ∀ y ∈ S, v y ∈ (c - Polynomial.C κ).rootSet K := fun y hy ↦
    (mem_rootSet).mpr ⟨hcκ, by simp [hv y hy]⟩
  obtain ⟨v₀, -, hv₀⟩ : ∃ v₀ ∈ (c - Polynomial.C κ).rootSet K, {y | y ∈ S ∧ v y = v₀}.Infinite := by
    by_contra hne
    push Not at hne
    refine hS ((hT.biUnion fun t ht ↦ hne t ht).subset fun y hy ↦ ?_)
    exact Set.mem_biUnion (hroot y hy) ⟨hy, rfl⟩
  by_cases hev : e v₀ = 0
  · -- `A c + B` has infinitely many roots
    have hQ : Polynomial.C A * c + Polynomial.C B = 0 := by
      refine eq_zero_of_infinite_isRoot _ (hv₀.mono fun y hy ↦ ?_)
      obtain ⟨hyS, hyv⟩ := hy
      have e' := heq y hyS
      rw [hyv, hev, zero_mul] at e'
      simp [IsRoot, ← e']
    have hcoeff := congrArg (fun p ↦ p.coeff c.natDegree) hQ
    simp only [coeff_add, coeff_C_mul, coeff_C_of_ne_zero (show c.natDegree ≠ 0 by omega),
      coeff_zero, add_zero] at hcoeff
    exact mul_ne_zero hA (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hm)) hcoeff
  · have key := tail_eq_of_fibrewise hm (div_ne_zero hA hev) w N D hD (β := B / e v₀)
      ((infinite_inter_ne_zero hv₀ hD).mono fun y hy ↦ by
        obtain ⟨⟨hyS, hyv⟩, hD0⟩ := hy
        refine ⟨hD0, ?_, hw y hyS hD0⟩
        have e' := heq y hyS
        rw [hyv] at e'
        field_simp
        linear_combination e')
    rw [ht, zero_mul] at key
    exact div_ne_zero hB hev key

end Helpers

section Symmetric

/-- With `a = d = 0` the local equation is symmetric under exchanging `u` and `w`. -/
theorem localEquation_swap_of_zero (b c : K[X]) {q : Triple K} {u v w : K}
    (h : LocalEquation (curveBlock 0 b c 0) q (u, v, w)) :
    LocalEquation (curveBlock 0 b c 0) q (w, v, u) := by
  have e := fun i j ↦ congrFun (congrFun h i) j
  unfold LocalEquation
  ext i j
  have e' := e i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock] at e' ⊢ <;>
    linear_combination e'

/-- The constant family `[[0, 1], [1, 0]]`: every output solves the local equation. -/
theorem localEquation_antidiag (q q' : Triple K) :
    LocalEquation (curveBlock (0 : K[X]) 1 1 0) q q' := by
  unfold LocalEquation
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock]

end Symmetric

variable [IsAlgClosed K] [CharZero K]

/-- **`a = d = 0`: no generically unique output.** -/
theorem not_generically_unique_of_zero_diag (b c : K[X]) (hb : b ≠ 0) (hc : c ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock 0 b c 0) R (q 0, q 1, q 2)) :
    False := by
  obtain ⟨pt, hpt⟩ := (generically_slice_mid h).exists_point
  set S := {y : K | UniqueAt (curveBlock 0 b c 0) R (pt 0, y, pt 1)} with hSdef
  have hS : S.Infinite := infinite_of_finite_not hpt
  have hloc : ∀ y ∈ S, LocalEquation (curveBlock 0 b c 0) (pt 0, y, pt 1) (R (pt 0, y, pt 1)) :=
    fun y hy ↦ (hy _).mpr rfl
  have huw : ∀ y ∈ S, (R (pt 0, y, pt 1)).2.2 = (R (pt 0, y, pt 1)).1 := by
    intro y hy
    have h2 := localEquation_swap_of_zero b c (hloc y hy)
    exact congrArg Prod.fst ((hy _).mp h2)
  obtain ⟨N, D, hD, H⟩ := exists_rational_output 0 b c 0
    ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
    (fun y hy ↦ by rw [inTriple_mid]; exact hy) 0
  simp only [inTriple_mid] at H
  have hb1 : b = 1 := by
    refine eq_one_of_sq hb (fun y ↦ (R (pt 0, y, pt 1)).1) S hS N D hD (fun y hy hy0 ↦ H y hy hy0)
      fun y hy ↦ ?_
    have e := entry13 0 b c 0 (hloc y hy)
    rw [huw y hy] at e
    simpa using e.symm
  subst hb1
  have hc1 : c = 1 := by
    refine eq_one_of_sq hc (fun y ↦ (R (pt 0, y, pt 1)).1) S hS N D hD (fun y hy hy0 ↦ H y hy hy0)
      fun y hy ↦ ?_
    have e := entry22 0 1 c 0 (hloc y hy)
    rw [huw y hy] at e
    simpa using e
  subst hc1
  obtain ⟨y, hy⟩ := hS.nonempty
  have h0 := (hy (0, 0, 0)).mp (localEquation_antidiag _ _)
  have h1 := (hy (1, 0, 0)).mp (localEquation_antidiag _ _)
  exact zero_ne_one (congrArg Prod.fst (h0.trans h1.symm))

/-- **`a = 0`, `d ≠ 0`.** -/
theorem natDegree_lowerLeft_le_one_of_upperLeft_zero (b c d : K[X]) (hb : b ≠ 0) (hd : d ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock 0 b c d) R (q 0, q 1, q 2)) :
    c.natDegree ≤ 1 := by
  by_contra hm
  have hm2 : 2 ≤ c.natDegree := by omega
  have hc0 : c ≠ 0 := by rintro rfl; simp at hm2
  have hc1 : c - 1 ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [show (1 : K[X]) = Polynomial.C 1 from C_1.symm, natDegree_sub_C, natDegree_zero] at this
    omega
  -- step 1: `c (tailRoot c) = 0`, along the first slice
  have ht : c.eval (tailRoot c) = 0 := by
    obtain ⟨pt, hfin, hz0, hz1⟩ := ((generically_slice_first h).and
      ((generically_eval_ne_zero hc0 1).and (generically_eval_ne_zero hc1 1))).exists_point
    set S := {x : K | UniqueAt (curveBlock 0 b c d) R (x, pt 0, pt 1)}
    have hS : S.Infinite := infinite_of_finite_not hfin
    obtain ⟨N, D, hD, H⟩ := exists_rational_output 0 b c d
      ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
      (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
    simp only [inTriple_first] at H
    refine tailRoot_eq_zero hm2 hz0 (fun h1 ↦ hz1 (by simp [h1])) S hS
      (fun x ↦ (R (x, pt 0, pt 1)).2.1) N D hD (fun x hx hx0 ↦ H x hx hx0) fun x hx ↦ ?_
    have e := entry31 0 b c d ((hx _).mpr rfl)
    simp only [eval_zero, zero_mul, zero_add] at e
    rw [e]
    ring
  -- step 2: along the middle slice
  obtain ⟨pt, hfin, ⟨hz, hx⟩, hz', hx'⟩ := ((generically_slice_mid h).and
    (((generically_eval_ne_zero hd 1).and (generically_eval_ne_zero hb 0)).and
      ((generically_eval_ne_zero hc0 1).and (generically_eval_ne_zero hd 0)))).exists_point
  set S := {y : K | UniqueAt (curveBlock 0 b c d) R (pt 0, y, pt 1)}
  have hS : S.Infinite := infinite_of_finite_not hfin
  obtain ⟨N, D, hD, H⟩ := exists_rational_output 0 b c d
    ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
    (fun y hy ↦ by rw [inTriple_mid]; exact hy) 2
  simp only [inTriple_mid] at H
  refine false_of_tail_zero hm2 ht S hS (fun y ↦ (R (pt 0, y, pt 1)).2.1)
    (fun y ↦ (R (pt 0, y, pt 1)).2.2) (c.eval (pt 0) * c.eval (pt 1)) (fun y hy ↦ ?_) N D hD
    (fun y hy hy0 ↦ H y hy hy0) d.eval (mul_ne_zero hz hx) (mul_ne_zero hz' hx') fun y hy ↦ ?_
  · have e := entry31 0 b c d ((hy _).mpr rfl)
    simpa using e
  · have e := entry32 0 b c d ((hy _).mpr rfl)
    simp only at e
    rw [e]
    ring

/-- **`d = 0`, `a ≠ 0`.** -/
theorem natDegree_lowerLeft_le_one_of_lowerRight_zero (a b c : K[X]) (ha : a ≠ 0) (hb : b ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c 0) R (q 0, q 1, q 2)) :
    c.natDegree ≤ 1 := by
  by_contra hm
  have hm2 : 2 ≤ c.natDegree := by omega
  have hc0 : c ≠ 0 := by rintro rfl; simp at hm2
  have hc1 : c - 1 ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [show (1 : K[X]) = Polynomial.C 1 from C_1.symm, natDegree_sub_C, natDegree_zero] at this
    omega
  have ht : c.eval (tailRoot c) = 0 := by
    obtain ⟨pt, hfin, hz0, hz1⟩ := ((generically_slice_first h).and
      ((generically_eval_ne_zero hc0 1).and (generically_eval_ne_zero hc1 1))).exists_point
    set S := {x : K | UniqueAt (curveBlock a b c 0) R (x, pt 0, pt 1)}
    have hS : S.Infinite := infinite_of_finite_not hfin
    obtain ⟨N, D, hD, H⟩ := exists_rational_output a b c 0
      ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
      (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
    simp only [inTriple_first] at H
    refine tailRoot_eq_zero hm2 hz0 (fun h1 ↦ hz1 (by simp [h1])) S hS
      (fun x ↦ (R (x, pt 0, pt 1)).2.1) N D hD (fun x hx hx0 ↦ H x hx hx0) fun x hx ↦ ?_
    have e := entry31 a b c 0 ((hx _).mpr rfl)
    simp only [eval_zero, mul_zero, zero_mul, zero_add] at e
    rw [e]
    ring
  obtain ⟨pt, hfin, ⟨hz, hx⟩, hz', hx'⟩ := ((generically_slice_mid h).and
    (((generically_eval_ne_zero hb 1).and (generically_eval_ne_zero ha 0)).and
      ((generically_eval_ne_zero ha 1).and (generically_eval_ne_zero hc0 0)))).exists_point
  set S := {y : K | UniqueAt (curveBlock a b c 0) R (pt 0, y, pt 1)}
  have hS : S.Infinite := infinite_of_finite_not hfin
  obtain ⟨N, D, hD, H⟩ := exists_rational_output a b c 0
    ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
    (fun y hy ↦ by rw [inTriple_mid]; exact hy) 0
  simp only [inTriple_mid] at H
  refine false_of_tail_zero hm2 ht S hS (fun y ↦ (R (pt 0, y, pt 1)).2.1)
    (fun y ↦ (R (pt 0, y, pt 1)).1) (c.eval (pt 0) * c.eval (pt 1)) (fun y hy ↦ ?_) N D hD
    (fun y hy hy0 ↦ H y hy hy0) a.eval (mul_ne_zero hz hx) (mul_ne_zero hz' hx') fun y hy ↦ ?_
  · have e := entry31 a b c 0 ((hy _).mpr rfl)
    simpa using e
  · have e := entry21 a b c 0 ((hy _).mpr rfl)
    simp only at e
    rw [mul_comm, e]
    ring

/-- **`a ≠ 0`, `d ≠ 0`**, through `TGL2BirCurveGeneric.Classification.natDegree_lowerLeft_le_one`
with the rationality hypothesis supplied by `exists_rational_output`. -/
theorem natDegree_lowerLeft_le_one_of_diag_ne_zero (a b c d : K[X]) (ha : a ≠ 0) (hd : d ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c d) R (q 0, q 1, q 2)) :
    c.natDegree ≤ 1 := by
  refine natDegree_lowerLeft_le_one a b c d R (((generically_slice_mid h).and
    ((generically_eval_ne_zero ha 0).and (generically_eval_ne_zero hd 1))).mono fun pt hpt ↦ ?_)
  obtain ⟨hfin, hx, hz⟩ := hpt
  set S := {y : K | UniqueAt (curveBlock a b c d) R (pt 0, y, pt 1)}
  have hS : S.Infinite := infinite_of_finite_not hfin
  obtain ⟨N, D, hD, H⟩ := exists_rational_output a b c d
    ![Polynomial.C (pt 0), Polynomial.X, Polynomial.C (pt 1)] R S hS
    (fun y hy ↦ by rw [inTriple_mid]; exact hy) 1
  simp only [inTriple_mid] at H
  refine ⟨mul_ne_zero hx hz, N, D, hD, (infinite_inter_ne_zero hS hD).mono fun y hy' ↦ ?_⟩
  obtain ⟨hy, hy0⟩ := hy'
  exact ⟨hy0, (hy _).mpr rfl, H y hy hy0⟩

/-- **Generic forward uniqueness forces `deg c ≤ 1`.** Over an algebraically closed field of
characteristic zero, let `A = [[a, b], [c, d]]` be a polynomial family on the affine line with
`det A ≠ 0`. If for generic input the original local equation has exactly one output, then the
lower-left entry `c` has degree at most one. -/
theorem natDegree_lowerLeft_le_one_of_generic (a b c d : K[X]) (hdet : a * d - b * c ≠ 0)
    (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c d) R (q 0, q 1, q 2)) :
    c.natDegree ≤ 1 := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    by_cases hd : d = 0
    · subst hd
      have hc : c ≠ 0 := by rintro rfl; simp at hdet
      exact (not_generically_unique_of_zero_diag b c hb hc R h).elim
    · exact natDegree_lowerLeft_le_one_of_upperLeft_zero b c d hb hd R h
  · by_cases hd : d = 0
    · subst hd
      have hb : b ≠ 0 := by rintro rfl; simp at hdet
      exact natDegree_lowerLeft_le_one_of_lowerRight_zero a b c ha hb R h
    · exact natDegree_lowerLeft_le_one_of_diag_ne_zero a b c d ha hd R h

omit [IsAlgClosed K] [CharZero K] in
/-- Transposing the blocks exchanges `b` and `c`. -/
theorem transpose_curveBlock (a b c d : K[X]) :
    (fun t ↦ Matrix.transpose (curveBlock a b c d t)) = curveBlock a c b d := by
  funext t
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **Generic reverse uniqueness forces `deg b ≤ 1`.** If for generic output the original local
equation has exactly one input `R'`, then the upper-right entry `b` has degree at most one. -/
theorem natDegree_upperRight_le_one_of_generic (a b c d : K[X]) (hdet : a * d - b * c ≠ 0)
    (R' : Triple K → Triple K)
    (h' : Generically fun q : Fin 3 → K ↦ ∀ q₀,
      LocalEquation (curveBlock a b c d) q₀ (q 0, q 1, q 2) ↔ q₀ = R' (q 0, q 1, q 2)) :
    b.natDegree ≤ 1 := by
  refine natDegree_lowerLeft_le_one_of_generic a c b d (by rw [mul_comm c b]; exact hdet) R'
    (h'.mono fun q hq q₀ ↦ ?_)
  rw [← transpose_curveBlock, TGL2BirCurve.localEquation_transpose]
  exact hq q₀

end IntegrableSystems.Simplex.TGL2BirCurveClass
