module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular
public import IntegrableSystems.Simplex.TGL2BirCurveGeneric2.GenericStar

/-!
# Generic T-GL2-BIR for curve families whose lower-left entry is a coordinate

Let `A(t) = [[a(t), b(t)], [c₁ t + c₀, d(t)]]` on the affine line, with `a, b, d ∈ K[t]`
arbitrary except `a ≠ 0`, `d ≠ 0`, and `c₁ ≠ 0` (`LowerLeftFamily`).

1. Entries `(2,0)`, `(1,0)`, `(2,1)` of the local equation (`entries`) are
   `c(v) = a(x) c(y) d(z) + c(x) c(z)`, `a(v) c(u) = a(x) b(z) c(y) + a(z) c(x)` and
   `c(w) d(v) = b(x) c(y) d(z) + c(z) d(x)`. Where `a(v) d(v) ≠ 0` they determine the output
   as the explicit rational map `localMap` (`eq_localMap`). No other entry is used.
2. If for generic output `q'` the local equation has some input `R' q'`, then `R'` is a generic
   right inverse of `localMap` (`generically_rightInverse`): the output of `localMap` at
   `R' q'` is `q'` by step 1. `R'` is an arbitrary function. Hence the step maps of `localMap`
   are dominant (`dominant_stepC_localMap`), and so are those of every `R` that agrees with
   the local equation for generic input (`dominantSteps`).
3. The generic last-star recovery (`GenericStar.lean`) needs only that `d` is generically
   nonzero.

Main results (over every infinite field):

* `LowerLeftFamily.generically_tetrahedron`: generic forward uniqueness (output `R`) and
  generic existence of an input for each output imply the tetrahedron equation of `R` at a
  generic state. Generic reverse uniqueness is not needed.
* `LowerLeftFamily.generically_tetrahedron_of_dominant`: generic forward uniqueness alone, with
  dominance of the four step maps of the explicit map `localMap` as the remaining hypothesis
  (`dominantSteps_of_localMap` transfers it to `R`).
* `generically_tetrahedron_lowerLeft`: the same for a polynomial matrix `A` with
  `A 1 0 = c₁ X + c₀`, `c₁ ≠ 0`, `A 0 0 ≠ 0`, `A 1 1 ≠ 0`, `det A ≠ 0`.
* `birationalClaim_lowerLeft`: the conclusion of `TGL2Birational.BirationalClaim K 1` for
  every such `A` (the upper-right entry `A 0 1` is an arbitrary polynomial).

Scope. The degree of `c` is exactly one; `a ≡ 0`, `d ≡ 0`, and `deg c ≠ 1` are not covered.
Generic existence of inputs is a real hypothesis: for `t · [[α, 0], [1, δ]]` the formula of
step 1 gives `u = w` and the step maps are not dominant (that family has no generic solutions).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric2

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular
  (lbl lbl_zero cv cinv cv_cinv cinv_cv cv_injective av ratOn_cv ratOn_av ratOn_cinv exists_poly
    qx ratOn_qx exists_label)

variable {K : Type*} [Field K]

/-- `f` agrees with a quotient by a power of `E` where `E` does not vanish; equality is only
needed there. -/
theorem ratOn_congr_on {σ : Type*} {E : MvPolynomial σ K} {f g : (σ → K) → K}
    (hf : RatOn E f) (h : ∀ s, eval s E ≠ 0 → f s = g s) : RatOn E g := by
  obtain ⟨N, k, hN⟩ := hf
  exact ⟨N, k, fun s hs ↦ (h s hs).symm.trans (hN s hs)⟩

/-- A curve family `[[a(t), b(t)], [c₁ t + c₀, d(t)]]` on the affine line. -/
structure LowerLeftFamily (K : Type*) [Field K] where
  /-- The upper-left entry. -/
  a : MvPolynomial (Fin 1) K
  /-- The upper-right entry. -/
  b : MvPolynomial (Fin 1) K
  /-- The lower-right entry. -/
  d : MvPolynomial (Fin 1) K
  /-- The slope of the lower-left entry. -/
  c₁ : K
  /-- The constant term of the lower-left entry. -/
  c₀ : K

namespace LowerLeftFamily

variable (F : LowerLeftFamily K)

/-- The lower-left entry `c₁ t + c₀`. -/
def c (p : Fin 1 → K) : K := cv F.c₁ F.c₀ p

/-- The inverse of the lower-left entry. -/
def ci (r : K) : Fin 1 → K := cinv F.c₁ F.c₀ r

/-- The block. -/
def blk (p : Fin 1 → K) : Matrix (Fin 2) (Fin 2) K := !![av F.a p, av F.b p; F.c p, av F.d p]

/-- `c(v)` in terms of the input. -/
def nv (q : Triple (Fin 1 → K)) : K :=
  av F.a q.1 * F.c q.2.1 * av F.d q.2.2 + F.c q.1 * F.c q.2.2

/-- `a(v) c(u)` in terms of the input. -/
def nu (q : Triple (Fin 1 → K)) : K :=
  av F.a q.1 * av F.b q.2.2 * F.c q.2.1 + av F.a q.2.2 * F.c q.1

/-- `c(w) d(v)` in terms of the input. -/
def nw (q : Triple (Fin 1 → K)) : K :=
  av F.b q.1 * F.c q.2.1 * av F.d q.2.2 + F.c q.2.2 * av F.d q.1

/-- The middle output. -/
def vmap (q : Triple (Fin 1 → K)) : Fin 1 → K := F.ci (F.nv q)

/-- The explicit local map. -/
def localMap (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (F.ci (F.nu q / av F.a (F.vmap q)), F.vmap q, F.ci (F.nw q / av F.d (F.vmap q)))

/-- Three entries of the local equation. -/
theorem entries {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    F.c q'.2.1 = F.nv q ∧ av F.a q'.2.1 * F.c q'.1 = F.nu q ∧
      F.c q'.2.2 * av F.d q'.2.1 = F.nw q := by
  have e10 := congrFun (congrFun h 1) 0
  have e20 := congrFun (congrFun h 2) 0
  have e21 := congrFun (congrFun h 2) 1
  simp [emb12, emb13, emb23, blk, Matrix.mul_apply, Fin.sum_univ_succ] at e10 e20 e21
  refine ⟨?_, ?_, ?_⟩
  · simp only [nv]
    linear_combination e20
  · simp only [nu]
    linear_combination e10
  · simp only [nw]
    linear_combination e21

theorem vmap_eq (hc : F.c₁ ≠ 0) {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    F.vmap q = q'.2.1 := by
  rw [vmap, ci, ← (F.entries h).1]
  exact cinv_cv hc _

/-- **Uniqueness.** Where `a(v) d(v) ≠ 0` the local equation has at most the output
`localMap q`. -/
theorem eq_localMap (hc : F.c₁ ≠ 0) {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q')
    (ha : av F.a q'.2.1 ≠ 0) (hd : av F.d q'.2.1 ≠ 0) : q' = F.localMap q := by
  obtain ⟨-, e2, e3⟩ := F.entries h
  have hv := F.vmap_eq hc h
  refine Prod.ext ?_ (Prod.ext hv.symm ?_)
  · show q'.1 = F.ci (F.nu q / av F.a (F.vmap q))
    rw [hv, ← e2, mul_div_cancel_left₀ _ ha]
    exact (cinv_cv hc _).symm
  · show q'.2.2 = F.ci (F.nw q / av F.d (F.vmap q))
    rw [hv, ← e3, mul_div_cancel_right₀ _ hd]
    exact (cinv_cv hc _).symm

section Coordinates

variable {E : MvPolynomial (Fin 6 × Fin 1) K} (i j k : Fin 6)

theorem ratOn_c₁ : RatOn E fun x ↦ F.c (qx i j k x).1 := ratOn_cv F.c₁ F.c₀ (ratOn_qx i j k 0).1

theorem ratOn_c₂ : RatOn E fun x ↦ F.c (qx i j k x).2.1 :=
  ratOn_cv F.c₁ F.c₀ (ratOn_qx i j k 0).2.1

theorem ratOn_c₃ : RatOn E fun x ↦ F.c (qx i j k x).2.2 :=
  ratOn_cv F.c₁ F.c₀ (ratOn_qx i j k 0).2.2

theorem ratOn_av₁ (P : MvPolynomial (Fin 1) K) : RatOn E fun x ↦ av P (qx i j k x).1 :=
  ratOn_av P fun l ↦ (ratOn_qx i j k l).1

theorem ratOn_av₂ (P : MvPolynomial (Fin 1) K) : RatOn E fun x ↦ av P (qx i j k x).2.1 :=
  ratOn_av P fun l ↦ (ratOn_qx i j k l).2.1

theorem ratOn_av₃ (P : MvPolynomial (Fin 1) K) : RatOn E fun x ↦ av P (qx i j k x).2.2 :=
  ratOn_av P fun l ↦ (ratOn_qx i j k l).2.2

theorem ratOn_nv : RatOn E fun x ↦ F.nv (qx i j k x) :=
  (((ratOn_av₁ i j k F.a).mul (F.ratOn_c₂ i j k)).mul (ratOn_av₃ i j k F.d)).add
    ((F.ratOn_c₁ i j k).mul (F.ratOn_c₃ i j k))

theorem ratOn_nu : RatOn E fun x ↦ F.nu (qx i j k x) :=
  (((ratOn_av₁ i j k F.a).mul (ratOn_av₃ i j k F.b)).mul (F.ratOn_c₂ i j k)).add
    ((ratOn_av₃ i j k F.a).mul (F.ratOn_c₁ i j k))

theorem ratOn_nw : RatOn E fun x ↦ F.nw (qx i j k x) :=
  (((ratOn_av₁ i j k F.b).mul (F.ratOn_c₂ i j k)).mul (ratOn_av₃ i j k F.d)).add
    ((F.ratOn_c₃ i j k).mul (ratOn_av₁ i j k F.d))

theorem ratOn_av_vmap (P : MvPolynomial (Fin 1) K) :
    RatOn E fun x ↦ av P (F.vmap (qx i j k x)) :=
  ratOn_av P fun l ↦ ratOn_cinv F.c₁ F.c₀ (F.ratOn_nv i j k) l

/-- The denominator `a(v) d(v)` of `localMap` on the triangle `(i, j, k)`, as a polynomial. -/
theorem exists_den : ∃ D : MvPolynomial (Fin 6 × Fin 1) K, ∀ x,
    av F.a (F.vmap (qx i j k x)) * av F.d (F.vmap (qx i j k x)) = eval x D :=
  exists_poly ((F.ratOn_av_vmap i j k F.a).mul (F.ratOn_av_vmap i j k F.d))

theorem ratOn_stepC_localMap {D : MvPolynomial (Fin 6 × Fin 1) K}
    (hD : ∀ x, av F.a (F.vmap (qx i j k x)) * av F.d (F.vmap (qx i j k x)) = eval x D)
    (p : Fin 6 × Fin 1) : RatOn D fun x ↦ stepC F.localMap i j k x p := by
  obtain ⟨m, l⟩ := p
  simp only [stepC, coordsOf, onTriple_apply]
  split_ifs
  · refine ratOn_cinv F.c₁ F.c₀ (ratOn_congr_on
      ((F.ratOn_nw i j k).mul (F.ratOn_av_vmap i j k F.a)).div_self fun x hx ↦ ?_) l
    rw [← hD x] at hx ⊢
    have ha := left_ne_zero_of_mul hx
    have hd := right_ne_zero_of_mul hx
    simp only [qx] at ha hd ⊢
    field_simp
  · exact ratOn_cinv F.c₁ F.c₀ (F.ratOn_nv i j k) l
  · refine ratOn_cinv F.c₁ F.c₀ (ratOn_congr_on
      ((F.ratOn_nu i j k).mul (F.ratOn_av_vmap i j k F.d)).div_self fun x hx ↦ ?_) l
    rw [← hD x] at hx ⊢
    have ha := left_ne_zero_of_mul hx
    have hd := right_ne_zero_of_mul hx
    simp only [qx] at ha hd ⊢
    field_simp
  · exact RatOn.coord (m, l)

end Coordinates

section Dominance

/-- **The generic right inverse.** If `R'` produces an input of the local equation for generic
output, it is a generic right inverse of the step map of `localMap`. -/
theorem generically_rightInverse (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    {R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hR' : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y))
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {D : MvPolynomial (Fin 6 × Fin 1) K}
    (hD : ∀ x, av F.a (F.vmap (qx i j k x)) * av F.d (F.vmap (qx i j k x)) = eval x D) :
    Generically fun t ↦ eval (stepC R' i j k t) D ≠ 0 ∧
      stepC F.localMap i j k (stepC R' i j k t) = t := by
  have h1 := triGeneric_of (P := fun q ↦ LocalEquation F.blk (R' q) q) hR' hij hik hjk
  have h2 : Generically fun t : Fin 6 × Fin 1 → K ↦
      av F.a (qx i j k t).2.1 * av F.d (qx i j k t).2.1 ≠ 0 :=
    (generically_comp_injective _ (slotEmb_injective j)
      (generically_eval_ne_zero (mul_ne_zero ha hd))).mono fun t ht ↦ by
        simp only [map_mul] at ht
        exact ht
  refine (h1.and h2).mono fun t ht ↦ ?_
  have hl : LocalEquation F.blk (R' (qx i j k t)) (qx i j k t) := ht.1
  have hv := F.vmap_eq hc hl
  have hR := F.eq_localMap hc hl (left_ne_zero_of_mul ht.2) (right_ne_zero_of_mul ht.2)
  have hr : qx i j k (stepC R' i j k t) = R' (qx i j k t) := onTriple_read _ i j k _ hij hik hjk
  refine ⟨?_, ?_⟩
  · rw [← hD, hr, hv]
    exact ht.2
  · exact congrArg coordsOf (onTriple_onTriple _ _ i j k (stateOf t) hij hik hjk hR.symm)

variable [Infinite K]

/-- The step map of `localMap` on a triangle is dominant. -/
theorem dominant_stepC_localMap (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    {R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hR' : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y))
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Dominant (stepC F.localMap i j k) := by
  obtain ⟨D, hD⟩ := F.exists_den i j k
  exact dominant_of_rightInverse D (F.ratOn_stepC_localMap i j k hD)
    (F.generically_rightInverse hc ha hd hR' hij hik hjk hD)

omit [Infinite K] in
/-- The step map of `R` agrees generically with that of `localMap`, so it is dominant when the
latter is. -/
theorem dominant_stepC_of_localMap (hc : F.c₁ ≠ 0) {R : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {D : MvPolynomial (Fin 6 × Fin 1) K}
    (hD : ∀ x, av F.a (F.vmap (qx i j k x)) * av F.d (F.vmap (qx i j k x)) = eval x D)
    (hD0 : D ≠ 0) (hdom : Dominant (stepC F.localMap i j k)) : Dominant (stepC R i j k) := by
  refine hdom.congr
    (((triGeneric_of (P := fun q ↦ ∀ q', LocalEquation F.blk q q' ↔ q' = R q) hloc
      hij hik hjk).and (generically_eval_ne_zero hD0)).mono fun x hx ↦ ?_)
  have hl : LocalEquation F.blk (qx i j k x) (R (qx i j k x)) := (hx.1 _).mpr rfl
  have hv := F.vmap_eq hc hl
  have h2 : av F.a (R (qx i j k x)).2.1 * av F.d (R (qx i j k x)).2.1 ≠ 0 := by
    rw [← hv, hD x]
    exact hx.2
  have hRq := F.eq_localMap hc hl (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)
  simp only [qx] at hRq
  simp only [stepC, onTriple, hRq]

/-- **The step maps of `R` are dominant**, for every `R` whose local iff holds generically. -/
theorem dominant_stepC (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    {R : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    {R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hR' : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y))
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Dominant (stepC R i j k) := by
  obtain ⟨D, hD⟩ := F.exists_den i j k
  have hΨ := F.generically_rightInverse hc ha hd hR' hij hik hjk hD
  have hD0 : D ≠ 0 := by
    obtain ⟨t, ht, -⟩ := hΨ.exists_point
    rintro rfl
    exact ht (map_zero _)
  exact F.dominant_stepC_of_localMap hc hloc hij hik hjk hD hD0
    (F.dominant_stepC_localMap hc ha hd hR' hij hik hjk)

theorem dominantSteps (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    {R : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    {R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hR' : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R :=
  ⟨F.dominant_stepC hc ha hd hloc hR' (by decide) (by decide) (by decide),
    F.dominant_stepC hc ha hd hloc hR' (by decide) (by decide) (by decide),
    F.dominant_stepC hc ha hd hloc hR' (by decide) (by decide) (by decide),
    F.dominant_stepC hc ha hd hloc hR' (by decide) (by decide) (by decide)⟩

omit [Infinite K] in
/-- The denominator `a(v) d(v)` of `localMap` is a nonzero polynomial: on the triangle
`(c⁻¹ 1, c⁻¹ 0, ρ)` the middle output is `ρ`. -/
theorem den_ne_zero (hc : F.c₁ ≠ 0) {ρ : Fin 1 → K} (hρ : av F.a ρ * av F.d ρ ≠ 0)
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {D : MvPolynomial (Fin 6 × Fin 1) K}
    (hD : ∀ x, av F.a (F.vmap (qx i j k x)) * av F.d (F.vmap (qx i j k x)) = eval x D) :
    D ≠ 0 := by
  classical
  let x₀ : Fin 6 × Fin 1 → K := fun p ↦
    if p.1 = i then F.ci 1 p.2 else if p.1 = j then F.ci 0 p.2 else ρ p.2
  have hq : qx i j k x₀ = (F.ci 1, F.ci 0, ρ) := by
    refine Prod.ext (funext fun l ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
    · simp [qx, readTriple, stateOf, x₀]
    · simp [qx, readTriple, stateOf, x₀, hij.symm]
    · simp [qx, readTriple, stateOf, x₀, hik.symm, hjk.symm]
  have hv : F.vmap (qx i j k x₀) = ρ := by
    rw [hq, vmap]
    simp only [nv, c, ci, cv_cinv hc, cinv_cv hc, mul_zero, zero_mul, one_mul, zero_add]
  rintro rfl
  have e := hD x₀
  rw [hv, map_zero] at e
  exact hρ e

/-- **Reduction to the explicit map.** If the step maps of `localMap` are dominant, so are those
of every `R` whose local iff holds generically. -/
theorem dominantSteps_of_localMap (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    {R : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hdom : DominantSteps F.localMap) : DominantSteps R := by
  obtain ⟨ρ, hρ⟩ := exists_label (mul_ne_zero ha hd)
  have hρ' : av F.a ρ * av F.d ρ ≠ 0 := by
    rw [av, map_mul] at hρ
    exact hρ
  have key {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h : Dominant (stepC F.localMap i j k)) : Dominant (stepC R i j k) := by
    obtain ⟨D, hD⟩ := F.exists_den i j k
    exact F.dominant_stepC_of_localMap hc hloc hij hik hjk hD
      (F.den_ne_zero hc hρ' hij hik hjk hD) h
  exact ⟨key (by decide) (by decide) (by decide) hdom.s123,
    key (by decide) (by decide) (by decide) hdom.s124,
    key (by decide) (by decide) (by decide) hdom.s134,
    key (by decide) (by decide) (by decide) hdom.s234⟩

end Dominance

section Main

/-- An input map chosen from generic existence of inputs. -/
theorem exists_inputMap
    (hsurj : Generically fun y : Fin 3 × Fin 1 → K ↦ ∃ q, LocalEquation F.blk q (tripleOf y)) :
    ∃ R' : Triple (Fin 1 → K) → Triple (Fin 1 → K),
      Generically fun y : Fin 3 × Fin 1 → K ↦
        LocalEquation F.blk (R' (tripleOf y)) (tripleOf y) := by
  exact ⟨fun p ↦ Classical.epsilon fun q ↦ LocalEquation F.blk q p,
    hsurj.mono fun y hy ↦ Classical.epsilon_spec hy⟩

variable [Infinite K]

/-- **Generic T-GL2-BIR for families whose lower-left entry is a coordinate.** Over an infinite
field, let `a, d` be nonzero, `c₁ ≠ 0`, and let the blocks be generically invertible. If the
local equation has, for generic input, exactly the output `R`, and, for generic output, at
least one input, then `R` satisfies the tetrahedron equation at a generic state. -/
theorem generically_tetrahedron (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    (hdet : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0)
    (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hsurj : Generically fun y : Fin 3 × Fin 1 → K ↦ ∃ q, LocalEquation F.blk q (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨R', hR'⟩ := F.exists_inputMap hsurj
  exact generically_tetrahedron_of_last_star' F.blk (F.dominantSteps hc ha hd hloc hR') hloc
    ((generically_eval_ne_zero hd).mono fun p hp ↦ by simpa [blk, av] using hp)
    (fun p p' h ↦ cv_injective hc (by simpa [blk, c] using h)) hdet

/-- **Forward uniqueness alone, with dominance of the explicit map as the remaining
hypothesis.** Generic existence of inputs (`generically_tetrahedron`) is one way to obtain
`hdom`. -/
theorem generically_tetrahedron_of_dominant (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    (hdet : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0)
    (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hdom : DominantSteps F.localMap) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_last_star' F.blk (F.dominantSteps_of_localMap hc ha hd hloc hdom) hloc
    ((generically_eval_ne_zero hd).mono fun p hp ↦ by simpa [blk, av] using hp)
    (fun p p' h ↦ cv_injective hc (by simpa [blk, c] using h)) hdet

/-- The two-sided form, as in `TGL2Birational.BirationalClaim`. -/
theorem generically_tetrahedron_of_two_sided (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    (hdet : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation F.blk q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  F.generically_tetrahedron hc ha hd hdet R hloc
    (hinv.mono fun y hy ↦ ⟨R' (tripleOf y), (hy _).mpr rfl⟩)

end Main

end LowerLeftFamily

section Polynomial

/-- A polynomial matrix with `A 1 0 = c₁ X + c₀` evaluates to the family block. -/
theorem evalBlock_lowerLeft (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {c₁ c₀ : K}
    (hA : A 1 0 = C c₁ * X 0 + C c₀) :
    evalBlock A = (⟨A 0 0, A 0 1, A 1 1, c₁, c₀⟩ : LowerLeftFamily K).blk := by
  funext p
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalBlock, LowerLeftFamily.blk, LowerLeftFamily.c, hA, av, cv]

/-- A nonzero determinant is generically nonzero at the labels. -/
theorem generically_evalBlock_det (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (hdet : A.det ≠ 0) : Generically fun p : Fin 1 → K ↦ (evalBlock A p).det ≠ 0 :=
  ⟨A.det, hdet, fun p hp ↦ by
    show (A.map (eval p)).det ≠ 0
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]⟩

variable [Infinite K]

/-- **Lower-left entry of degree one, one-sided form.** Over an infinite field, let `A` be a
polynomial matrix on the affine line with `A 1 0 = c₁ X + c₀`, `c₁ ≠ 0`, `A 0 0 ≠ 0`,
`A 1 1 ≠ 0` and `det A ≠ 0`; the entry `A 0 1` is arbitrary. If the local equation has, for
generic input, exactly the output `R`, and, for generic output, at least one input, then the
tetrahedron equation of `R` holds at a generic state. -/
theorem generically_tetrahedron_lowerLeft (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    {c₁ c₀ : K} (hc : c₁ ≠ 0) (hA : A 1 0 = C c₁ * X 0 + C c₀) (ha : A 0 0 ≠ 0)
    (hd : A 1 1 ≠ 0) (hdet : A.det ≠ 0) (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hsurj : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∃ q, LocalEquation (evalBlock A) q (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hdet' := generically_evalBlock_det A hdet
  rw [evalBlock_lowerLeft A hA] at hloc hsurj hdet'
  exact LowerLeftFamily.generically_tetrahedron _ hc ha hd hdet' R hloc hsurj

/-- **The conclusion of `TGL2Birational.BirationalClaim K 1` for every polynomial family whose
lower-left entry has degree one and whose diagonal entries are nonzero polynomials.** -/
theorem birationalClaim_lowerLeft (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    {c₁ c₀ : K} (hc : c₁ ≠ 0) (hA : A 1 0 = C c₁ * X 0 + C c₀) (ha : A 0 0 ≠ 0)
    (hd : A 1 1 ≠ 0) (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)) (hdet : A.det ≠ 0)
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_lowerLeft A hc hA ha hd hdet R hloc
    (hinv.mono fun y hy ↦ ⟨R' (tripleOf y), (hy _).mpr rfl⟩)

end Polynomial

end IntegrableSystems.Simplex.TGL2BirCurveGeneric2
