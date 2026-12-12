module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.Steps

/-!
# Generic T-GL2-BIR for the lower-triangular curve families `[[a(t), 0], [c₁ t + c₀, δ]]`

This file proves the conclusion of `TGL2Birational.BirationalClaim K 1` for every polynomial
family on the affine line of the form

    A(t) = [[a(t), 0], [c₁ t + c₀, δ]],     a ∈ K[t] nonzero, c₁ ≠ 0, δ ≠ 0,

over every infinite field `K`, from generic forward uniqueness alone
(`generically_tetrahedron`). Sergeev's case (γ), `[[t, 0], [1 - t, 1]]`, is the instance
`a = t`, `c₁ = -1`, `c₀ = 1`, `δ = 1` (`generically_tetrahedron_sergeevGamma`). The local map `R`
is arbitrary outside the generic set where the hypothesis holds.

Proof.

1. Entries `(1,0)`, `(2,0)`, `(2,1)` of the local equation (`entries`) determine the output
   as the explicit map `localMap` wherever `a(v) ≠ 0` (`eq_localMap_of_localEquation`):
   `c(v) = δ a(x) c(y) + c(x) c(z)`, `c(u) a(v) = a(z) c(x)`, `w = z`.
2. `invMap` is an explicit right inverse of `localMap` (`localMap_invMap`).
3. Hence the four step maps of `localMap` are dominant (`dominant_of_rightInverse`), and so are
   those of `R`, which agree with them generically (`dominantSteps`).
4. `generically_tetrahedron_of_last_star` (`Steps.lean`): the lower-right entry `δ` never
   vanishes and the lower-left entry `c₁ t + c₀` separates labels.

The theorem uses neither generic reverse uniqueness nor characteristic zero. It does not assert
that the hypothesis is satisfiable for a given `a`; for `a = t` it is (Sergeev (γ)).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock)

variable {K : Type*} [Field K]

section Labels

/-- The label with scalar coordinate `t`. -/
def lbl (t : K) : Fin 1 → K := fun _ ↦ t

omit [Field K] in
theorem lbl_zero (p : Fin 1 → K) : lbl (p 0) = p := funext fun l ↦ by fin_cases l; rfl

variable (c₁ c₀ : K)

/-- The lower-left entry `c(t) = c₁ t + c₀`. -/
def cv (p : Fin 1 → K) : K := c₁ * p 0 + c₀

/-- The inverse of `c`. -/
def cinv (r : K) : Fin 1 → K := lbl ((r - c₀) / c₁)

variable {c₁ c₀}

theorem cv_cinv (hc : c₁ ≠ 0) (r : K) : cv c₁ c₀ (cinv c₁ c₀ r) = r := by
  simp only [cv, cinv, lbl]
  field_simp
  ring

theorem cinv_cv (hc : c₁ ≠ 0) (p : Fin 1 → K) : cinv c₁ c₀ (cv c₁ c₀ p) = p := by
  rw [cinv, cv, add_sub_cancel_right, mul_div_cancel_left₀ _ hc, lbl_zero]

theorem cv_injective (hc : c₁ ≠ 0) {p p' : Fin 1 → K} (h : cv c₁ c₀ p = cv c₁ c₀ p') :
    p = p' := by
  rw [← cinv_cv hc p, h, cinv_cv hc]

end Labels

variable (a : MvPolynomial (Fin 1) K) (c₁ c₀ δ : K)

/-- The upper-left entry `a(t)`. -/
def av (p : Fin 1 → K) : K := eval p a

/-- The block `[[a(t), 0], [c₁ t + c₀, δ]]`. -/
def block (p : Fin 1 → K) : Matrix (Fin 2) (Fin 2) K := !![av a p, 0; cv c₁ c₀ p, δ]

/-- The polynomial family `[[a, 0], [c₁ X + c₀, δ]]`. -/
noncomputable def polyBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K) :=
  !![a, 0; C c₁ * X 0 + C c₀, C δ]

theorem evalBlock_polyBlock (p : Fin 1 → K) :
    evalBlock (polyBlock a c₁ c₀ δ) p = block a c₁ c₀ δ p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, polyBlock, block, av, cv]

/-- `c(v)` for the middle output `v`. -/
def vval (q : Triple (Fin 1 → K)) : K :=
  δ * av a q.1 * cv c₁ c₀ q.2.1 + cv c₁ c₀ q.1 * cv c₁ c₀ q.2.2

/-- The explicit local map. -/
def localMap (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (cinv c₁ c₀ (av a q.2.2 * cv c₁ c₀ q.1 / av a (cinv c₁ c₀ (vval a c₁ c₀ δ q))),
    cinv c₁ c₀ (vval a c₁ c₀ δ q), q.2.2)

/-- The first input recovered from an output. -/
def xval (q : Triple (Fin 1 → K)) : Fin 1 → K :=
  cinv c₁ c₀ (cv c₁ c₀ q.1 * av a q.2.1 / av a q.2.2)

/-- The explicit inverse local map. -/
def invMap (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (xval a c₁ c₀ q,
    cinv c₁ c₀ ((cv c₁ c₀ q.2.1 - cv c₁ c₀ (xval a c₁ c₀ q) * cv c₁ c₀ q.2.2) /
      (δ * av a (xval a c₁ c₀ q))), q.2.2)

variable {a c₁ c₀ δ}

/-- Three entries of the local equation. -/
theorem entries {q q' : Triple (Fin 1 → K)} (h : LocalEquation (block a c₁ c₀ δ) q q') :
    cv c₁ c₀ q'.1 * av a q'.2.1 = av a q.2.2 * cv c₁ c₀ q.1 ∧
      cv c₁ c₀ q'.2.1 = vval a c₁ c₀ δ q ∧ δ * cv c₁ c₀ q'.2.2 = δ * cv c₁ c₀ q.2.2 := by
  have e10 := congrFun (congrFun h 1) 0
  have e20 := congrFun (congrFun h 2) 0
  have e21 := congrFun (congrFun h 2) 1
  simp [emb12, emb13, emb23, block, Matrix.mul_apply, Fin.sum_univ_succ] at e10 e20 e21
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e10
  · simp only [vval]
    linear_combination e20
  · linear_combination e21

/-- Away from `a(v) = 0` the local equation has at most the output `localMap q`. -/
theorem eq_localMap_of_localEquation (hc : c₁ ≠ 0) (hδ : δ ≠ 0) {q q' : Triple (Fin 1 → K)}
    (h : LocalEquation (block a c₁ c₀ δ) q q')
    (hv : av a (cinv c₁ c₀ (vval a c₁ c₀ δ q)) ≠ 0) : q' = localMap a c₁ c₀ δ q := by
  obtain ⟨e1, e2, e3⟩ := entries h
  have hv' : q'.2.1 = cinv c₁ c₀ (vval a c₁ c₀ δ q) := by rw [← e2, cinv_cv hc]
  have hw : q'.2.2 = q.2.2 := cv_injective hc (mul_left_cancel₀ hδ e3)
  have hu : q'.1 = cinv c₁ c₀ (av a q.2.2 * cv c₁ c₀ q.1 /
      av a (cinv c₁ c₀ (vval a c₁ c₀ δ q))) := by
    rw [← hv']
    rw [← hv'] at hv
    rw [← eq_div_of_mul_eq hv e1, cinv_cv hc]
  exact Prod.ext hu (Prod.ext hv' hw)

theorem vval_invMap (hδ : δ ≠ 0) (hc : c₁ ≠ 0) (q : Triple (Fin 1 → K))
    (hx : av a (xval a c₁ c₀ q) ≠ 0) :
    vval a c₁ c₀ δ (invMap a c₁ c₀ δ q) = cv c₁ c₀ q.2.1 := by
  simp only [vval, invMap, cv_cinv hc]
  field_simp
  ring

/-- `invMap` is a right inverse of `localMap` where `a(v)`, `a(w)` and `a` at the recovered
first input do not vanish. -/
theorem localMap_invMap (hδ : δ ≠ 0) (hc : c₁ ≠ 0) (q : Triple (Fin 1 → K))
    (hw : av a q.2.2 ≠ 0) (hv : av a q.2.1 ≠ 0) (hx : av a (xval a c₁ c₀ q) ≠ 0) :
    localMap a c₁ c₀ δ (invMap a c₁ c₀ δ q) = q := by
  have e := vval_invMap hδ hc q hx
  simp only [localMap, e, cinv_cv hc]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  change cinv c₁ c₀ (av a q.2.2 * cv c₁ c₀ (xval a c₁ c₀ q) / av a q.2.1) = q.1
  rw [xval, cv_cinv hc]
  field_simp
  exact cinv_cv hc q.1

section Coordinates

variable {σ : Type*} {E : MvPolynomial σ K}

variable (a c₁ c₀)

theorem ratOn_cv {f : (σ → K) → (Fin 1 → K)} (hf : RatOn E fun s ↦ f s 0) :
    RatOn E fun s ↦ cv c₁ c₀ (f s) :=
  ((RatOn.const c₁).mul hf).add (RatOn.const c₀)

theorem ratOn_av {f : (σ → K) → (Fin 1 → K)} (hf : ∀ l, RatOn E fun s ↦ f s l) :
    RatOn E fun s ↦ av a (f s) :=
  RatOn.eval_comp hf a

theorem ratOn_cinv {r : (σ → K) → K} (hr : RatOn E r) (l : Fin 1) :
    RatOn E fun s ↦ cinv c₁ c₀ (r s) l :=
  (hr.sub (RatOn.const c₀)).div_const c₁

theorem exists_poly {f : (σ → K) → K} (h : RatOn (1 : MvPolynomial σ K) f) :
    ∃ N : MvPolynomial σ K, ∀ s, f s = eval s N := by
  obtain ⟨N, k, hN⟩ := h
  exact ⟨N, fun s ↦ by simpa using hN s (by simp)⟩

end Coordinates

section Dominance

/-- The triangle `(i, j, k)` of a coordinate state. -/
def qx (i j k : Fin 6) (x : Fin 6 × Fin 1 → K) : Triple (Fin 1 → K) :=
  readTriple (stateOf x) i j k

theorem ratOn_qx {E : MvPolynomial (Fin 6 × Fin 1) K} (i j k : Fin 6) (l : Fin 1) :
    (RatOn E fun x ↦ (qx i j k x).1 l) ∧ (RatOn E fun x ↦ (qx i j k x).2.1 l) ∧
      (RatOn E fun x ↦ (qx i j k x).2.2 l) :=
  ⟨RatOn.coord (i, l), RatOn.coord (j, l), RatOn.coord (k, l)⟩

theorem ratOn_vval {E : MvPolynomial (Fin 6 × Fin 1) K} (i j k : Fin 6) :
    RatOn E fun x ↦ vval a c₁ c₀ δ (qx i j k x) :=
  (((RatOn.const δ).mul (ratOn_av a fun l ↦ (ratOn_qx i j k l).1)).mul
    (ratOn_cv c₁ c₀ (ratOn_qx i j k 0).2.1)).add
    ((ratOn_cv c₁ c₀ (ratOn_qx i j k 0).1).mul (ratOn_cv c₁ c₀ (ratOn_qx i j k 0).2.2))

/-- The denominator `a(v)` of `localMap` on the triangle `(i, j, k)`, as a polynomial. -/
theorem exists_den (i j k : Fin 6) : ∃ EA : MvPolynomial (Fin 6 × Fin 1) K, ∀ x,
    av a (cinv c₁ c₀ (vval a c₁ c₀ δ (qx i j k x))) = eval x EA :=
  exists_poly (ratOn_av a (ratOn_cinv c₁ c₀ (ratOn_vval i j k)))

theorem ratOn_stepC_localMap {EA : MvPolynomial (Fin 6 × Fin 1) K} {i j k : Fin 6}
    (hEA : ∀ x, av a (cinv c₁ c₀ (vval a c₁ c₀ δ (qx i j k x))) = eval x EA)
    (p : Fin 6 × Fin 1) : RatOn EA fun x ↦ stepC (localMap a c₁ c₀ δ) i j k x p := by
  obtain ⟨m, l⟩ := p
  simp only [stepC, coordsOf, onTriple_apply]
  split_ifs
  · exact (ratOn_qx i j k l).2.2
  · exact ratOn_cinv c₁ c₀ (ratOn_vval i j k) l
  · refine ratOn_cinv c₁ c₀ (((ratOn_av a fun l ↦ (ratOn_qx i j k l).2.2).mul
      (ratOn_cv c₁ c₀ (ratOn_qx i j k 0).1)).div_self.congr fun x ↦ ?_) l
    simp only [qx] at hEA
    rw [← hEA x]
    rfl
  · exact RatOn.coord (m, l)

variable [Infinite K]

theorem exists_label (ha : a ≠ 0) : ∃ ρ : Fin 1 → K, av a ρ ≠ 0 :=
  (TGL2Algebraic.Generically.exists_point (generically_eval_ne_zero ha))

/-- The generic right inverse of the step map of `localMap`. -/
theorem generically_rightInverse (ha : a ≠ 0) (hc : c₁ ≠ 0) (hδ : δ ≠ 0)
    {EA : MvPolynomial (Fin 6 × Fin 1) K} {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hEA : ∀ x, av a (cinv c₁ c₀ (vval a c₁ c₀ δ (qx i j k x))) = eval x EA) :
    Generically fun t ↦ eval (stepC (invMap a c₁ c₀ δ) i j k t) EA ≠ 0 ∧
      stepC (localMap a c₁ c₀ δ) i j k (stepC (invMap a c₁ c₀ δ) i j k t) = t := by
  obtain ⟨Pw, hPw⟩ := exists_poly
    (ratOn_av a (E := (1 : MvPolynomial (Fin 6 × Fin 1) K)) fun l ↦ (ratOn_qx i j k l).2.2)
  obtain ⟨Pv, hPv⟩ := exists_poly
    (ratOn_av a (E := (1 : MvPolynomial (Fin 6 × Fin 1) K)) fun l ↦ (ratOn_qx i j k l).2.1)
  obtain ⟨NX, kX, hNX⟩ : RatOn Pw fun t ↦ av a (xval a c₁ c₀ (qx i j k t)) := by
    refine ratOn_av a fun l ↦ ratOn_cinv c₁ c₀ ((((ratOn_cv c₁ c₀ (ratOn_qx i j k 0).1).mul
      (ratOn_av a fun l ↦ (ratOn_qx i j k l).2.1)).div_self).congr fun t ↦ ?_) l
    rw [← hPw t]
  obtain ⟨ρ, hρ⟩ := exists_label ha
  have hq : qx i j k (fun p ↦ ρ p.2) = (ρ, ρ, ρ) := rfl
  have hxρ : xval a c₁ c₀ (ρ, ρ, ρ) = ρ := by
    simp only [xval]
    rw [mul_div_cancel_right₀ _ hρ, cinv_cv hc]
  have hF : Pw * Pv * NX ≠ 0 := by
    intro h0
    have e := congrArg (eval (fun p : Fin 6 × Fin 1 ↦ ρ p.2)) h0
    have hw := hPw (fun p ↦ ρ p.2)
    have hv := hPv (fun p ↦ ρ p.2)
    have hN := hNX (fun p ↦ ρ p.2) (by rw [← hw, hq]; exact hρ)
    simp only [hq, hxρ] at hw hv hN
    rw [← hw] at hN
    simp only [map_mul, map_zero, ← hw, ← hv] at e
    have hN0 : eval (fun p : Fin 6 × Fin 1 ↦ ρ p.2) NX = 0 := by
      simpa [hρ] using e
    rw [hN0, zero_div] at hN
    exact hρ hN
  refine ⟨Pw * Pv * NX, hF, fun t ht ↦ ?_⟩
  simp only [map_mul] at ht
  have hw : av a (qx i j k t).2.2 ≠ 0 := by
    rw [hPw t]; exact left_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have hv : av a (qx i j k t).2.1 ≠ 0 := by
    rw [hPv t]; exact right_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have hx : av a (xval a c₁ c₀ (qx i j k t)) ≠ 0 := by
    have h' := hNX t (by rw [← hPw t]; exact hw)
    beta_reduce at h'
    rw [h']
    exact div_ne_zero (right_ne_zero_of_mul ht) (pow_ne_zero _ (by rw [← hPw t]; exact hw))
  have hr : qx i j k (stepC (invMap a c₁ c₀ δ) i j k t) = invMap a c₁ c₀ δ (qx i j k t) :=
    onTriple_read _ i j k _ hij hik hjk
  have hinv := localMap_invMap hδ hc (qx i j k t) hw hv hx
  refine ⟨?_, ?_⟩
  · rw [← hEA, hr, vval_invMap hδ hc _ hx, cinv_cv hc]
    exact hv
  · exact congrArg coordsOf (onTriple_onTriple _ _ i j k (stateOf t) hij hik hjk hinv)

/-- The step map of `localMap` on a triangle is dominant. -/
theorem dominant_stepC_localMap (ha : a ≠ 0) (hc : c₁ ≠ 0) (hδ : δ ≠ 0) {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Dominant (stepC (localMap a c₁ c₀ δ) i j k) := by
  obtain ⟨EA, hEA⟩ := exists_den (a := a) (c₁ := c₁) (c₀ := c₀) (δ := δ) i j k
  exact dominant_of_rightInverse EA (ratOn_stepC_localMap hEA)
    (generically_rightInverse ha hc hδ hij hik hjk hEA)

/-- **The step maps of `R` are dominant.** `R` is any map whose local iff holds generically. -/
theorem dominant_stepC (ha : a ≠ 0) (hc : c₁ ≠ 0) (hδ : δ ≠ 0)
    (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (block a c₁ c₀ δ) (tripleOf y) q' ↔ q' = R (tripleOf y))
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Dominant (stepC R i j k) := by
  obtain ⟨EA, hEA⟩ := exists_den (a := a) (c₁ := c₁) (c₀ := c₀) (δ := δ) i j k
  have hΨ := generically_rightInverse ha hc hδ hij hik hjk hEA
  have hEA0 : EA ≠ 0 := by
    obtain ⟨t, ht, -⟩ := hΨ.exists_point
    rintro rfl
    exact ht (map_zero _)
  refine (dominant_stepC_localMap (c₀ := c₀) ha hc hδ hij hik hjk).congr
    (((generically_comp_injective _ (triEmb_injective hij hik hjk) hloc).and
      (generically_eval_ne_zero hEA0)).mono fun x hx ↦ ?_)
  have hRq : R (qx i j k x) = localMap a c₁ c₀ δ (qx i j k x) :=
    eq_localMap_of_localEquation hc hδ ((hx.1 _).mpr rfl) (by rw [hEA x]; exact hx.2)
  simp only [qx] at hRq
  simp only [stepC, onTriple, hRq]

theorem dominantSteps (ha : a ≠ 0) (hc : c₁ ≠ 0) (hδ : δ ≠ 0)
    (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (block a c₁ c₀ δ) (tripleOf y) q' ↔ q' = R (tripleOf y)) :
    DominantSteps R :=
  ⟨dominant_stepC ha hc hδ R hloc (by decide) (by decide) (by decide),
    dominant_stepC ha hc hδ R hloc (by decide) (by decide) (by decide),
    dominant_stepC ha hc hδ R hloc (by decide) (by decide) (by decide),
    dominant_stepC ha hc hδ R hloc (by decide) (by decide) (by decide)⟩

end Dominance

section Main

variable [Infinite K]

/-- **Generic T-GL2-BIR for the lower-triangular curve families.** Over an infinite field,
let `a ∈ K[t]` be nonzero, `c₁ ≠ 0` and `δ ≠ 0`. If the original local equation of the
polynomial family `[[a, 0], [c₁ t + c₀, δ]]` on the affine line has, for generic input,
exactly the output `R`, then `R` satisfies the tetrahedron equation at a generic state. -/
theorem generically_tetrahedron (ha : a ≠ 0) (hc : c₁ ≠ 0) (hδ : δ ≠ 0)
    (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock a c₁ c₀ δ)) (tripleOf y) q' ↔
        q' = R (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hB : evalBlock (polyBlock a c₁ c₀ δ) = block a c₁ c₀ δ := funext (evalBlock_polyBlock a c₁ c₀ δ)
  rw [hB] at hloc
  refine generically_tetrahedron_of_last_star (block a c₁ c₀ δ)
    (dominantSteps ha hc hδ R hloc) hloc (fun _ ↦ by simpa [block] using hδ)
    (fun p p' h ↦ cv_injective hc (by simpa [block] using h))
    ((generically_eval_ne_zero ha).mono fun p hp ↦ ?_)
  simp only [block, Matrix.det_fin_two_of, zero_mul, sub_zero, av]
  exact mul_ne_zero hp hδ

/-- The conclusion of `TGL2Birational.BirationalClaim K 1` for these families: generic
reverse uniqueness is not needed. -/
theorem birationalClaim_conclusion (ha : a ≠ 0) (hc : c₁ ≠ 0) (hδ : δ ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (_hdet : (polyBlock a c₁ c₀ δ).det ≠ 0)
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock a c₁ c₀ δ)) (tripleOf y) q' ↔
        q' = R (tripleOf y))
    (_hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock (polyBlock a c₁ c₀ δ)) q (tripleOf y) ↔
        q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron ha hc hδ R hloc

/-- Sergeev's case (γ), `[[t, 0], [1 - t, 1]]`, in the generic form. -/
theorem generically_tetrahedron_sergeevGamma (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock (X 0) (-1) 1 1)) (tripleOf y) q' ↔
        q' = R (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron (X_ne_zero 0) (neg_ne_zero.mpr one_ne_zero) one_ne_zero R hloc

end Main

end IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular
