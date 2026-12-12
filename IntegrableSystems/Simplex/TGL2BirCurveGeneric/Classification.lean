module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Polynomial.Tower

/-!
# A rational local map forces the lower-left entry of a curve family to have degree at most one

Let `A(t) = [[a(t), b(t)], [c(t), d(t)]]` be a polynomial family on the affine line. Entry `(3,1)`
of the original local equation `A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)` reads

    c(v) = a(x) d(z) c(y) + c(x) c(z)                                      (`entry_three_one`)

and entry `(1,3)` reads `b(y) = a(u) d(w) b(v) + b(u) b(w)` (`entry_one_three`). Fix the outer
inputs `x, z`. If the middle output `v` is a rational function `V(y)` of the middle input, then
`c(V) = α c + β` in `K(y)` with `α = a(x) d(z)`, `β = c(x) c(z)`. This file proves, over every
field of characteristic zero:

* `exists_polynomial_of_aeval`: if `c` is nonconstant and `c(V)` is a polynomial, then `V` is a
  polynomial (`K[y]` is integrally closed);
* `eq_of_comp`: if `deg c ≥ 2`, `α ≠ 0` and `c ∘ V = α c + β` for a polynomial `V`, then
  `β = c(t₀) (1 - α)`, where `t₀` is the root of the `(deg c - 1)`-st derivative of `c`. (`V` has
  degree one and fixes `t₀`.) The point `t₀` depends only on `c`;
* `false_of_generically`: no nonconstant `c` satisfies `c(x) c(z) = κ (1 - a(x) d(z))` at generic
  `(x, z)`;
* `natDegree_le_one_of_rational`: **if for generic `(x, z)` with `a(x) d(z) ≠ 0` the equation
  `c(V) = a(x) d(z) c + c(x) c(z)` has a solution `V ∈ K(y)`, then `deg c ≤ 1`.**

By `entry_three_one`, a local map whose middle output is rational in the middle input for
generic outer inputs (in particular a rational local map) has `deg c ≤ 1` whenever `a ≠ 0` and
`d ≠ 0`. By `entry_one_three` the same argument applied to a rational inverse local map gives
`deg b ≤ 1`. The statement is about rational maps: over a field that is not algebraically closed
a local map can be unique at generic inputs without being rational (over `ℝ` the family
`[[1, 0], [t³, 1]]` has the unique local solution `v = ∛(y³ + x³ z³)`), so the generic
uniqueness hypothesis of `TGL2Birational.BirationalClaim` does not by itself supply the
rationality hypothesis used here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification

open Polynomial
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)

variable {K : Type*} [Field K]

section Entries

open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

variable {X : Type*} (A : X → Matrix (Fin 2) (Fin 2) K)

/-- Entry `(3,1)` of the local equation. -/
theorem entry_three_one {q q' : Triple X} (h : LocalEquation A q q') :
    A q'.2.1 1 0 = A q.1 0 0 * A q.2.2 1 1 * A q.2.1 1 0 + A q.1 1 0 * A q.2.2 1 0 := by
  have e := congrFun (congrFun h 2) 0
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at e
  linear_combination e

/-- Entry `(1,3)` of the local equation. -/
theorem entry_one_three {q q' : Triple X} (h : LocalEquation A q q') :
    A q.2.1 0 1 = A q'.1 0 0 * A q'.2.2 1 1 * A q'.2.1 0 1 + A q'.1 0 1 * A q'.2.2 0 1 := by
  have e := congrFun (congrFun h 0) 2
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at e
  linear_combination -e

end Entries

section Integral

/-- If `c` is nonconstant and `c(V)` is a polynomial for a rational function `V`, then `V` is a
polynomial. -/
theorem exists_polynomial_of_aeval {c : K[X]} (hc : 0 < c.natDegree) {V : RatFunc K}
    {P : K[X]} (h : aeval V c = algebraMap K[X] (RatFunc K) P) :
    ∃ W : K[X], algebraMap K[X] (RatFunc K) W = V ∧ c.comp W = P := by
  set Q : (K[X])[X] := c.map (algebraMap K K[X]) - Polynomial.C P with hQ
  have hroot : aeval V Q = 0 := by
    rw [hQ, map_sub, aeval_map_algebraMap, h, aeval_C, sub_self]
  have hdeg : (Polynomial.C P).degree < (c.map (algebraMap K K[X])).degree := by
    rw [degree_map_eq_of_injective (algebraMap K K[X]).injective]
    exact (degree_C_le).trans_lt (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hc)]
      exact_mod_cast hc)
  have hlead : Q.leadingCoeff = Polynomial.C c.leadingCoeff := by
    rw [hQ, leadingCoeff_sub_of_degree_lt hdeg, leadingCoeff_map_of_injective
      (algebraMap K K[X]).injective]
    rfl
  have hint := isIntegral_leadingCoeff_smul Q V hroot
  rw [hlead] at hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hcm : c.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hc)
  refine ⟨Polynomial.C c.leadingCoeff⁻¹ * y, ?_, ?_⟩
  · rw [map_mul, hy, Algebra.smul_def, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hcm,
      map_one, map_one, one_mul]
  · have e : algebraMap K[X] (RatFunc K) (c.comp (Polynomial.C c.leadingCoeff⁻¹ * y)) =
        algebraMap K[X] (RatFunc K) P := by
      rw [comp_eq_aeval, ← aeval_algebraMap_apply, ← h]
      congr 1
      rw [map_mul, hy, Algebra.smul_def, ← mul_assoc, ← map_mul, ← map_mul,
        inv_mul_cancel₀ hcm, map_one, map_one, one_mul]
    exact IsFractionRing.injective K[X] (RatFunc K) e

end Integral

section Polynomial

variable [CharZero K]

/-- The `(deg c - 1)`-st derivative of `c`. -/
noncomputable def tailDeriv (c : K[X]) : K[X] := derivative^[c.natDegree - 1] c

omit [CharZero K] in
theorem natDegree_tailDeriv_le (c : K[X]) : (tailDeriv c).natDegree ≤ 1 :=
  (natDegree_iterate_derivative c _).trans (by omega)

theorem coeff_one_tailDeriv {c : K[X]} (hc : 0 < c.natDegree) : (tailDeriv c).coeff 1 ≠ 0 := by
  rw [tailDeriv, coeff_iterate_derivative, Nat.add_sub_cancel' hc, nsmul_eq_mul]
  refine mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hc))
  exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))

/-- The root of `tailDeriv c`; for `deg c = m` it is `-c_{m-1} / (m c_m)`. -/
noncomputable def tailRoot (c : K[X]) : K := -(tailDeriv c).coeff 0 / (tailDeriv c).coeff 1

omit [CharZero K] in
theorem tailDeriv_eq (c : K[X]) :
    tailDeriv c = Polynomial.C ((tailDeriv c).coeff 1) * X + Polynomial.C ((tailDeriv c).coeff 0) :=
  eq_X_add_C_of_natDegree_le_one (natDegree_tailDeriv_le c)

/-- `tailRoot c` is the only root of `tailDeriv c`. -/
theorem eval_tailDeriv_eq_zero_iff {c : K[X]} (hc : 0 < c.natDegree) (t : K) :
    (tailDeriv c).eval t = 0 ↔ t = tailRoot c := by
  have h1 := coeff_one_tailDeriv hc
  have e := tailDeriv_eq c
  rw [tailRoot]
  set l1 := (tailDeriv c).coeff 1
  set l0 := (tailDeriv c).coeff 0
  rw [e]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    rw [h]
    field_simp
    ring

omit [CharZero K] in
/-- The chain rule for iterated derivatives along an affine substitution. -/
theorem iterate_derivative_comp_affine (c : K[X]) (p q : K) (k : ℕ) :
    derivative^[k] (c.comp (Polynomial.C p * X + Polynomial.C q)) =
      Polynomial.C (p ^ k) * (derivative^[k] c).comp (Polynomial.C p * X + Polynomial.C q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
      Function.iterate_succ_apply']
    simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, pow_succ, map_mul]
    ring

omit [CharZero K] in
theorem iterate_derivative_affine (c : K[X]) (α β : K) {k : ℕ} (hk : 0 < k) :
    derivative^[k] (Polynomial.C α * c + Polynomial.C β) = Polynomial.C α * derivative^[k] c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, Function.iterate_succ_apply, Function.iterate_succ_apply]
  simp only [derivative_add, derivative_C_mul, derivative_C, add_zero]
  exact iterate_derivative_C_mul _ _ _

/-- **The functional equation `c ∘ V = α c + β`.** If `deg c ≥ 2` and `α ≠ 0`, every polynomial
solution `V` has degree one and fixes `tailRoot c`; hence `β = c(tailRoot c) (1 - α)`. -/
theorem eq_of_comp {c V : K[X]} (hm : 2 ≤ c.natDegree) {α β : K} (hα : α ≠ 0)
    (h : c.comp V = Polynomial.C α * c + Polynomial.C β) :
    β = c.eval (tailRoot c) * (1 - α) := by
  have hc : 0 < c.natDegree := by omega
  have hdegV : V.natDegree = 1 := by
    have e := congrArg natDegree h
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul hα] at e
    have : c.natDegree * V.natDegree = c.natDegree * 1 := by rw [e, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hc this
  obtain ⟨p, q, hV⟩ := exists_eq_X_add_C_of_natDegree_le_one hdegV.le
  have hp : p ≠ 0 := by
    rintro rfl
    rw [hV] at hdegV
    simp at hdegV
  have hk : 0 < c.natDegree - 1 := by omega
  have hd := congrArg (derivative^[c.natDegree - 1]) h
  rw [iterate_derivative_affine c α β hk, hV, iterate_derivative_comp_affine] at hd
  have he := congrArg (eval (tailRoot c)) hd
  simp only [eval_mul, eval_C, eval_comp] at he
  have h0 : (tailDeriv c).eval (tailRoot c) = 0 := (eval_tailDeriv_eq_zero_iff hc _).mpr rfl
  rw [← tailDeriv, h0, mul_zero] at he
  have hfix : (Polynomial.C p * X + Polynomial.C q).eval (tailRoot c) = tailRoot c :=
    (eval_tailDeriv_eq_zero_iff hc _).mp
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hp))
  have hv := congrArg (eval (tailRoot c)) h
  rw [eval_comp, hV, hfix] at hv
  simp only [eval_add, eval_mul, eval_C] at hv
  linear_combination -hv

end Polynomial

section TwoVariables

/-- No nonconstant `c` satisfies `c(x) c(z) = κ (1 - a(x) d(z))` at generic `(x, z)`. -/
theorem false_of_generically [Infinite K] {a c d : K[X]} (hc : 0 < c.natDegree) (κ : K)
    (h : Generically fun pt : Fin 2 → K ↦
      c.eval (pt 0) * c.eval (pt 1) = κ * (1 - a.eval (pt 0) * d.eval (pt 1))) : False := by
  -- the identity holds everywhere
  obtain ⟨G, hG, H⟩ := h
  let P : MvPolynomial (Fin 2) K :=
    aeval (MvPolynomial.X 0) c * aeval (MvPolynomial.X 1) c -
      MvPolynomial.C κ * (1 - aeval (MvPolynomial.X 0) a * aeval (MvPolynomial.X 1) d)
  have hev (pt : Fin 2 → K) (f : K[X]) (i : Fin 2) :
      MvPolynomial.eval pt (aeval (MvPolynomial.X i) f) = f.eval (pt i) := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n r => simp
  have hP (pt : Fin 2 → K) : MvPolynomial.eval pt P =
      c.eval (pt 0) * c.eval (pt 1) - κ * (1 - a.eval (pt 0) * d.eval (pt 1)) := by
    simp only [P, map_sub, map_mul, map_one, MvPolynomial.eval_C, hev]
  have hPG : P * G = 0 := by
    refine MvPolynomial.funext fun pt ↦ ?_
    rw [map_mul, map_zero, hP]
    by_cases hg : MvPolynomial.eval pt G = 0
    · rw [hg, mul_zero]
    · rw [H pt hg, sub_self, zero_mul]
  have hP0 : P = 0 := (mul_eq_zero.mp hPG).resolve_right hG
  have hall (x z : K) : c.eval x * c.eval z = κ * (1 - a.eval x * d.eval z) := by
    have e := congrArg (MvPolynomial.eval ![x, z]) hP0
    rw [hP, map_zero] at e
    simpa using sub_eq_zero.mp e
  -- a nonconstant polynomial takes two values
  have htwo : ∀ r : K, ∃ x, c.eval x ≠ r := by
    intro r
    by_contra hne
    push Not at hne
    have : c - Polynomial.C r = 0 :=
      Polynomial.funext fun x ↦ by simp [hne x]
    rw [sub_eq_zero] at this
    rw [this, natDegree_C] at hc
    exact lt_irrefl 0 hc
  obtain ⟨z₁, -⟩ := htwo 0
  obtain ⟨z₂, hz⟩ := htwo (c.eval z₁)
  by_cases hκ : κ = 0
  · obtain ⟨x, hx⟩ := htwo 0
    have := hall x x
    rw [hκ, zero_mul] at this
    exact hx (mul_self_eq_zero.mp this)
  · have key (x : K) : κ * (d.eval z₂ - d.eval z₁) =
        c.eval x * (c.eval z₁ * d.eval z₂ - c.eval z₂ * d.eval z₁) := by
      have h1 := hall x z₁
      have h2 := hall x z₂
      linear_combination d.eval z₁ * h2 - d.eval z₂ * h1
    obtain ⟨x₁, -⟩ := htwo 0
    obtain ⟨x₂, hx⟩ := htwo (c.eval x₁)
    have hcd : c.eval z₁ * d.eval z₂ - c.eval z₂ * d.eval z₁ = 0 := by
      have e : (c.eval x₂ - c.eval x₁) * (c.eval z₁ * d.eval z₂ - c.eval z₂ * d.eval z₁) = 0 := by
        linear_combination key x₁ - key x₂
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hx)
    have hdd : d.eval z₂ = d.eval z₁ := by
      have e := key x₁
      rw [hcd, mul_zero] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hκ)
    have hd0 : d.eval z₁ = 0 := by
      rw [hdd] at hcd
      have e : (c.eval z₁ - c.eval z₂) * d.eval z₁ = 0 := by linear_combination hcd
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm hz))
    -- now `c(x) c(z₁) = κ` for every `x`, so `c` is constant
    have hconst (x : K) : c.eval x * c.eval z₁ = κ := by
      rw [hall x z₁, hd0, mul_zero, sub_zero, mul_one]
    have hz₁ : c.eval z₁ ≠ 0 := fun h0 ↦ hκ (by rw [← hconst z₁, h0, mul_zero])
    obtain ⟨x, hx'⟩ := htwo (κ / c.eval z₁)
    exact hx' (by rw [← hconst x, mul_div_cancel_right₀ _ hz₁])

end TwoVariables

section Main

variable [CharZero K]

/-- **Rational middle outputs force `deg c ≤ 1`.** Suppose that for generic outer inputs
`(x, z)` we have `a(x) d(z) ≠ 0` and the equation `c(V) = a(x) d(z) c + c(x) c(z)` (entry
`(3,1)` of the local equation, `entry_three_one`) has a solution `V` in `K(y)`. Then `c` has
degree at most one. -/
theorem natDegree_le_one_of_rational (a c d : K[X])
    (h : Generically fun pt : Fin 2 → K ↦ a.eval (pt 0) * d.eval (pt 1) ≠ 0 ∧
      ∃ V : RatFunc K, aeval V c = algebraMap K[X] (RatFunc K)
        (Polynomial.C (a.eval (pt 0) * d.eval (pt 1)) * c +
          Polynomial.C (c.eval (pt 0) * c.eval (pt 1)))) :
    c.natDegree ≤ 1 := by
  by_contra hm
  push Not at hm
  have hc : 0 < c.natDegree := by omega
  refine false_of_generically (a := a) (d := d) hc (c.eval (tailRoot c)) (h.mono fun pt hpt ↦ ?_)
  obtain ⟨hα, V, hV⟩ := hpt
  obtain ⟨W, -, hW⟩ := exists_polynomial_of_aeval hc hV
  exact eq_of_comp hm hα hW

end Main

end IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification
