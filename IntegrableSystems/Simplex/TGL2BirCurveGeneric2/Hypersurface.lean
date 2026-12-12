module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.Dominance
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Polynomial images of hypersurfaces lie in hypersurfaces

`exists_vanishing`: for a polynomial map `L : K^σ → K^σ` (`σ` finite, `K` any field) and a
nonzero polynomial `P`, there is a nonzero polynomial `Q` with `Q (L s) = 0` whenever
`P s = 0`. Proof: the `|σ| + 1` polynomials `P, L₁, …, L_σ` are algebraically dependent over `K`
(the transcendence degree of `K[σ]` is `|σ|`), say `F (P, L) = 0` with `F ≠ 0`. Write `F` as a
polynomial in its first variable over `K[σ]` and divide out the largest power of `P` that
divides the substituted polynomial; its constant term `Q (L)` is then divisible by `P`.

`dominant_of_comp_eq`: if a polynomial map `Λ` composed with a map `Φ` agrees generically with a
dominant map `Γ`, then `Φ` is dominant. `Φ` is an arbitrary function. This is how a generic
inverse of a rational map, which need not be rational, is shown to be dominant
(`UpperRight.lean`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric2

open MvPolynomial
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric (Dominant)

variable {σ K : Type*} [Field K]

/-- Evaluation of a substitution. -/
theorem eval_aeval (L : σ → MvPolynomial σ K) (Q : MvPolynomial σ K) (s : σ → K) :
    eval s (aeval L Q) = eval (fun j ↦ eval s (L j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- Substitution into a polynomial in one extra variable, through `optionEquivLeft`. -/
theorem aeval_option (L : σ → MvPolynomial σ K) (P : MvPolynomial σ K)
    (F : MvPolynomial (Option σ) K) :
    aeval (fun o : Option σ ↦ o.elim P L) F =
      ((optionEquivLeft K σ F).map (aeval L).toRingHom).eval P := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp =>
    cases o with
    | none =>
      rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, aeval_X,
        optionEquivLeft_X_none, Polynomial.map_X, Polynomial.eval_X]
      rfl
    | some i =>
      rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, aeval_X,
        optionEquivLeft_X_some, Polynomial.map_C, Polynomial.eval_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl

/-- `|σ| + 1` polynomials in `σ` variables are algebraically dependent. -/
theorem not_algebraicIndependent [Fintype σ] (L : σ → MvPolynomial σ K) (P : MvPolynomial σ K) :
    ¬ AlgebraicIndependent K (fun o : Option σ ↦ o.elim P L) := by
  intro h
  have h1 := h.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Cardinal.lift_natCast] at h1
  exact absurd (Nat.cast_le.mp h1) (by omega)

/-- **The polynomial image of a hypersurface lies in a hypersurface.** -/
theorem exists_vanishing [Fintype σ] (L : σ → MvPolynomial σ K) {P : MvPolynomial σ K}
    (hP : P ≠ 0) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ ∀ s, eval s P = 0 → eval (fun j ↦ eval s (L j)) Q = 0 := by
  obtain ⟨F, hF0, hF⟩ : ∃ F, aeval (fun o : Option σ ↦ o.elim P L) F = 0 ∧ F ≠ 0 := by
    have := not_algebraicIndependent L P
    rw [algebraicIndependent_iff] at this
    push Not at this
    exact this
  have hf0 : optionEquivLeft K σ F ≠ 0 := by
    rwa [ne_eq, EmbeddingLike.map_eq_zero_iff]
  rw [aeval_option] at hF0
  set f := optionEquivLeft K σ F with hf
  set g := f.map (aeval L).toRingHom with hg
  have hcoeff (k : ℕ) : g.coeff k = aeval L (f.coeff k) := by
    rw [hg, Polynomial.coeff_map]
    rfl
  by_cases hA : ∃ k, f.coeff k ≠ 0 ∧ aeval L (f.coeff k) = 0
  · obtain ⟨k, hk, hk0⟩ := hA
    refine ⟨f.coeff k, hk, fun s _ ↦ ?_⟩
    rw [← eval_aeval, hk0, map_zero]
  · push Not at hA
    have hg0 : g ≠ 0 := by
      obtain ⟨k, hk⟩ : ∃ k, f.coeff k ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hf0 (Polynomial.ext fun k ↦ by rw [hc k, Polynomial.coeff_zero])
      intro hg'
      have e := hcoeff k
      rw [hg', Polynomial.coeff_zero] at e
      exact hA k hk e.symm
    obtain ⟨r, hr⟩ : Polynomial.X ^ g.natTrailingDegree ∣ g :=
      Polynomial.X_pow_dvd_iff.mpr fun d hd ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    have hm : g.coeff g.natTrailingDegree = r.coeff 0 := by
      have e := Polynomial.coeff_X_pow_mul r g.natTrailingDegree 0
      rw [zero_add, ← hr] at e
      exact e
    have hev : r.eval P = 0 := by
      have e := hF0
      rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hP)
    have hdvd : P ∣ g.coeff g.natTrailingDegree := by
      have e := Polynomial.sub_dvd_eval_sub P 0 r
      rw [sub_zero, hev, ← Polynomial.coeff_zero_eq_eval_zero, zero_sub, dvd_neg] at e
      rw [hm]
      exact e
    have hgm : g.coeff g.natTrailingDegree ≠ 0 :=
      mt Polynomial.trailingCoeff_eq_zero.mp hg0
    refine ⟨f.coeff g.natTrailingDegree, fun h0 ↦ hgm (by rw [hcoeff, h0, map_zero]),
      fun s hs ↦ ?_⟩
    obtain ⟨t, ht⟩ := hdvd
    rw [← eval_aeval, ← hcoeff, ht, map_mul, hs, zero_mul]

/-- **Dominance through a polynomial factor.** If `Λ` is a polynomial map, `Γ` is dominant
and `Λ ∘ Φ = Γ` generically, then `Φ` is dominant. `Φ` is an arbitrary function. -/
theorem dominant_of_comp_eq [Fintype σ] {Φ Λ Γ : (σ → K) → (σ → K)}
    (Lp : σ → MvPolynomial σ K) (hΛ : ∀ x j, Λ x j = eval x (Lp j)) (hΓ : Dominant Γ)
    (h : Generically fun x ↦ Λ (Φ x) = Γ x) : Dominant Φ := by
  intro P hP
  obtain ⟨Q, hQ, hQP⟩ := exists_vanishing Lp hP
  refine ((hΓ Q hQ).and h).mono fun x hx hPx ↦ hx.1 ?_
  have e := hQP (Φ x) hPx
  have hl : (fun j ↦ eval (Φ x) (Lp j)) = Γ x := by
    funext j
    rw [← hΛ, hx.2]
  rwa [hl] at e

end IntegrableSystems.Simplex.TGL2BirCurveGeneric2
