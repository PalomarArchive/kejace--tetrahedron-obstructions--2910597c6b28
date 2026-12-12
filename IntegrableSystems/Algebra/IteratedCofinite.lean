module

public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.Cofinite

/-!
# Polynomial exceptional sets and iterated cofinite quantifiers

A nonzero multivariate polynomial is nonzero for iterated cofinitely many labels.
This statement concerns the exceptional polynomial only; functions later evaluated
at those labels need not be rational or continuous.
-/

@[expose] public section

namespace IntegrableSystems.IteratedCofinite

open Filter MvPolynomial

variable {K : Type*}

/-- Cofinite quantification of a finite tuple, from its last coordinate to its first. -/
def Holds : (n : ℕ) → ((Fin n → K) → Prop) → Prop
  | 0, P => P Fin.elim0
  | n + 1, P => Holds n (fun xs ↦ ∀ᶠ x in cofinite, P ((fun i ↦ Fin.cases x xs i)))

/-- Iterated cofinite quantification respects implication. -/
theorem mono {n : ℕ} {P Q : (Fin n → K) → Prop} (h : Holds n P)
    (hpq : ∀ x, P x → Q x) : Holds n Q := by
  induction n with
  | zero => exact hpq _ h
  | succ n ih => exact ih h (fun xs hx ↦ hx.mono fun x hpx ↦ hpq _ hpx)

/-- Iterated cofinite assertions can be imposed simultaneously. -/
theorem and {n : ℕ} {P Q : (Fin n → K) → Prop} (hp : Holds n P) (hq : Holds n Q) :
    Holds n (fun x ↦ P x ∧ Q x) := by
  induction n with
  | zero => exact ⟨hp, hq⟩
  | succ n ih => exact (show Holds n _ from mono (ih hp hq) (fun _ h ↦ h.1.and h.2))

/-- Cofinitely many choices in each coordinate retain any cofinite label domain. -/
theorem all_mem {n : ℕ} (s : Set K) (hs : s ∈ (cofinite : Filter K)) :
    Holds n (fun x ↦ ∀ i, x i ∈ s) := by
  induction n with
  | zero => exact (show ∀ i : Fin 0, _ from fun i ↦ Fin.elim0 i)
  | succ n ih => exact (show Holds n _ from
      mono ih (fun _ h ↦ Filter.Eventually.mono hs fun _ hx ↦ Fin.cases hx h))

/-- Every nonzero polynomial avoids zero under the iterated cofinite quantifiers. -/
theorem polynomial_ne_zero [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    Holds n (fun x ↦ eval x p ≠ 0) := by
  induction n with
  | zero =>
    rw [p.eq_C_of_isEmpty] at hp ⊢
    simpa only [Holds, eval_C, ne_eq, C_eq_zero] using hp
  | succ n ih =>
    let q := finSuccEquiv K n p
    have hq : q ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hp
    change Holds n (fun xs ↦ ∀ᶠ x in cofinite, eval ((fun i ↦ Fin.cases x xs i)) p ≠ 0)
    refine mono (ih q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)) ?_
    intro xs hlead
    have hm : q.map (eval xs) ≠ 0 := fun hzero ↦ hlead (by
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] using
        congrArg (fun r : Polynomial K ↦ r.coeff q.natDegree) hzero)
    convert Polynomial.eventually_eval_ne_zero_cofinite hm using 1
    funext x
    simpa only [← Polynomial.eval₂_at_apply, eval_C, Polynomial.eval₂_eq_eval_map,
      q] using
      congrArg (fun z : K ↦ z ≠ 0)
        (eval_polynomial_eval_finSuccEquiv (x := xs) p (C x)).symm

end IntegrableSystems.IteratedCofinite
