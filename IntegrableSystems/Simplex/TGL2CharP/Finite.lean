module

public import IntegrableSystems.Simplex.TGL2Algebraic.Claim
public import IntegrableSystems.Simplex.TGL2Birational.Claim
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Over a finite field the generic claims are vacuous

`Generically P` asks for a nonzero polynomial outside whose zero set `P` holds. Over a finite
field `K` with `q` elements the nonzero polynomial `X i ^ q - X i` vanishes at every point, so
every property is generic as soon as there is a variable (`generically_of_finite`). Hence
`AlgebraicClaim K n` and `BirationalClaim K n` hold for every finite field and every `n ≥ 1`:
the counterexamples of this directory need an infinite field, and that hypothesis cannot be
dropped.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open MvPolynomial
open IntegrableSystems.Simplex.TGL2Algebraic (Generically AlgebraicClaim)
open IntegrableSystems.Simplex.TGL2Birational (BirationalClaim)

variable {K : Type*} [Field K] [Finite K] {σ : Type*}

/-- Over a finite field every property of points is generic when there is a variable. -/
theorem generically_of_finite (i : σ) (P : (σ → K) → Prop) : Generically P := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  refine ⟨X i ^ Fintype.card K - X i, fun h ↦ ?_, fun x hx ↦ ?_⟩
  · have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (Finsupp.single i (Fintype.card K))) h
    have hne : Finsupp.single i 1 ≠ Finsupp.single i (Fintype.card K) := by
      intro he
      have := congrArg (fun f ↦ f i) he
      simp only [Finsupp.single_eq_same] at this
      omega
    simp [coeff_X_pow, coeff_X, hne] at hc
  · exfalso
    apply hx
    simp [FiniteField.pow_card]

/-- T-GL2-ALG holds, vacuously, over every finite field. -/
theorem algebraicClaim_of_finite {n : ℕ} (hn : 0 < n) : AlgebraicClaim K n :=
  fun _ _ _ _ ↦ generically_of_finite ((0 : Fin 6), (⟨0, hn⟩ : Fin n)) _

/-- T-GL2-BIR holds, vacuously, over every finite field. -/
theorem birationalClaim_of_finite {n : ℕ} (hn : 0 < n) : BirationalClaim K n :=
  fun _ _ _ _ _ _ ↦ generically_of_finite ((0 : Fin 6), (⟨0, hn⟩ : Fin n)) _

end IntegrableSystems.Simplex.TGL2CharP
