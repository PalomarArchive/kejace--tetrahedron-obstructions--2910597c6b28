module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

/-!
# Elementary tools for the characteristic-free tetrahedron counterexamples

The witness files of `TGL2CharP` check every local step of a tetrahedron path by exact
polynomial identities in a few parameters of the field `K` (an inverse `u` of an integer, a
free element `t` and an inverse `v` of a polynomial in `t`), with explicit certificates for
`linear_combination`. Nothing there uses the characteristic beyond the stated hypotheses
`N * u = 1`, `p = 0` or `D t * v = 1`.

* `ne_zero_of_mul_eq_one`: nonvanishing is checked by exhibiting an inverse.
* `exists_eval_ne_zero`: over an infinite field a nonzero polynomial has a non-root.
* `ringChar_mem_of_dvd`: if `n = 0` in `K` for a squarefree `n`, then `ringChar K` is one of
  its prime factors.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open Polynomial

variable {K : Type*} [Field K]

/-- An element with a right inverse is nonzero. -/
theorem ne_zero_of_mul_eq_one {a : K} (b : K) (h : a * b = 1) : a ≠ 0 :=
  left_ne_zero_of_mul_eq_one h

/-- Over an infinite field a nonzero polynomial does not vanish everywhere. -/
theorem exists_eval_ne_zero [Infinite K] {f : K[X]} (hf : f ≠ 0) : ∃ t, f.eval t ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (Polynomial.funext fun t ↦ by rw [h t, eval_zero])

/-- If `ringChar K` divides `210 = 2 * 3 * 5 * 7`, it is `2`, `3`, `5` or `7`. -/
theorem ringChar_cases_210 (h : ((210 : ℕ) : K) = 0) :
    ringChar K = 2 ∨ ringChar K = 3 ∨ ringChar K = 5 ∨ ringChar K = 7 := by
  have hd : ringChar K ∣ 2 * 3 * 5 * 7 := (ringChar.spec K 210).mp h
  have hp : (ringChar K).Prime := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · exact hp
    · rw [h0] at hd
      norm_num at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h7
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h5
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7)))

/-- In characteristic `p` the numeral `p` vanishes. -/
theorem natCast_ringChar_eq_zero {p : ℕ} (h : ringChar K = p) : (p : K) = 0 := by
  rw [← h]
  exact ringChar.Nat.cast_ringChar

end IntegrableSystems.Simplex.TGL2CharP
