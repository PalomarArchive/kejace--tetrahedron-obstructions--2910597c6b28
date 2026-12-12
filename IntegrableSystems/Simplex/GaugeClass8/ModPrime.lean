module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic

/-!
# Coprimality of integer polynomials from a certificate modulo a prime

Two integer polynomials `F`, `H` of large degree with large coefficients have no common root in a
field of characteristic zero as soon as they are coprime modulo one prime `p` that does not divide
the leading coefficient of `F`. The certificate is an identity

    S F + T H = 1 + p R        in `ℤ[X]`,

where the cofactors `S`, `T` are computed modulo `p` and so have small coefficients (a Bézout
identity over `ℚ` has cofactors whose size grows with the square of the degree).

`one_add_prime_mul_ne_zero` is the step that uses characteristic zero: if `x` is a root of an
integer polynomial with leading coefficient `c`, so that `c x` is integral over `ℤ`, and `p ∤ c`,
then `1 + p r ≠ 0` for every integer polynomial expression `r` in `x`. Proof: a power `cⁿ` makes
`cⁿ r` integral over `ℤ`; from `1 + p r = 0` the rational number `-cⁿ / p` is integral, hence an
integer, so `p ∣ cⁿ`.

`IntPoly x r` says that `r` is the value at `x` of a polynomial with integer coefficients; the
tactic `int_poly` proves it for an explicit expression.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8

open Polynomial

variable {K : Type*} [Field K]

/-- `r` is the value at `x` of a polynomial with integer coefficients. -/
def IntPoly (x r : K) : Prop := ∃ R : ℤ[X], aeval x R = r

namespace IntPoly

variable {x r s : K}

theorem var (x : K) : IntPoly x x := ⟨X, aeval_X x⟩

theorem one (x : K) : IntPoly x 1 := ⟨1, map_one _⟩

theorem ofNat (x : K) (n : ℕ) [n.AtLeastTwo] : IntPoly x (OfNat.ofNat n) :=
  ⟨(n : ℤ[X]), by rw [map_natCast]; rfl⟩

theorem add (hr : IntPoly x r) (hs : IntPoly x s) : IntPoly x (r + s) := by
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨S, rfl⟩ := hs
  exact ⟨R + S, map_add _ _ _⟩

theorem sub (hr : IntPoly x r) (hs : IntPoly x s) : IntPoly x (r - s) := by
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨S, rfl⟩ := hs
  exact ⟨R - S, map_sub _ _ _⟩

theorem neg (hr : IntPoly x r) : IntPoly x (-r) := by
  obtain ⟨R, rfl⟩ := hr
  exact ⟨-R, map_neg _ _⟩

theorem mul (hr : IntPoly x r) (hs : IntPoly x s) : IntPoly x (r * s) := by
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨S, rfl⟩ := hs
  exact ⟨R * S, map_mul _ _ _⟩

theorem pow (hr : IntPoly x r) (n : ℕ) : IntPoly x (r ^ n) := by
  obtain ⟨R, rfl⟩ := hr
  exact ⟨R ^ n, map_pow _ _ _⟩

end IntPoly

/-- Prove `IntPoly x r` for an explicit polynomial expression `r` in `x` with numeral
coefficients. -/
macro "int_poly" : tactic =>
  `(tactic| repeat' first
    | exact IntPoly.var _
    | exact IntPoly.one _
    | exact IntPoly.ofNat _ _
    | apply IntPoly.add
    | apply IntPoly.sub
    | apply IntPoly.neg
    | apply IntPoly.mul
    | apply IntPoly.pow)

/-- Powers of `c` clear the denominators of an integer polynomial in `x` when `c x` is integral
over `ℤ`. -/
theorem exists_isIntegral_pow_mul {c : ℤ} {x : K} (hx : IsIntegral ℤ ((c : K) * x)) (R : ℤ[X]) :
    ∃ n : ℕ, IsIntegral ℤ ((c : K) ^ n * aeval x R) := by
  have hc : IsIntegral ℤ (c : K) := by
    have := isIntegral_algebraMap (R := ℤ) (A := K) (x := c)
    simpa using this
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨m, hm⟩ := hP
    obtain ⟨n, hn⟩ := hQ
    refine ⟨m + n, ?_⟩
    have e : (c : K) ^ (m + n) * aeval x (P + Q) =
        (c : K) ^ n * ((c : K) ^ m * aeval x P) + (c : K) ^ m * ((c : K) ^ n * aeval x Q) := by
      rw [map_add]
      ring
    rw [e]
    exact ((hc.pow n).mul hm).add ((hc.pow m).mul hn)
  | monomial k a =>
    refine ⟨k, ?_⟩
    have ha : IsIntegral ℤ (a : K) := by
      have := isIntegral_algebraMap (R := ℤ) (A := K) (x := a)
      simpa using this
    have e : (c : K) ^ k * aeval x (monomial k a) = (a : K) * ((c : K) * x) ^ k := by
      rw [aeval_monomial]
      simp only [eq_intCast]
      ring
    rw [e]
    exact ha.mul (hx.pow k)

/-- **Coprimality modulo a prime.** Let `x` be a root of an integer polynomial with leading
coefficient `c` (so that `c x` is integral over `ℤ`), let `p` be a prime not dividing `c`, and let
`r` be an integer polynomial expression in `x`. Then `1 + p r ≠ 0`.

Use: if `S F + T H = 1 + p R` in `ℤ[X]`, then `F` and `H` have no common root in a field of
characteristic zero, provided `p` does not divide the leading coefficient of the factor of `F`
that vanishes. -/
theorem one_add_prime_mul_ne_zero [CharZero K] {p : ℕ} (hp : p.Prime) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) {x r : K} (hx : IsIntegral ℤ ((c : K) * x)) (hr : IntPoly x r) :
    1 + (p : K) * r ≠ 0 := by
  intro h
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨n, hn⟩ := exists_isIntegral_pow_mul hx R
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval : (c : K) ^ n * aeval x R = algebraMap ℚ K (-(c : ℚ) ^ n / p) := by
    have hR : aeval x R = -1 / (p : K) := by
      field_simp
      linear_combination h
    rw [hR]
    simp only [map_div₀, map_neg, map_pow, map_intCast, map_natCast]
    ring
  rw [hval, isIntegral_algebraMap_iff] at hn
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hk' : ((p : ℤ) * k : ℚ) = ((-c ^ n : ℤ) : ℚ) := by
    simp only [eq_intCast] at hk
    rw [hk]
    push_cast
    field_simp
  have hdiv : (p : ℤ) ∣ c ^ n := by
    refine ⟨-k, ?_⟩
    have : (p : ℤ) * k = -c ^ n := by exact_mod_cast hk'
    linarith
  exact hc (Int.Prime.dvd_pow' hp hdiv)

end IntegrableSystems.Simplex.GaugeClass8
