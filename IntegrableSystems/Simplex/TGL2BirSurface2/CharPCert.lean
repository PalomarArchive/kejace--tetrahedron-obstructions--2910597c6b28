module

public import IntegrableSystems.Simplex.TGL2CharP.Certificates
public import IntegrableSystems.Simplex.TGL2BirSurface2.CharP

/-!
# Certified rational witnesses for `[[p, p - q], [q, 0]]`: every characteristic except 2 and 3

Each certificate below is a Boolean statement about exact rational arithmetic, proved by
kernel evaluation (`decide +kernel`), as in `TGL2CharP/Certificates.lean`: along the two
tetrahedron paths of a rational state all eight local steps have nonzero guard, and every
denominator met (coordinates of inputs and outputs, inverses of the guards, inverse of one
final difference, inverse of the inverse guard at `invPoint`) is accepted by `okPow N k`
("divides `N ^ k`", safe when `N ≠ 0`) or by `okPrime p` ("prime to `p`", safe in
characteristic `p`).

* `cert1`: the characteristic-zero witness of `Witness.lean`, with
  `N₁ = 2 · 3 · 5 · 7 · 11 · 13 · 19 · 23 · 53 · 89 · 491`.
* `cert2`: a second rational witness, with
  `N₂ = 2 · 3 · 5 · 7 · 11 · 17 · 41 · 43 · 61 · 97 · 157 · 211 · 401 · 733 · 919 · 1553 · 5879`.
  Since `gcd (N₁, N₂) = 2310 = 2 · 3 · 5 · 7 · 11`, one of the two applies unless the
  characteristic is `2, 3, 5, 7` or `11`.
* `cert5`, `cert7`, `cert11`: integer witnesses for the characteristics `5, 7, 11`.
* `invPoint = ((2, 1), (1, 2), (3, 1))`: its inverse guard is `4`.

`not_birationalClaim_two_of_ne`: over every infinite field with `2 ≠ 0` and `3 ≠ 0`,
`BirationalClaim K 2` is false. The integer witnesses were found by random search over `GF(p)`
and the second rational witness by a random rational search
(`scripts/cas/tgl2_bir_surface2/charp_J.py`, `pick_witnesses.py`, `cert_check.py`); the searches
are discovery data only.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirSurface2.CharP

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TGL2Birational (BirationalClaim)
open IntegrableSystems.Simplex.TGL2CharP (okPow okPrime okPow_spec okPrime_spec
  natCast_ringChar_eq_zero)

/-- The bad primes of the characteristic-zero witness, multiplied. -/
def N₁ : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 19 * 23 * 53 * 89 * 491

/-- The bad primes of the second rational witness, multiplied. -/
def N₂ : ℕ := 2 * 3 * 5 * 7 * 11 * 17 * 41 * 43 * 61 * 97 * 157 * 211 * 401 * 733 * 919 * 1553 *
  5879

/-- A triple in the inverse domain whenever `2 ≠ 0`: its inverse guard is `4`. -/
def invPoint : Triple (Label ℚ) := ((2, 1), (1, 2), (3, 1))

/-- A second rational witness. -/
def witness2 : State (Label ℚ) :=
  ![(-1 / 2, -3 / 2), (1 / 2, 3 / 2), (1, 2), (3 / 2, 3), (1 / 2, 3), (-1, -2)]

/-- An integer witness for characteristic `5`. -/
def witness5 : State (Label ℚ) := ![(2, 3), (4, 3), (0, 3), (0, 4), (0, 1), (3, 1)]

/-- An integer witness for characteristic `7`. -/
def witness7 : State (Label ℚ) := ![(0, 5), (6, 4), (5, 2), (3, 4), (4, 5), (0, 1)]

/-- An integer witness for characteristic `11`. -/
def witness11 : State (Label ℚ) := ![(7, 9), (0, 3), (10, 2), (8, 9), (2, 1), (8, 4)]

theorem cert1 : certB (okPow N₁ 64) (witness ℚ) invPoint = true := by decide +kernel

theorem cert2 : certB (okPow N₂ 64) witness2 invPoint = true := by decide +kernel

theorem cert5 : certB (okPrime 5) witness5 invPoint = true := by decide +kernel

theorem cert7 : certB (okPrime 7) witness7 invPoint = true := by decide +kernel

theorem cert11 : certB (okPrime 11) witness11 invPoint = true := by decide +kernel

theorem gcd_N : Nat.gcd N₁ N₂ = 2310 := by decide +kernel

variable {K : Type*} [Field K]

/-- A certified rational witness refutes `BirationalClaim K 2` over an infinite field. -/
theorem not_birationalClaim_two_of_cert [Infinite K] {ok : ℕ → Bool}
    (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0) (s : State (Label ℚ)) (q₀ : Triple (Label ℚ))
    (h : certB ok s q₀ = true) : ¬ BirationalClaim K 2 := by
  obtain ⟨hd, hne, hinv⟩ := cast_of_cert hok s q₀ h
  exact not_birationalClaim_two_of _ hd hne _ hinv

/-- If `ringChar K` divides `2310 = 2 · 3 · 5 · 7 · 11`, it is one of these primes. -/
theorem ringChar_cases_2310 (hd : ringChar K ∣ 2 * 3 * 5 * 7 * 11) :
    ringChar K = 2 ∨ ringChar K = 3 ∨ ringChar K = 5 ∨ ringChar K = 7 ∨ ringChar K = 11 := by
  have hp : (ringChar K).Prime := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · exact hp
    · rw [h0] at hd
      norm_num at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h11
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h7
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h5
      · rcases (Nat.Prime.dvd_mul hp).mp h3 with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h11))))

/-- **T-GL2-BIR is false on the affine plane in every characteristic other than `2` and `3`**:
over every infinite field with `2 ≠ 0` and `3 ≠ 0`, the family `[[p, p - q], [q, 0]]` refutes
`BirationalClaim K 2`. -/
theorem not_birationalClaim_two_of_ne [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ¬ BirationalClaim K 2 := by
  by_cases hN₁ : ((N₁ : ℕ) : K) = 0
  · by_cases hN₂ : ((N₂ : ℕ) : K) = 0
    · have hd : ringChar K ∣ 2 * 3 * 5 * 7 * 11 := by
        have := Nat.dvd_gcd ((ringChar.spec K N₁).mp hN₁) ((ringChar.spec K N₂).mp hN₂)
        rwa [gcd_N] at this
      rcases ringChar_cases_2310 hd with h | h | h | h | h
      · exact absurd (by exact_mod_cast natCast_ringChar_eq_zero h) h2
      · exact absurd (by exact_mod_cast natCast_ringChar_eq_zero h) h3
      · exact not_birationalClaim_two_of_cert (okPrime_spec h) witness5 invPoint cert5
      · exact not_birationalClaim_two_of_cert (okPrime_spec h) witness7 invPoint cert7
      · exact not_birationalClaim_two_of_cert (okPrime_spec h) witness11 invPoint cert11
    · exact not_birationalClaim_two_of_cert (okPow_spec hN₂) witness2 invPoint cert2
  · exact not_birationalClaim_two_of_cert (okPow_spec hN₁) (witness ℚ) invPoint cert1

end IntegrableSystems.Simplex.TGL2BirSurface2.CharP
