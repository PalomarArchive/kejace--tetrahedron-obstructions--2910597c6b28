module

public import IntegrableSystems.Simplex.TGL2CharP.Certificates
public import IntegrableSystems.Simplex.TGL2CharP.TriC2
public import IntegrableSystems.Simplex.TGL2CharP.TriC3
public import IntegrableSystems.Simplex.TGL2CharP.BirC2
public import IntegrableSystems.Simplex.TGL2CharP.Finite

/-!
# T-GL2-ALG and T-GL2-BIR are false over every infinite field

Main results, for every infinite field `K` of any characteristic:

* `not_algebraicClaim_two`: `AlgebraicClaim K 2` is false. The family is
  `[[a, γ (1 - a)], [0, d]]` on the affine plane with `γ = -1` (the family of
  `TGL2Algebraic/TriangularSlice.lean`) in every characteristic except `2`, and with `γ = t` for
  a suitable `t ∈ K` in characteristic `2`. (In characteristic `2` the choice `γ = -1 = 1`
  gives the family `[[a, 1 - a], [0, d]]`, whose local map is not dominant; it is not used.)
* `not_birationalClaim_three`: `BirationalClaim K 3` is false, with the linear family
  `[[b + c, b], [c, d]]` of `TGL2Birational/Family.lean` in every characteristic.
* `not_algebraicClaim_three`: `AlgebraicClaim K 3` is false, by the same family.
* `hyp_not_algebraicClaim_three`: the hypersurface family `[[a, a - 1], [c, d]]` of
  `TGL2Algebraic/HypersurfaceSlice.lean` refutes `AlgebraicClaim K 3` in every characteristic
  other than `2` and `3`.

How each characteristic is covered:

| family | characteristics | witness |
| --- | --- | --- |
| triangular, `γ = -1` | `0` and `p ∉ {2, 3, 5, 7}` | rational witness, certificate `Tri.cert210` |
| triangular, `γ = -1` | `5`, `7` | integer witnesses, `Tri.cert5`, `Tri.cert7` |
| triangular, `γ = -1` | `3` | curve over `𝔽₃(t)`, `TriC3` |
| triangular, `γ = t` | `2` | curve over `𝔽₂(t)`, `TriC2` |
| birational | `0` and `p ∉ {2, 3, 5, 7}` | rational witness, `Bir.cert210` |
| birational | `3`, `5`, `7` | integer witnesses, `Bir.cert3`, `Bir.cert5`, `Bir.cert7` |
| birational | `2` | curve over `𝔽₂(t)`, `BirC2` |
| hypersurface, `γ = -1` | `0` and `p ∉ {2, 3, 5, 7, 11, 31, 41}` | rational witness, `Hyp.certN` |
| hypersurface, `γ = -1` | `5, 7, 11, 31, 41` | integer witnesses |

Infinity of `K` is needed: over a finite field both claims hold vacuously (`Finite.lean`).
The hypersurface family in characteristics `2` and `3` is not treated in Lean; see the
module docstring of `Hypersurface.lean` and `scripts/cas/tgl2_charp/`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open IntegrableSystems.Simplex.TGL2Algebraic (AlgebraicClaim)
open IntegrableSystems.Simplex.TGL2Birational (BirationalClaim)

variable {K : Type*} [Field K] [Infinite K]

omit [Infinite K] in
theorem natCast_ne_zero_of_ofNat {n : ℕ} [n.AtLeastTwo] (h : (OfNat.ofNat n : K) ≠ 0) :
    ((n : ℕ) : K) ≠ 0 := by exact_mod_cast h

omit [Infinite K] in
theorem ofNat_eq_zero_of_ringChar {p : ℕ} [p.AtLeastTwo] (h : ringChar K = p) :
    (OfNat.ofNat p : K) = 0 := by
  have := natCast_ringChar_eq_zero (K := K) h
  exact_mod_cast this

section Triangular

theorem tri_not_algebraicClaim_two_of_ne_zero (h : (210 : K) ≠ 0) : ¬ AlgebraicClaim K 2 := by
  obtain ⟨hd, hne⟩ := Tri.tri_cast_of_cert (K := K)
    (okPow_spec (natCast_ne_zero_of_ofNat h)) _ Tri.cert210
  exact tri_not_algebraicClaim_two (neg_ne_zero.mpr one_ne_zero) _ hd hne

theorem tri_not_algebraicClaim_two_char5 (hp : ringChar K = 5) : ¬ AlgebraicClaim K 2 := by
  obtain ⟨hd, hne⟩ := Tri.tri_cast_of_cert (K := K) (okPrime_spec hp) _ Tri.cert5
  exact tri_not_algebraicClaim_two (neg_ne_zero.mpr one_ne_zero) _ hd hne

theorem tri_not_algebraicClaim_two_char7 (hp : ringChar K = 7) : ¬ AlgebraicClaim K 2 := by
  obtain ⟨hd, hne⟩ := Tri.tri_cast_of_cert (K := K) (okPrime_spec hp) _ Tri.cert7
  exact tri_not_algebraicClaim_two (neg_ne_zero.mpr one_ne_zero) _ hd hne

theorem tri_not_algebraicClaim_two_char3 (hp : ringChar K = 3) : ¬ AlgebraicClaim K 2 := by
  obtain ⟨t, v, hv⟩ := TriC3.exists_param (K := K)
  have h3 := ofNat_eq_zero_of_ringChar hp
  exact tri_not_algebraicClaim_two (neg_ne_zero.mpr one_ne_zero) _
    (TriC3.pathsDomain_witness h3 hv) (TriC3.leftPath_ne_rightPath h3 hv)

theorem tri_not_algebraicClaim_two_char2 (hp : ringChar K = 2) : ¬ AlgebraicClaim K 2 := by
  obtain ⟨t, v, hv⟩ := TriC2.exists_param (K := K)
  have h2 := ofNat_eq_zero_of_ringChar hp
  exact tri_not_algebraicClaim_two (TriC2.t_ne_zero h2 hv) _
    (TriC2.pathsDomain_witness h2 hv) (TriC2.leftPath_ne_rightPath h2 hv)

variable (K) in
/-- **T-GL2-ALG is false on the affine plane over every infinite field.** -/
theorem not_algebraicClaim_two : ¬ AlgebraicClaim K 2 := by
  by_cases h : (210 : K) = 0
  · rcases ringChar_cases_210 (K := K) (by exact_mod_cast h) with h2 | h3 | h5 | h7
    · exact tri_not_algebraicClaim_two_char2 h2
    · exact tri_not_algebraicClaim_two_char3 h3
    · exact tri_not_algebraicClaim_two_char5 h5
    · exact tri_not_algebraicClaim_two_char7 h7
  · exact tri_not_algebraicClaim_two_of_ne_zero h

end Triangular

section Birational

/-- The inverse guard at `Bir.invPoint` is `±1` and all its coordinates are integers. -/
theorem Bir.invCert : Bir.invB (fun d ↦ d == 1) Bir.invPoint = true := by decide +kernel

omit [Infinite K] in
/-- `Bir.invPoint` lies in the inverse domain in every characteristic. -/
theorem Bir.invDomain_invPoint :
    TGL2Birational.InvDomain (mapT (Bir.castL K) Bir.invPoint) := by
  have hok : ∀ d, (d == 1) = true → ((d : ℕ) : K) ≠ 0 := by
    intro d hd
    rw [beq_iff_eq] at hd
    subst hd
    simp
  have h := Bir.invCert
  simp only [Bir.invB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Bir.cast_invDomain _ (Bir.goodT_of_goodTB hok h.1.2) h.1.1 (hok _ h.2)

theorem bir_of_cert {ok : ℕ → Bool} (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0)
    (s : RefactorizationPrinciple.State (TGL2Birational.Label ℚ))
    (h : Bir.certB ok s Bir.invPoint = true) :
    ¬ BirationalClaim K 3 ∧ ¬ AlgebraicClaim K 3 := by
  obtain ⟨hd, hne, hinv⟩ := Bir.bir_cast_of_cert hok s _ h
  exact ⟨Bir.bir_not_birationalClaim_three _ hd hne _ hinv,
    Bir.bir_not_algebraicClaim_three _ hd hne⟩

theorem bir_of_ne_zero (h : (210 : K) ≠ 0) : ¬ BirationalClaim K 3 ∧ ¬ AlgebraicClaim K 3 :=
  bir_of_cert (okPow_spec (natCast_ne_zero_of_ofNat h)) _ Bir.cert210

theorem bir_char3 (hp : ringChar K = 3) : ¬ BirationalClaim K 3 ∧ ¬ AlgebraicClaim K 3 :=
  bir_of_cert (okPrime_spec hp) _ Bir.cert3

theorem bir_char5 (hp : ringChar K = 5) : ¬ BirationalClaim K 3 ∧ ¬ AlgebraicClaim K 3 :=
  bir_of_cert (okPrime_spec hp) _ Bir.cert5

theorem bir_char7 (hp : ringChar K = 7) : ¬ BirationalClaim K 3 ∧ ¬ AlgebraicClaim K 3 :=
  bir_of_cert (okPrime_spec hp) _ Bir.cert7

theorem bir_char2 (hp : ringChar K = 2) : ¬ BirationalClaim K 3 ∧ ¬ AlgebraicClaim K 3 := by
  obtain ⟨t, v, hv⟩ := BirC2.exists_param (K := K)
  have h2 := ofNat_eq_zero_of_ringChar hp
  exact ⟨Bir.bir_not_birationalClaim_three _ (BirC2.pathsDomain_witness h2 hv)
      (BirC2.leftPath_ne_rightPath h2 hv) _ Bir.invDomain_invPoint,
    Bir.bir_not_algebraicClaim_three _ (BirC2.pathsDomain_witness h2 hv)
      (BirC2.leftPath_ne_rightPath h2 hv)⟩

theorem bir_all : ¬ BirationalClaim K 3 ∧ ¬ AlgebraicClaim K 3 := by
  by_cases h : (210 : K) = 0
  · rcases ringChar_cases_210 (K := K) (by exact_mod_cast h) with h2 | h3 | h5 | h7
    · exact bir_char2 h2
    · exact bir_char3 h3
    · exact bir_char5 h5
    · exact bir_char7 h7
  · exact bir_of_ne_zero h

variable (K) in
/-- **T-GL2-BIR is false on affine 3-space over every infinite field.** -/
theorem not_birationalClaim_three : ¬ BirationalClaim K 3 := bir_all.1

variable (K) in
/-- **T-GL2-ALG is false on affine 3-space over every infinite field.** -/
theorem not_algebraicClaim_three : ¬ AlgebraicClaim K 3 := bir_all.2

end Birational

section Hypersurface

theorem hyp_of_cert {ok : ℕ → Bool} (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0)
    (s : RefactorizationPrinciple.State (TGL2Algebraic.Hypersurface.Label ℚ))
    (h : Hyp.certB ok s = true) : ¬ AlgebraicClaim K 3 := by
  obtain ⟨hd, hne⟩ := Hyp.hyp_cast_of_cert hok s h
  exact Hyp.hyp_not_algebraicClaim_three _ _ hd hne

omit [Infinite K] in
/-- If `ringChar K` divides `2 · 3 · 5 · 7 · 11 · 31 · 41`, it is one of these primes. -/
theorem ringChar_cases_hyp (h : ((Hyp.N : ℕ) : K) = 0) :
    ringChar K = 2 ∨ ringChar K = 3 ∨ ringChar K = 5 ∨ ringChar K = 7 ∨ ringChar K = 11 ∨
      ringChar K = 31 ∨ ringChar K = 41 := by
  have hd : ringChar K ∣ 2 * 3 * 5 * 7 * 11 * 31 * 41 := (ringChar.spec K _).mp h
  have hp : (ringChar K).Prime := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · exact hp
    · rw [h0] at hd
      norm_num at hd
  have e : ∀ q : ℕ, q.Prime → ringChar K ∣ q → ringChar K = q :=
    fun q hq hdq ↦ (Nat.prime_dvd_prime_iff_eq hp hq).mp hdq
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h41
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h31
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h11
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h7
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h5
          · rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h3
            · exact Or.inl (e 2 Nat.prime_two h2)
            · exact Or.inr (Or.inl (e 3 Nat.prime_three h3))
          · exact Or.inr (Or.inr (Or.inl (e 5 Nat.prime_five h5)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (e 7 (by norm_num) h7))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 11 (by norm_num) h11)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 31 (by norm_num) h31))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e 41 (by norm_num) h41))))))

variable (K) in
/-- **The hypersurface family `[[a, a - 1], [c, d]]` refutes T-GL2-ALG on affine 3-space**
over every infinite field of characteristic other than `2` and `3`. -/
theorem hyp_not_algebraicClaim_three (h2 : ringChar K ≠ 2) (h3 : ringChar K ≠ 3) :
    ¬ AlgebraicClaim K 3 := by
  by_cases h : ((Hyp.N : ℕ) : K) = 0
  · rcases ringChar_cases_hyp h with hp | hp | hp | hp | hp | hp | hp
    · exact absurd hp h2
    · exact absurd hp h3
    · exact hyp_of_cert (okPrime_spec hp) _ Hyp.cert5
    · exact hyp_of_cert (okPrime_spec hp) _ Hyp.cert7
    · exact hyp_of_cert (okPrime_spec hp) _ Hyp.cert11
    · exact hyp_of_cert (okPrime_spec hp) _ Hyp.cert31
    · exact hyp_of_cert (okPrime_spec hp) _ Hyp.cert41
  · exact hyp_of_cert (okPow_spec h) _ Hyp.certN

end Hypersurface

end IntegrableSystems.Simplex.TGL2CharP
