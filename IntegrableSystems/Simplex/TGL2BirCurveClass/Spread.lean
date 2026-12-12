module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Spreading out solutions of a polynomial system over `K[y]`

Let `K` be an algebraically closed field and `J` an ideal of `K[y][V₁, …, Vₙ]`, the polynomial
ring in finitely many variables over `K[y]`. For `y₀ ∈ K` the specialization `spec y₀` replaces
`y` by `y₀` in the coefficients.

`exists_spread`: if `J` contains no nonzero element of `K[y]`, then there is a nonzero `f ∈ K[y]`
such that the specialized system has a common zero in `Kⁿ` at every `y₀` with `f(y₀) ≠ 0`.

The proof is Chevalley's theorem (`PrimeSpectrum.isConstructible_range_comap`): the image of
`Spec (K[y][V] / J) → Spec K[y]` is constructible; it contains the generic point, and since
`K[y]` has dimension one it is stable under generalization, hence open. A point `(y - y₀)` in
the image gives a prime of `K[y][V]` containing `J` and `y - y₀`, and the Nullstellensatz gives
a common zero of the specialized system.

`not_forall_of_infinite`: the contrapositive used below. If the specialized system has no
common zero at infinitely many `y₀`, then `J` contains a nonzero element of `K[y]`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveClass

open Polynomial

variable {K : Type*} [Field K]

/-- Specialization `y ↦ y₀` of the coefficients of a polynomial over `K[y]`. -/
noncomputable abbrev spec {τ : Type*} (y₀ : K) : MvPolynomial τ K[X] →+* MvPolynomial τ K :=
  MvPolynomial.map (Polynomial.evalRingHom y₀)

/-- The ideal `J` of `K[y][V]` has a common zero in `K` after the specialization `y ↦ y₀`. -/
def HasZeroAt {τ : Type*} (J : Ideal (MvPolynomial τ K[X])) (y₀ : K) : Prop :=
  ∃ z : τ → K, ∀ g ∈ J, MvPolynomial.eval z (spec y₀ g) = 0

variable [IsAlgClosed K] {τ : Type*} [Finite τ]

/-- A prime ideal containing `J` and every `p ∈ K[y]` with `p(y₀) = 0` gives a common zero of
the specialized system. -/
theorem hasZeroAt_of_prime (J : Ideal (MvPolynomial τ K[X])) (y₀ : K)
    (Q : Ideal (MvPolynomial τ K[X])) [hQp : Q.IsPrime] (hJQ : J ≤ Q)
    (hQ : ∀ p : K[X], p.eval y₀ = 0 → MvPolynomial.C p ∈ Q) : HasZeroAt J y₀ := by
  set φ : MvPolynomial τ K[X] →+* MvPolynomial τ K := spec y₀
  have hsurj : Function.Surjective φ :=
    MvPolynomial.map_surjective _ fun a ↦ ⟨Polynomial.C a, eval_C⟩
  have hker : RingHom.ker φ ≤ Q := by
    rw [MvPolynomial.ker_map, Ideal.map_le_iff_le_comap]
    intro p hp
    exact hQ p (by simpa using hp)
  have hne : Ideal.map φ Q ≠ ⊤ := by
    intro htop
    have e := Ideal.comap_map_of_surjective' φ hsurj Q
    rw [htop, Ideal.comap_top, sup_eq_left.mpr hker] at e
    exact hQp.ne_top e.symm
  obtain ⟨m, hm, hQm⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hm
  refine ⟨z, fun g hg ↦ ?_⟩
  have hmem : φ g ∈ m := hQm (Ideal.mem_map_of_mem φ (hJQ hg))
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
  exact hmem

/-- **Spreading out.** If `J` contains no nonzero element of `K[y]`, the specialized system has a
common zero at every `y₀` outside the finitely many roots of some nonzero `f ∈ K[y]`. -/
theorem exists_spread (J : Ideal (MvPolynomial τ K[X]))
    (hJ : ∀ p : K[X], MvPolynomial.C p ∈ J → p = 0) :
    ∃ f : K[X], f ≠ 0 ∧ ∀ y₀ : K, f.eval y₀ ≠ 0 → HasZeroAt J y₀ := by
  classical
  have hfp := (RingHom.finitePresentation_algebraMap (A := K[X])
    (B := MvPolynomial τ K[X] ⧸ J)).mpr
    (Algebra.FinitePresentation.quotient (IsNoetherian.noetherian J))
  set s := Set.range (PrimeSpectrum.comap (R := K[X]) (S := MvPolynomial τ K[X] ⧸ J)
    (algebraMap K[X] (MvPolynomial τ K[X] ⧸ J))) with hs
  have hcons := PrimeSpectrum.isConstructible_range_comap hfp
  have halg (p : K[X]) : algebraMap K[X] (MvPolynomial τ K[X] ⧸ J) p =
      Ideal.Quotient.mk J (MvPolynomial.C p) := rfl
  -- the generic point lies in the image
  set M := (nonZeroDivisors K[X]).map (algebraMap K[X] (MvPolynomial τ K[X] ⧸ J))
  have hdisj : Disjoint ((⊥ : Ideal (MvPolynomial τ K[X] ⧸ J)) : Set (MvPolynomial τ K[X] ⧸ J))
      (M : Set (MvPolynomial τ K[X] ⧸ J)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p, hp, rfl⟩
    have h0 : algebraMap K[X] (MvPolynomial τ K[X] ⧸ J) p = 0 := hx
    rw [halg, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact nonZeroDivisors.ne_zero hp (hJ p h0)
  obtain ⟨P, hP, -, hPM⟩ := Ideal.exists_le_prime_disjoint (α := MvPolynomial τ K[X] ⧸ J) ⊥ M hdisj
  set gen : PrimeSpectrum K[X] := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot : gen ∈ s := by
    refine ⟨⟨P, hP⟩, PrimeSpectrum.ext ?_⟩
    refine le_antisymm (fun p hp ↦ ?_) bot_le
    by_contra hne
    exact Set.disjoint_left.mp hPM hp ⟨p, mem_nonZeroDivisors_of_ne_zero hne, rfl⟩
  -- the image is stable under generalization, hence open
  have hstab : StableUnderGeneralization s := by
    intro x y hyx hx
    have hle : y.asIdeal ≤ x.asIdeal := (PrimeSpectrum.le_iff_specializes y x).mpr hyx
    by_cases hy : y.asIdeal = ⊥
    · rw [show y = gen from PrimeSpectrum.ext hy]
      exact hbot
    · have hmax : y.asIdeal.IsMaximal := IsPrime.to_maximal_ideal hy
      rw [show y = x from PrimeSpectrum.ext (hmax.eq_of_le x.isPrime.ne_top hle)]
      exact hx
  have hopen : IsOpen s :=
    PrimeSpectrum.isOpen_of_stableUnderGeneralization_of_isConstructible hstab hcons
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal sᶜ).mp hopen.isClosed_compl
  obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
    by_contra h
    push Not at h
    have hgen : gen ∈ sᶜ := by
      rw [hI, PrimeSpectrum.mem_zeroLocus]
      intro f hf
      rw [h f hf]
      exact Submodule.zero_mem _
    exact hgen hbot
  refine ⟨f, hf0, fun y₀ hy₀ ↦ ?_⟩
  set P₀ : PrimeSpectrum K[X] :=
    ⟨RingHom.ker (Polynomial.evalRingHom y₀), RingHom.ker_isPrime _⟩
  have hP₀ : P₀ ∈ s := by
    by_contra h
    have h' : P₀ ∈ sᶜ := h
    rw [hI, PrimeSpectrum.mem_zeroLocus] at h'
    exact hy₀ (h' hfI)
  obtain ⟨Q, hQ⟩ := hP₀
  refine hasZeroAt_of_prime J y₀ (Q.asIdeal.comap (Ideal.Quotient.mk J)) ?_ ?_
  · intro g hg
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hg]
    exact Submodule.zero_mem _
  · intro p hp
    have hp' : p ∈ (PrimeSpectrum.comap (R := K[X]) (S := MvPolynomial τ K[X] ⧸ J)
        (algebraMap K[X] (MvPolynomial τ K[X] ⧸ J)) Q).asIdeal := by
      rw [hQ]
      exact hp
    exact hp'

/-- **Contrapositive of spreading out.** If the specialized system has no common zero at
infinitely many `y₀`, then `J` contains a nonzero element of `K[y]`. -/
theorem exists_const_mem (J : Ideal (MvPolynomial τ K[X])) (S : Set K) (hS : S.Infinite)
    (h : ∀ y₀ ∈ S, ¬ HasZeroAt J y₀) : ∃ p : K[X], p ≠ 0 ∧ MvPolynomial.C p ∈ J := by
  by_contra hne
  push Not at hne
  obtain ⟨f, hf0, hf⟩ := exists_spread J fun p hp ↦ by
    by_contra h
    exact hne p h hp
  obtain ⟨y₀, hy₀S, hy₀⟩ := (hS.sdiff (Polynomial.rootSet_finite f K)).nonempty
  refine h y₀ hy₀S (hf y₀ fun he ↦ hy₀ ?_)
  rw [Polynomial.mem_rootSet]
  exact ⟨hf0, by simpa using he⟩

end IntegrableSystems.Simplex.TGL2BirCurveClass
