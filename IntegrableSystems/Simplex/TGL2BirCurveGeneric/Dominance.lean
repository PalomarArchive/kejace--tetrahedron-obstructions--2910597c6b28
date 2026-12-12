module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic

/-!
# Dominant maps of affine spaces and generic properties

For the generic form of conjecture T-GL2-BIR the local map `R` is fixed only outside a
hypersurface. The eight local steps of the two tetrahedron paths stay outside every given
hypersurface for a generic state exactly when the step maps pull nonempty principal open sets
back to sets that contain nonempty principal open sets. This file makes that notion exact.

* `Dominant Φ`: for every nonzero polynomial `P` the function `P ∘ Φ` is generically nonzero.
  It needs no algebraic structure of `Φ`. It is closed under composition (`Dominant.comp`),
  generic properties pull back along it (`generically_comp`), and it transfers to maps that
  agree generically with a dominant map (`Dominant.congr`).
* `RatOn E f`: `f` is a quotient `N / E ^ k` of polynomials on the principal open set `E ≠ 0`.
  It is closed under the ring operations and under substitution into a polynomial
  (`RatOn.eval_comp`).
* `dominant_of_rightInverse`: over an infinite field a map whose coordinates are `RatOn E`
  and that has a generic right inverse `Ψ` (any function, `E ∘ Ψ` generically nonzero) is
  dominant.
* `generically_comp_injective`: generic properties pull back along an injective renaming of
  the coordinates.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric

open MvPolynomial
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)

variable {σ τ υ K : Type*} [Field K]

/-- `Φ` pulls every nonempty principal open set back to a set that contains a nonempty
principal open set. -/
def Dominant (Φ : (σ → K) → (τ → K)) : Prop :=
  ∀ P : MvPolynomial τ K, P ≠ 0 → Generically fun s ↦ eval (Φ s) P ≠ 0

theorem Dominant.id : Dominant (fun s : σ → K ↦ s) := fun P hP ↦ ⟨P, hP, fun _ h ↦ h⟩

/-- A generic property pulls back to a generic property along a dominant map. -/
theorem generically_comp {Φ : (σ → K) → (τ → K)} (hΦ : Dominant Φ) {P : (τ → K) → Prop}
    (h : Generically P) : Generically fun s ↦ P (Φ s) := by
  obtain ⟨Q, hQ, H⟩ := h
  exact (hΦ Q hQ).mono fun s hs ↦ H _ hs

theorem Dominant.comp {Φ : (σ → K) → (τ → K)} {Ψ : (τ → K) → (υ → K)} (hΦ : Dominant Φ)
    (hΨ : Dominant Ψ) : Dominant fun s ↦ Ψ (Φ s) := fun P hP ↦
  generically_comp hΦ (hΨ P hP)

/-- A map that agrees generically with a dominant map is dominant. -/
theorem Dominant.congr {Φ Φ₀ : (σ → K) → (τ → K)} (h₀ : Dominant Φ₀)
    (he : Generically fun s ↦ Φ s = Φ₀ s) : Dominant Φ := fun P hP ↦
  ((h₀ P hP).and he).mono fun s hs ↦ by rw [hs.2]; exact hs.1

/-- Generic properties pull back along an injective renaming of the coordinates. -/
theorem generically_comp_injective (f : σ → τ) (hf : Function.Injective f)
    {P : (σ → K) → Prop} (h : Generically P) : Generically fun x : τ → K ↦ P (x ∘ f) := by
  obtain ⟨D, hD, H⟩ := h
  refine ⟨rename f D, fun h0 ↦ hD (rename_injective f hf (by rw [h0, map_zero])),
    fun x hx ↦ H _ ?_⟩
  rwa [eval_rename] at hx

/-- A nonzero polynomial is generically nonzero. -/
theorem generically_eval_ne_zero {P : MvPolynomial σ K} (hP : P ≠ 0) :
    Generically fun s ↦ eval s P ≠ 0 :=
  ⟨P, hP, fun _ h ↦ h⟩

section RatOn

/-- `f` agrees with a quotient `N / E ^ k` of polynomials where `E` does not vanish. -/
def RatOn (E : MvPolynomial σ K) (f : (σ → K) → K) : Prop :=
  ∃ (N : MvPolynomial σ K) (k : ℕ), ∀ s, eval s E ≠ 0 → f s = eval s N / eval s E ^ k

namespace RatOn

variable {E : MvPolynomial σ K} {f g : (σ → K) → K}

theorem poly (N : MvPolynomial σ K) : RatOn E fun s ↦ eval s N :=
  ⟨N, 0, fun _ _ ↦ by simp⟩

theorem const (c : K) : RatOn E fun _ ↦ c := ⟨C c, 0, fun _ _ ↦ by simp⟩

theorem coord (i : σ) : RatOn E fun s ↦ s i := ⟨X i, 0, fun _ _ ↦ by simp⟩

theorem congr (hf : RatOn E f) (h : ∀ s, f s = g s) : RatOn E g := by
  obtain ⟨N, k, hN⟩ := hf
  exact ⟨N, k, fun s hs ↦ (h s).symm.trans (hN s hs)⟩

theorem add (hf : RatOn E f) (hg : RatOn E g) : RatOn E fun s ↦ f s + g s := by
  obtain ⟨N₁, k₁, h₁⟩ := hf
  obtain ⟨N₂, k₂, h₂⟩ := hg
  refine ⟨N₁ * E ^ k₂ + N₂ * E ^ k₁, k₁ + k₂, fun s hs ↦ ?_⟩
  beta_reduce
  rw [h₁ s hs, h₂ s hs]
  simp only [map_add, map_mul, map_pow]
  field_simp
  ring

theorem mul (hf : RatOn E f) (hg : RatOn E g) : RatOn E fun s ↦ f s * g s := by
  obtain ⟨N₁, k₁, h₁⟩ := hf
  obtain ⟨N₂, k₂, h₂⟩ := hg
  refine ⟨N₁ * N₂, k₁ + k₂, fun s hs ↦ ?_⟩
  beta_reduce
  rw [h₁ s hs, h₂ s hs]
  simp only [map_mul]
  field_simp
  ring

theorem neg (hf : RatOn E f) : RatOn E fun s ↦ -f s := by
  obtain ⟨N, k, h⟩ := hf
  exact ⟨-N, k, fun s hs ↦ by beta_reduce; rw [h s hs, map_neg, neg_div]⟩

theorem sub (hf : RatOn E f) (hg : RatOn E g) : RatOn E fun s ↦ f s - g s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Division by the denominator polynomial `E`. -/
theorem div_self (hf : RatOn E f) : RatOn E fun s ↦ f s / eval s E := by
  obtain ⟨N, k, h⟩ := hf
  exact ⟨N, k + 1, fun s hs ↦ by beta_reduce; rw [h s hs, pow_succ, div_div]⟩

/-- Division by a nonzero constant. -/
theorem div_const (hf : RatOn E f) (c : K) : RatOn E fun s ↦ f s / c := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

/-- Substitution into a polynomial. -/
theorem eval_comp {Φ : (σ → K) → (τ → K)} (hΦ : ∀ i, RatOn E fun s ↦ Φ s i)
    (P : MvPolynomial τ K) : RatOn E fun s ↦ eval (Φ s) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact (const a).congr fun s ↦ by simp
  | add p q hp hq => exact (hp.add hq).congr fun s ↦ by simp
  | mul_X p i hp => exact (hp.mul (hΦ i)).congr fun s ↦ by simp

end RatOn

/-- **Dominance from a generic right inverse.** Over an infinite field, a map whose
coordinates are quotients of polynomials by powers of `E` on `E ≠ 0`, and which has a right
inverse `Ψ` at generic points with `E ∘ Ψ` nonzero there, is dominant. `Ψ` is an arbitrary
function. -/
theorem dominant_of_rightInverse [Infinite K] {Φ : (σ → K) → (τ → K)}
    {Ψ : (τ → K) → (σ → K)} (E : MvPolynomial σ K) (hΦ : ∀ i, RatOn E fun s ↦ Φ s i)
    (hΨ : Generically fun t ↦ eval (Ψ t) E ≠ 0 ∧ Φ (Ψ t) = t) : Dominant Φ := by
  intro P hP
  obtain ⟨N, k, hN⟩ := RatOn.eval_comp hΦ P
  obtain ⟨t, hPt, hE, hΦΨ⟩ := ((generically_eval_ne_zero hP).and hΨ).exists_point
  have hN0 : N ≠ 0 := by
    rintro rfl
    have h := hN (Ψ t) hE
    beta_reduce at h
    rw [hΦΨ, map_zero, zero_div] at h
    exact hPt h
  have hE0 : E ≠ 0 := by
    rintro rfl
    exact hE (map_zero _)
  refine ⟨N * E, mul_ne_zero hN0 hE0, fun s hs ↦ ?_⟩
  rw [map_mul] at hs
  have h := hN s (right_ne_zero_of_mul hs)
  beta_reduce at h
  rw [h]
  exact div_ne_zero (left_ne_zero_of_mul hs) (pow_ne_zero _ (right_ne_zero_of_mul hs))

end RatOn

end IntegrableSystems.Simplex.TGL2BirCurveGeneric
