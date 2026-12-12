module

public import IntegrableSystems.Algebra.FilterLinearSpan
public import IntegrableSystems.Algebra.IteratedCofinite
public import IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity

/-!
# Arbitrary local matrix generators on a generic domain

The local equation is separately linear in a finite packet of matrix values. A
polynomial exceptional set can therefore be replaced by one cofinite Cartesian
restriction, without any regularity assumption on the shared generator.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GenericDomainMatrixEquation

open Filter TrackT.LocalTetrahedron3x3

variable {K E : Type*} [Field E]

/-- The eight actual embedded matrices used for a label and its updated label. -/
def packet (f : K → K) (L : K → Matrix (Fin 3) (Fin 3) E) (x : K) :
    Fin 8 → Matrix (Fin 6) (Fin 6) E :=
  ![emb123 (L x), emb145 (L x), emb246 (L x), emb356 (L x),
    emb123 (L (f x)), emb145 (L (f x)), emb246 (L (f x)), emb356 (L (f x))]

/-- The difference of the two literal four-factor products. -/
def residual (v : Fin 4 → Fin 8 → Matrix (Fin 6) (Fin 6) E) :
    Matrix (Fin 6) (Fin 6) E :=
  v 0 4 * v 1 5 * v 2 6 * v 3 7 - v 3 3 * v 2 2 * v 1 1 * v 0 0

/-- Each input packet occurs linearly when the other three are fixed. -/
def residualLinear (i : Fin 4) (v : Fin 4 → Fin 8 → Matrix (Fin 6) (Fin 6) E) :
    (Fin 8 → Matrix (Fin 6) (Fin 6) E) →ₗ[E] Matrix (Fin 6) (Fin 6) E where
  toFun a := residual (Function.update v i a)
  map_add' a b := by
    fin_cases i <;> simp [residual, Function.update, add_mul, mul_add, sub_add_sub_comm]
  map_smul' c a := by
    fin_cases i <;> simp [residual, Function.update, smul_sub]

/-- The literal matrix residual is a multilinear map of its four packets. -/
def residualMultilinear : MultilinearMap (RingHom.id E)
    (fun _ : Fin 4 ↦ Fin 8 → Matrix (Fin 6) (Fin 6) E) (Matrix (Fin 6) (Fin 6) E) :=
  MultilinearMap.mk' residual (fun v i a b ↦ (residualLinear i v).map_add a b)
    (fun v i c a ↦ (residualLinear i v).map_smul c a)

/-- An iterated-generically valid local matrix equation holds on a cofinite Cartesian
 domain. The generator and update are arbitrary functions. -/
theorem exists_cofinite_rectangle (f : K → K) (L : K → Matrix (Fin 3) (Fin 3) E)
    (h : ∀ᶠ t in cofinite, ∀ᶠ z in cofinite, ∀ᶠ y in cofinite, ∀ᶠ x in cofinite,
      LocalEquation L x y z t (f x) (f y) (f z) (f t)) :
    ∃ s ∈ (cofinite : Filter K), ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ t ∈ s,
      LocalEquation L x y z t (f x) (f y) (f z) (f t) := by
  have hr : ∀ᶠ t in cofinite, ∀ᶠ z in cofinite, ∀ᶠ y in cofinite, ∀ᶠ x in cofinite,
      residualMultilinear ![packet f L x, packet f L y, packet f L z, packet f L t] = 0 :=
    h.mono (fun _ ht ↦ ht.mono (fun _ hz ↦ hz.mono (fun _ hy ↦
      hy.mono (fun _ hx ↦ sub_eq_zero.mpr hx))))
  obtain ⟨s, hs, hh⟩ := FilterLinearSpan.exists_rectangle_four
    cofinite (packet f L) residualMultilinear hr
  exact ⟨s, hs, fun x hx y hy z hz t ht ↦ sub_eq_zero.mp (hh x hx y hy z hz t ht)⟩

/-- A principal-open local relation for arbitrary matrix-valued functions extends
to one cofinite Cartesian domain. No regularity of the functions is assumed. -/
theorem rectangle_of_principal_open [Field K] (f : K → K)
    (L : K → Matrix (Fin 3) (Fin 3) E)
    (p : MvPolynomial (Fin 4) K) (hp : p ≠ 0)
    (h : ∀ x, MvPolynomial.eval x p ≠ 0 →
      LocalEquation L (x 0) (x 1) (x 2) (x 3)
        (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3))) :
    ∃ s ∈ (cofinite : Filter K), ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ t ∈ s,
      LocalEquation L x y z t (f x) (f y) (f z) (f t) := by
  apply exists_cofinite_rectangle f L
  simpa [IteratedCofinite.Holds, Fin.cases, Fin.induction, Fin.induction.go] using
    IteratedCofinite.mono (IteratedCofinite.polynomial_ne_zero p hp) h

/-- The same extension retains the original domain of every input and output.
The values assigned outside that domain play no role in the hypothesis. -/
theorem rectangle_of_principal_open_on [Field K] (f : K → K)
    (hf : Function.Injective f) (L : K → Matrix (Fin 3) (Fin 3) E)
    (d : Set K) (hd : d ∈ (cofinite : Filter K))
    (p : MvPolynomial (Fin 4) K) (hp : p ≠ 0)
    (h : ∀ x, MvPolynomial.eval x p ≠ 0 → (∀ i, x i ∈ d) → (∀ i, f (x i) ∈ d) →
      LocalEquation L (x 0) (x 1) (x 2) (x 3)
        (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3))) :
    ∃ s ∈ (cofinite : Filter K), ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ t ∈ s,
      LocalEquation L x y z t (f x) (f y) (f z) (f t) := by
  apply exists_cofinite_rectangle f L
  simpa [IteratedCofinite.Holds, Fin.cases, Fin.induction, Fin.induction.go] using
    IteratedCofinite.mono
      (IteratedCofinite.and
        (IteratedCofinite.and (IteratedCofinite.polynomial_ne_zero p hp)
          (IteratedCofinite.all_mem d hd))
        (IteratedCofinite.all_mem (f ⁻¹' d) (hf.tendsto_cofinite hd)))
      (fun x hx ↦ h x hx.1.1 hx.1.2 hx.2)

end IntegrableSystems.Simplex.GenericDomainMatrixEquation
