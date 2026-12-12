module

public import IntegrableSystems.Simplex.CoordinatewiseMatrixCofinite

/-!
# Generic-chart obstruction for arbitrary shared three-by-three generators

A generator on a cofinite label domain is constrained only where a nonzero polynomial
in the four inputs is nonzero and all input and output labels belong to that domain.
No rationality or regularity is imposed on the generator. Faithfulness forces the
coordinatewise bijection to be involutive cofinitely. Noninvolutive translations over
an infinite field are therefore excluded, including genuinely partial generators.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.CoordinatewiseGenericMatrixOrigin

open Filter TrackT LocalTetrahedron3x3 CoordinatewiseFourSimplex

variable {K E : Type*} [Field K] [Field E]

/-- Generic local existence, with every original input and output domain guard retained. -/
def RealizesOnOpen (f : K → K) (L : K → Matrix (Fin 3) (Fin 3) E) (d : Set K) : Prop :=
  ∃ p : MvPolynomial (Fin 4) K, p ≠ 0 ∧
    ∀ x, MvPolynomial.eval x p ≠ 0 → (∀ i, x i ∈ d) → (∀ i, f (x i) ∈ d) →
      LocalEquation L (x 0) (x 1) (x 2) (x 3)
        (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3))

/-- An arbitrary shared generator repeats cofinitely even when its local equation
is required only on a generic chart of its original domain. -/
theorem twice (f : K ≃ K) (L : K → Matrix (Fin 3) (Fin 3) E) (d : Set K)
    (hd : d ∈ (cofinite : Filter K)) (h : RealizesOnOpen f L d) :
    ∀ᶠ x in cofinite, L (f (f x)) = L x := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨s, hs, hlocal⟩ := GenericDomainMatrixEquation.rectangle_of_principal_open_on
    f f.injective L d hd p hp he
  exact CoordinatewiseMatrixCofinite.twice f L s hs hlocal

/-- Faithfulness is needed only on the original cofinite domain. -/
theorem eventually_involutive_of_injOn (f : K ≃ K)
    (L : K → Matrix (Fin 3) (Fin 3) E) (d : Set K)
    (hd : d ∈ (cofinite : Filter K)) (h : RealizesOnOpen f L d) (hL : Set.InjOn L d) :
    ∀ᶠ x in cofinite, f (f x) = x := by
  filter_upwards [twice f L d hd h, hd,
    f.injective.tendsto_cofinite (f.injective.tendsto_cofinite hd)]
    with x he hx hffx using hL hffx hx he

/-- Removing algebraic exceptional inputs cannot restore a faithful translation
realization by arbitrary shared three-by-three generators. -/
theorem translation_not_injOn [Infinite K] (c : K) (hc : c + c ≠ 0)
    (L : K → Matrix (Fin 3) (Fin 3) E) (d : Set K)
    (hd : d ∈ (cofinite : Filter K)) (h : RealizesOnOpen (shift c) L d) :
    ¬ Set.InjOn L d := by
  intro hL
  obtain ⟨x, hx⟩ := (eventually_involutive_of_injOn (shift c) L d hd h hL).exists
  exact hc (by simpa [shift, add_assoc] using hx)

/-- Arbitrary functions may genuinely be defined only on the retained domain. -/
def PartialRealizesOnOpen (f : K → K) (d : Set K)
    (L : d → Matrix (Fin 3) (Fin 3) E) : Prop :=
  ∃ p : MvPolynomial (Fin 4) K, p ≠ 0 ∧
    ∀ x, MvPolynomial.eval x p ≠ 0 →
      ∀ (hi : ∀ i, x i ∈ d) (ho : ∀ i, f (x i) ∈ d),
      LocalEquation L ⟨x 0, hi 0⟩ ⟨x 1, hi 1⟩ ⟨x 2, hi 2⟩ ⟨x 3, hi 3⟩
        ⟨f (x 0), ho 0⟩ ⟨f (x 1), ho 1⟩ ⟨f (x 2), ho 2⟩ ⟨f (x 3), ho 3⟩

/-- A totalization used only to apply the cofinite theorem; no equation is assumed
at a label outside the original domain. -/
noncomputable def extend {d : Set K} (L : d → Matrix (Fin 3) (Fin 3) E)
    (x : K) : Matrix (Fin 3) (Fin 3) E := by
  classical
  exact if hx : x ∈ d then L ⟨x, hx⟩ else 0

omit [Field K] in
/-- Totalization preserves every actual value on the original domain. -/
theorem extend_at {d : Set K} (L : d → Matrix (Fin 3) (Fin 3) E) (x : K) (hx : x ∈ d) :
    extend L x = L ⟨x, hx⟩ := by
  classical
  simp [extend, hx]

omit [Field K] in
/-- Faithfulness of a partial generator gives injectivity on precisely its domain. -/
theorem extend_injOn {d : Set K} (L : d → Matrix (Fin 3) (Fin 3) E)
    (hL : Function.Injective L) : Set.InjOn (extend L) d :=
  fun x hx y hy he ↦ congrArg Subtype.val (hL (by
    simpa only [extend_at L x hx, extend_at L y hy] using he))

/-- Only admissible interactions are transferred from a partial generator. -/
theorem extend_realizes {f : K → K} {d : Set K} {L : d → Matrix (Fin 3) (Fin 3) E}
    (h : PartialRealizesOnOpen f d L) : RealizesOnOpen f (extend L) d := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p, hp, fun x hx hi ho ↦ ?_⟩
  simpa only [LocalEquation, extend_at L _ (hi 0), extend_at L _ (hi 1),
    extend_at L _ (hi 2), extend_at L _ (hi 3), extend_at L _ (ho 0),
    extend_at L _ (ho 1), extend_at L _ (ho 2), extend_at L _ (ho 3)]
    using he x hx hi ho

/-- A faithful partial generator forces the coordinatewise bijection to be
involutive outside a finite exceptional set. -/
theorem partial_eventually_involutive (f : K ≃ K) (d : Set K)
    (hd : d ∈ (cofinite : Filter K)) (L : d → Matrix (Fin 3) (Fin 3) E)
    (h : PartialRealizesOnOpen f d L) (hL : Function.Injective L) :
    ∀ᶠ x in cofinite, f (f x) = x :=
  eventually_involutive_of_injOn f (extend L) d hd (extend_realizes h) (extend_injOn L hL)

/-- The generic translation exclusion applies to genuinely partial arbitrary
generators, including singular and nonrational families. -/
theorem partial_translation_not_faithful [Infinite K] (c : K) (hc : c + c ≠ 0)
    (d : Set K) (hd : d ∈ (cofinite : Filter K))
    (L : d → Matrix (Fin 3) (Fin 3) E) (h : PartialRealizesOnOpen (shift c) d L) :
    ¬ Function.Injective L :=
  fun hL ↦ translation_not_injOn c hc (extend L) d hd (extend_realizes h) (extend_injOn L hL)

/-- No choice of a cofinite label chart and polynomial exceptional set restores
a faithful arbitrary shared three-by-three generator for a noninvolutive translation. -/
theorem not_exists_generic_translation_generator [Infinite K] (c : K) (hc : c + c ≠ 0) :
    ¬ ∃ d : Set K, d ∈ (cofinite : Filter K) ∧
      ∃ L : d → Matrix (Fin 3) (Fin 3) E,
        Function.Injective L ∧ PartialRealizesOnOpen (shift c) d L := by
  rintro ⟨d, hd, L, hL, h⟩
  exact partial_translation_not_faithful c hc d hd L h hL

/-- The exclusion retains the accepted one-coordinate vector label presentation. -/
theorem vector_translation_not_injOn [Infinite K] (c : K) (hc : c + c ≠ 0)
    (d : Set K) (hd : d ∈ (cofinite : Filter K))
    (L : (Fin 1 → K) → Matrix (Fin 3) (Fin 3) E)
    (h : RealizesOnOpen (shift c) (fun x ↦ L (fun _ ↦ x)) d) :
    ¬ Set.InjOn L {v | v 0 ∈ d} := by
  intro hL
  exact translation_not_injOn c hc _ d hd h
    (fun x hx y hy he ↦ congrFun (hL hx hy he) 0)

/-- Strong slaving and the full four-simplex identity coexist with exclusion of
every faithful shared three-by-three generator on a generic chart. -/
theorem strong_counterexample [Infinite K] (c : K) (hc : c + c ≠ 0) :
    Slaving.StronglySlavedFourth (vectorMap (shift c)) Set.univ ∧
    (∀ q, FourSimplex.leftPath (vectorMap (shift c)) q =
      FourSimplex.rightPath (vectorMap (shift c)) q) ∧
    ¬ ∃ d : Set K, d ∈ (cofinite : Filter K) ∧
      ∃ L : (Fin 1 → K) → Matrix (Fin 3) (Fin 3) E,
        Set.InjOn L {v | v 0 ∈ d} ∧
          RealizesOnOpen (shift c) (fun x ↦ L (fun _ ↦ x)) d := by
  refine ⟨stronglySlavedFourth _ (shift c).injective, vector_fourSimplex _, ?_⟩
  rintro ⟨d, hd, L, hL, h⟩
  exact vector_translation_not_injOn c hc d hd L h hL

/-- The rational increment-one instance has no generic arbitrary partial generator
over any matrix coefficient field. -/
theorem rational_translation_no_generic_origin :
    ¬ ∃ d : Set ℚ, d ∈ (cofinite : Filter ℚ) ∧
      ∃ L : d → Matrix (Fin 3) (Fin 3) E,
        Function.Injective L ∧ PartialRealizesOnOpen (shift 1) d L :=
  not_exists_generic_translation_generator 1 (by norm_num)

end IntegrableSystems.Simplex.CoordinatewiseGenericMatrixOrigin
