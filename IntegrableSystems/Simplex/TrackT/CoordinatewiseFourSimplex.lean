module

public import IntegrableSystems.Simplex.TrackT.CoordinatewiseShapeA
public import IntegrableSystems.Simplex.TrackT.SlavedFourth

/-!
# Coordinatewise four-simplex maps and a strong-slaving obstruction

Applying one function independently to each of four factors solves the full
four-simplex equation: both paths apply it twice to each of the ten slots.
For bijections, faithful shape-A local existence forces that square to be the
identity. Translation by a scalar whose double is nonzero therefore gives a
strongly slaved counterexample on the whole space. Matrix coefficients may
belong to any field, independently of the label ring.

The translation instance belongs to the published zero-amalgam construction
of Bardakov et al., arXiv:2206.08906v1, Theorem 4.7, applied to the translation
Yang--Baxter maps of Example 2.2(1). We check the four-simplex identity directly.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.CoordinatewiseFourSimplex

open LocalTetrahedron3x3

variable {X K E : Type*}

/-- Apply the same function independently to all four factors. -/
def map (f : X → X) (q : Quadruple X) : Quadruple X :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

/-- Both actual paths apply the function twice to every slot; no bijectivity is needed. -/
theorem fourSimplex (f : X → X) (q : FourSimplex.State X) :
    FourSimplex.leftPath (map f) q = FourSimplex.rightPath (map f) q := by
  funext i
  fin_cases i <;> rfl

/-- The one-coordinate-factor presentation used by the accepted slaving predicates. -/
def vectorMap (f : K → K) : Quadruple (Fin 1 → K) → Quadruple (Fin 1 → K) :=
  map (fun x i ↦ f (x i))

/-- The vector presentation satisfies the full four-simplex equation on the whole space. -/
theorem vector_fourSimplex (f : K → K) (q : FourSimplex.State (Fin 1 → K)) :
    FourSimplex.leftPath (vectorMap f) q = FourSimplex.rightPath (vectorMap f) q :=
  fourSimplex _ q

/-- The first three output factors are independent of the fourth input. -/
theorem closedFirstThree (f : K → K) :
    Slaving.ClosedFirstThree (vectorMap f) Set.univ := by
  rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ rfl rfl rfl
  exact ⟨rfl, rfl, rfl⟩

/-- Injectivity ensures that changing the fourth input from zero to one changes its output. -/
theorem active [CommRing K] [Nontrivial K] (f : K → K) (hf : Function.Injective f) :
    Slaving.Active (vectorMap f) Set.univ 0 := by
  refine ⟨(0, 0, 0, 0), trivial, (0, 0, 0, 1), trivial, ?_, ?_⟩
  · simp [Slaving.DiffersOnlyAt, Fin.eq_zero]
  · intro h
    exact one_ne_zero (hf (congrFun h 0))

/-- A coordinatewise injection is strongly slaved in the accepted one-coordinate convention. -/
theorem stronglySlavedFourth [CommRing K] [Nontrivial K]
    (f : K → K) (hf : Function.Injective f) :
    Slaving.StronglySlavedFourth (vectorMap f) Set.univ :=
  ⟨closedFirstThree f, 0, active f hf⟩

/-- Lift a scalar bijection to the one-coordinate label carrier. -/
def vectorEquiv (f : K ≃ K) : (Fin 1 → K) ≃ (Fin 1 → K) where
  toFun x i := f (x i)
  invFun x i := f.symm (x i)
  left_inv x := by funext i; exact f.symm_apply_apply (x i)
  right_inv x := by funext i; exact f.apply_symm_apply (x i)

/-- The vector lift can be involutive only if the original scalar bijection is. -/
theorem involutive_of_vector (f : K ≃ K) (h : Function.Involutive (vectorEquiv f)) :
    Function.Involutive f := by
  intro x
  exact congrFun (h (fun _ ↦ x)) 0

/-- Exclude faithful shape-A realizations of a noninvolutive scalar bijection's vector map. -/
theorem not_faithful [Field E] (f : K ≃ K) (hf : ¬ Function.Involutive f)
    (L : (Fin 1 → K) → Fin 5 → E)
    (h : ∀ x y z t, LocalEquation (fun x ↦ shapeA (L x)) x y z t
      (vectorEquiv f x) (vectorEquiv f y) (vectorEquiv f z) (vectorEquiv f t)) :
    ¬ Function.Injective (fun x ↦ shapeA (L x)) :=
  CoordinatewiseShapeA.not_faithful (vectorEquiv f)
    (fun hi ↦ hf (involutive_of_vector f hi)) L h

/-- Translation as a bijection; the label ring need not be a field. -/
def shift [CommRing K] (c : K) : K ≃ K where
  toFun x := x + c
  invFun x := x - c
  left_inv x := add_sub_cancel_right x c
  right_inv x := sub_add_cancel x c

/-- Translation has a nontrivial square exactly when twice its increment is nonzero. -/
theorem shift_not_involutive [CommRing K] (c : K) (hc : c + c ≠ 0) :
    ¬ Function.Involutive (shift c) := by
  intro h
  have hh := h 0
  exact hc (by simpa [shift] using hh)

/-- A strongly slaved full four-simplex map without a faithful shape-A generator on the full chart.
This excludes singular generators as well; there is no local-uniqueness premise. -/
theorem strong_counterexample [CommRing K] [Nontrivial K] [Field E]
    (c : K) (hc : c + c ≠ 0) :
    Slaving.StronglySlavedFourth (vectorMap (shift c)) Set.univ ∧
    (∀ q, FourSimplex.leftPath (vectorMap (shift c)) q =
      FourSimplex.rightPath (vectorMap (shift c)) q) ∧
    ¬ ∃ L : (Fin 1 → K) → Fin 5 → E,
      Function.Injective (fun x ↦ shapeA (L x)) ∧
      ∀ x y z t, LocalEquation (fun x ↦ shapeA (L x)) x y z t
        (vectorEquiv (shift c) x) (vectorEquiv (shift c) y)
        (vectorEquiv (shift c) z) (vectorEquiv (shift c) t) := by
  refine ⟨stronglySlavedFourth _ (shift c).injective, vector_fourSimplex _, ?_⟩
  rintro ⟨L, hL, h⟩
  exact not_faithful (shift c) (shift_not_involutive c hc) L h hL

/-- A concrete characteristic-zero instance; the coefficient field remains arbitrary. -/
theorem rational_strong_counterexample [Field E] :
    Slaving.StronglySlavedFourth (vectorMap (shift (1 : ℚ))) Set.univ ∧
    (∀ q, FourSimplex.leftPath (vectorMap (shift (1 : ℚ))) q =
      FourSimplex.rightPath (vectorMap (shift (1 : ℚ))) q) ∧
    ¬ ∃ L : (Fin 1 → ℚ) → Fin 5 → E,
      Function.Injective (fun x ↦ shapeA (L x)) ∧
      ∀ x y z t, LocalEquation (fun x ↦ shapeA (L x)) x y z t
        (vectorEquiv (shift 1) x) (vectorEquiv (shift 1) y)
        (vectorEquiv (shift 1) z) (vectorEquiv (shift 1) t) :=
  strong_counterexample 1 (by norm_num)

/-- The period-two obstruction is sharp: negation has a faithful singular shape-A family. -/
theorem negation_faithful [Field K] :
    Function.Injective (fun x : K ↦ shapeA ![x, 0, 0, 0, 0]) ∧
    ∀ x y z t : K, LocalEquation (fun x ↦ shapeA ![x, 0, 0, 0, 0]) x y z t
      (-x) (-y) (-z) (-t) := by
  refine ⟨fun x y h ↦ congrArg (fun M ↦ M 0 0) h, ?_⟩
  intro x y z t
  change LocalEquation shapeA _ _ _ _ _ _ _ _
  simp [localEquation_shapeA_iff, CorrA]

end IntegrableSystems.Simplex.TrackT.CoordinatewiseFourSimplex
