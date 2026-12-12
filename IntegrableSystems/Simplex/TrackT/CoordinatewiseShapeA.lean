module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

/-!
# Shape-A rigidity for a coordinatewise bijection

We study the literal local equations for `(x,y,z,t) ↦ (f x,f y,f z,f t)`.
No invertibility assumption is made on the matrix blocks. The coefficient
field and the label carrier are independent.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.CoordinatewiseShapeA

open LocalTetrahedron3x3

variable {X E : Type*} [Field E]

/-- The scalar correspondence for a shared shape-A family and one coordinatewise update. -/
def Obeys (f : X → X) (L : X → Fin 5 → E) : Prop :=
  ∀ x y z t, CorrA (L x) (L y) (L z) (L t) (L (f x)) (L (f y)) (L (f z)) (L (f t))

/-- Preserving all pairwise products forces every scalar value to repeat after two updates. -/
theorem twice_of_pair_product (f : X → X) (a : X → E)
    (h : ∀ x y, a (f x) * a (f y) = a x * a y) (x : X) : a (f (f x)) = a x := by
  classical
  by_cases hz : ∀ z, a z = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨q, hq⟩ := hz
  have hq' : a (f q) ≠ 0 := by
    intro h0
    have hh := h q q
    rw [h0, zero_mul] at hh
    exact hq (mul_self_eq_zero.mp hh.symm)
  apply mul_right_cancel₀ (mul_ne_zero hq' hq')
  linear_combination a (f q) * h (f x) q + a q * h x q - a x * h q q

/-- The upper-left entry repeats after two coordinatewise updates. -/
theorem upper_left_twice (f : X → X) (L : X → Fin 5 → E) (h : Obeys f L) (x : X) :
    L (f (f x)) 0 = L x 0 :=
  twice_of_pair_product f (fun y ↦ L y 0) (fun y z ↦ (h y z y y).1) x

/-- The lower-right entry of the two-by-two block repeats after two updates. -/
theorem lower_right_twice (f : X → X) (L : X → Fin 5 → E) (h : Obeys f L) (x : X) :
    L (f (f x)) 3 = L x 3 := by
  apply twice_of_pair_product f (fun y ↦ L y 3) _ x
  intro y z
  rcases h y y z y with ⟨_, _, _, _, _, _, _, _, _, _, hd, _⟩
  exact hd

/-- The isolated scalar block repeats after two updates. -/
theorem scalar_twice (f : X → X) (L : X → Fin 5 → E) (h : Obeys f L) (x : X) :
    L (f (f x)) 4 = L x 4 := by
  apply twice_of_pair_product f (fun y ↦ L y 4) _ x
  intro y z
  rcases h y y z y with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he⟩
  exact he

/-- The lower-left entry repeats, including its identically-zero branch. -/
theorem lower_left_twice (f : X → X) (L : X → Fin 5 → E) (h : Obeys f L) (x : X) :
    L (f (f x)) 2 = L x 2 := by
  classical
  by_cases hz : ∀ z, L z 2 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  rcases h (f (f x)) x z x with ⟨_, _, _, _, _, _, _, _, hc, _⟩
  rcases h x x z x with ⟨_, _, _, _, _, _, _, _, hc', _⟩
  rw [upper_left_twice f L h x] at hc
  exact mul_right_cancel₀ hz (add_right_cancel (hc.symm.trans hc'))

/-- Surjectivity supplies the two preimages needed to compare the upper-right entry. -/
theorem upper_right_twice (f : X ≃ X) (L : X → Fin 5 → E) (h : Obeys f L) (x : X) :
    L (f (f x)) 1 = L x 1 := by
  classical
  by_cases hz : ∀ z, L z 1 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have hb := (h (f x) x (f.symm z) x).2.2.1
  have hb' := (h (f.symm x) x (f.symm z) x).2.2.1
  simp only [Equiv.apply_symm_apply, upper_left_twice f L h x] at hb hb'
  exact mul_right_cancel₀ hz (add_right_cancel (hb.trans hb'.symm))

/-- Every entry of a shared shape-A generator is invariant under the square of the bijection. -/
theorem twice (f : X ≃ X) (L : X → Fin 5 → E) (h : Obeys f L) (x : X) :
    L (f (f x)) = L x := by
  funext i
  fin_cases i
  · exact upper_left_twice f L h x
  · exact upper_right_twice f L h x
  · exact lower_left_twice f L h x
  · exact lower_right_twice f L h x
  · exact scalar_twice f L h x

/-- A faithful literal shape-A realization forces the coordinatewise bijection to be involutive.
Only local existence is assumed; the generators may be singular. -/
theorem involutive_of_faithful (f : X ≃ X) (L : X → Fin 5 → E)
    (hL : Function.Injective (fun x ↦ shapeA (L x)))
    (h : ∀ x y z t, LocalEquation (fun x ↦ shapeA (L x)) x y z t
      (f x) (f y) (f z) (f t)) : Function.Involutive f := by
  have ho : Obeys f L := fun x y z t ↦ (localEquation_shapeA_iff _ _ _ _ _ _ _ _).mp
    (h x y z t)
  intro x
  exact hL (congrArg shapeA (twice f L ho x))

/-- A bijection with a nontrivial square has no faithful shared shape-A local realization. -/
theorem not_faithful (f : X ≃ X) (hf : ¬ Function.Involutive f) (L : X → Fin 5 → E)
    (h : ∀ x y z t, LocalEquation (fun x ↦ shapeA (L x)) x y z t
      (f x) (f y) (f z) (f t)) : ¬ Function.Injective (fun x ↦ shapeA (L x)) :=
  fun hL ↦ hf (involutive_of_faithful f L hL h)

/-- The obstruction survives a shared injective relabeling retaining all original interactions. -/
theorem not_faithful_relabeling {Y : Type*} (f : X ≃ X)
    (hf : ¬ Function.Involutive f) (e : X ↪ Y) (L : Y → Fin 5 → E)
    (h : ∀ x y z t, LocalEquation (fun x ↦ shapeA (L x)) (e x) (e y) (e z) (e t)
      (e (f x)) (e (f y)) (e (f z)) (e (f t))) :
    ¬ Function.Injective (fun x ↦ shapeA (L x)) :=
  fun hL ↦ not_faithful f hf (fun x ↦ L (e x)) h (hL.comp e.injective)

end IntegrableSystems.Simplex.TrackT.CoordinatewiseShapeA
