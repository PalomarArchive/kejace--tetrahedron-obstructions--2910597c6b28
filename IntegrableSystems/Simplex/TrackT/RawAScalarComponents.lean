module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelected

/-!
# Exact point-set branches of the raw shape-A scalar subsystem

The five equations are the scalar part of the matrix-verified corr-A relation.
The component terminology below concerns solution sets over fields only: no
minimal-prime, primary-ideal, irreducibility, or dimension claim is made here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RawAScalarComponents

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- The five raw scalar equations, with scalar input blocks `x,y,z` and outputs `u,v,w`. -/
def Relation (x y z u v w : K) (t r : Fin 5 → K) : Prop :=
  u * r 0 = x * t 0 ∧ u * r 1 = y * t 1 ∧
  v * r 2 = x * t 2 ∧ v * r 3 = y * t 3 ∧ w * r 4 = z * t 4

/-- The quartic constraint cutting out the main solution-set branch. -/
def cross (t r : Fin 5 → K) : K := r 0 * r 3 * t 1 * t 2 - r 1 * r 2 * t 0 * t 3

/-- The raw scalar equations together with the quartic constraint. -/
def Main (x y z u v w : K) (t r : Fin 5 → K) : Prop :=
  Relation x y z u v w t r ∧ cross t r = 0

/-- The exceptional solution-set branch retains the independent fifth scalar equation. -/
def Exceptional (x y z u v w : K) (t r : Fin 5 → K) : Prop :=
  u = 0 ∧ v = 0 ∧ x = 0 ∧ y = 0 ∧ w * r 4 = z * t 4

/-- The exact core/scalar splitting of the matrix-verified corr-A equations. -/
theorem corrA_iff_core_scalar (x y z t u v w r : Fin 5 → K) :
    CorrA x y z t u v w r ↔ CoreA x y z u v w ∧
      Relation (x 4) (y 4) (z 4) (u 4) (v 4) (w 4) t r :=
  let flip := fun {a b c d : K} (h : a * b = c * d) ↦
    (mul_comm b a).trans (h.trans (mul_comm c d))
  ⟨fun ⟨h0, h1, h2, h3, h4, h5, s0, s1, h6, h7, h8, s2, s3, s4⟩ ↦
    ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩,
      ⟨flip s0, flip s1, flip s2, flip s3, flip s4⟩⟩,
    fun ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨s0, s1, s2, s3, s4⟩⟩ ↦
      ⟨h0, h1, h2, h3, h4, h5, flip s0, flip s1, h6, h7, h8,
        flip s2, flip s3, flip s4⟩⟩

/-- Every raw solution has its quartic constraint annihilated by the first scalar output. -/
theorem mul_cross_u (x y z u v w : K) (t r : Fin 5 → K)
    (hr : Relation x y z u v w t r) : u * cross t r = 0 := by
  dsimp [cross]
  linear_combination (r 3 * t 1 * t 2) * hr.1 - (r 2 * t 0 * t 3) * hr.2.1 -
    (r 3 * t 0 * t 1) * hr.2.2.1 + (r 2 * t 0 * t 1) * hr.2.2.2.1

/-- The same quartic constraint is annihilated by the second scalar output. -/
theorem mul_cross_v (x y z u v w : K) (t r : Fin 5 → K)
    (hr : Relation x y z u v w t r) : v * cross t r = 0 := by
  dsimp [cross]
  linear_combination (r 0 * t 1 * t 2) * hr.2.2.2.1 -
    (r 1 * t 0 * t 3) * hr.2.2.1 - (r 0 * t 2 * t 3) * hr.2.1 +
    (r 1 * t 2 * t 3) * hr.1

/-- With both first scalar outputs zero, a nonzero first input forces the quartic constraint. -/
theorem cross_eq_zero_of_x_ne (x y z u v w : K) (t r : Fin 5 → K)
    (hr : Relation x y z u v w t r) (hu : u = 0) (hv : v = 0) (hx : x ≠ 0) :
    cross t r = 0 := by
  simp_all [Relation, cross]

/-- A nonzero second input gives the corresponding boundary cancellation. -/
theorem cross_eq_zero_of_y_ne (x y z u v w : K) (t r : Fin 5 → K)
    (hr : Relation x y z u v w t r) (hu : u = 0) (hv : v = 0) (hy : y ≠ 0) :
    cross t r = 0 := by
  simp_all [Relation, cross]

/-- Exact coverage by the main and exceptional solution sets over every field. -/
theorem relation_iff_main_or_exceptional (x y z u v w : K) (t r : Fin 5 → K) :
    Relation x y z u v w t r ↔ Main x y z u v w t r ∨ Exceptional x y z u v w t r :=
  ⟨fun hr ↦ Classical.byCases (p := cross t r = 0)
    (fun hC ↦ Or.inl ⟨hr, hC⟩)
    (fun hC ↦
      let hu := (mul_eq_zero.mp (mul_cross_u x y z u v w t r hr)).resolve_right hC
      let hv := (mul_eq_zero.mp (mul_cross_v x y z u v w t r hr)).resolve_right hC
      let hx : x = 0 := Classical.byContradiction
        (fun hx ↦ hC (cross_eq_zero_of_x_ne x y z u v w t r hr hu hv hx))
      let hy : y = 0 := Classical.byContradiction
        (fun hy ↦ hC (cross_eq_zero_of_y_ne x y z u v w t r hr hu hv hy))
      Or.inr ⟨hu, hv, hx, hy, hr.2.2.2.2⟩),
    fun h ↦ h.elim And.left
      (fun ⟨hu, hv, hx, hy, h5⟩ ↦ by simp [Relation, hu, hv, hx, hy, h5])⟩

/-- Exact scalar branch coverage inside the original 6 × 6 local equation. -/
theorem localEquation_shapeA_iff_core_scalar_branches (x y z t u v w r : Fin 5 → K) :
    LocalEquation shapeA x y z t u v w r ↔ CoreA x y z u v w ∧
      (Main (x 4) (y 4) (z 4) (u 4) (v 4) (w 4) t r ∨
        Exceptional (x 4) (y 4) (z 4) (u 4) (v 4) (w 4) t r) :=
  (localEquation_shapeA_iff x y z t u v w r).trans
    ((corrA_iff_core_scalar x y z t u v w r).trans
      (and_congr Iff.rfl (relation_iff_main_or_exceptional _ _ _ _ _ _ t r)))

/-- The main branch has points outside the exceptional branch over every field. -/
theorem main_only_control :
    Main (1 : K) 1 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ¬ Exceptional (1 : K) 1 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) := by
  norm_num [Main, Exceptional, Relation, cross]

/-- The exceptional branch has points outside the main branch over every field. -/
theorem exceptional_only_control :
    Exceptional (0 : K) 0 1 0 0 1 ![0, 1, 1, 0, 1] ![1, 0, 0, 1, 1] ∧
      ¬ Main (0 : K) 0 1 0 0 1 ![0, 1, 1, 0, 1] ![1, 0, 0, 1, 1] := by
  norm_num [Main, Exceptional, Relation, cross]

/-- The two solution-set branches intersect, so their cover is not asserted disjoint. -/
theorem intersection_control :
    Main (0 : K) 0 0 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      Exceptional (0 : K) 0 0 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  norm_num [Main, Exceptional, Relation, cross]

/-- The sufficient chart where all eight scalar input coordinates are units. -/
def InputTorus (x y z : K) (t : Fin 5 → K) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ ∀ i, t i ≠ 0

/-- The fourth output determined by three nonzero scalar-output parameters. -/
def paramR (x y z : K) (t : Fin 5 → K) (p q s : K) : Fin 5 → K :=
  ![x * t 0 / p, y * t 1 / p, x * t 2 / q, y * t 3 / q, z * t 4 / s]

/-- Every scalar solution on the input torus has three nonzero scalar-output parameters. -/
theorem parameters_ne_zero (x y z u v w : K) (t r : Fin 5 → K)
    (ht : InputTorus x y z t) (hr : Relation x y z u v w t r) :
    u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 :=
  ⟨(mul_ne_zero_iff.mp (hr.1.trans_ne (mul_ne_zero ht.1 (ht.2.2.2 0)))).1,
    (mul_ne_zero_iff.mp (hr.2.2.1.trans_ne (mul_ne_zero ht.1 (ht.2.2.2 2)))).1,
    (mul_ne_zero_iff.mp (hr.2.2.2.2.trans_ne (mul_ne_zero ht.2.2.1 (ht.2.2.2 4)))).1⟩

/-- Three nonzero output scalar parameters always give a raw scalar solution. -/
theorem relation_param (x y z : K) (t : Fin 5 → K) (p q s : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) :
    Relation x y z p q s t (paramR x y z t p q s) := by
  simp [Relation, paramR, mul_div_cancel₀, hp, hq, hs]

/-- With the three output scalar units fixed, the five equations uniquely determine `r`. -/
theorem relation_iff_paramR (x y z u v w : K) (t r : Fin 5 → K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Relation x y z u v w t r ↔ r = paramR x y z t u v w := by
  simp [Relation, paramR, funext_iff, Fin.forall_fin_succ,
    eq_div_iff hu, eq_div_iff hv, eq_div_iff hw, mul_comm]

/-- On the eight-input unit torus, the raw scalar fibre has exactly three free unit parameters. -/
theorem relation_iff_parameters (x y z u v w : K) (t r : Fin 5 → K)
    (ht : InputTorus x y z t) :
    Relation x y z u v w t r ↔ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ r = paramR x y z t u v w :=
  ⟨fun hr ↦
    let hn := parameters_ne_zero x y z u v w t r ht hr
    ⟨hn.1, hn.2.1, hn.2.2, (relation_iff_paramR x y z u v w t r hn.1 hn.2.1 hn.2.2).1 hr⟩,
    fun ⟨hu, hv, hw, hR⟩ ↦ (relation_iff_paramR x y z u v w t r hu hv hw).2 hR⟩

/-- The scalar input torus is nonempty over every field. -/
theorem inputTorus_control : InputTorus (1 : K) 1 1 (fun _ ↦ 1) := by
  norm_num [InputTorus]

end IntegrableSystems.Simplex.TrackT.RawAScalarComponents
