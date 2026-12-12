module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

/-!
# Explicit freedom in the four local-tetrahedron correspondences (Track T3)

The equations are Chirkov–Konstantinou-Rizos, arXiv:2403.17070, §3, (9)–(12).
Unit rescalings preserve every A/B/C solution. B additionally leaves its fifth
`w` coordinate entirely free. These are exact algebraic statements, not a
classification of generic fibres, and no selected map is asserted to be nonunique.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

variable {K : Type*} [CommRing K]

private theorem unit_pair (a : Kˣ) (b c : K) :
    ((a : K) * b) * ((↑(a⁻¹) : K) * c) = b * c := by
  simpa using mul_mul_mul_comm (a : K) b (↑(a⁻¹) : K) c

/-- A unit rescales the first column of A's `u` block and inversely rescales
its matching row of the `v` block. Every local solution is preserved. -/
theorem shapeA_unit_gauge_iff (a : Kˣ) (x y z t u v w r : Fin 5 → K) :
    LocalEquation shapeA x y z t
      ![(a : K) * u 0, u 1, (a : K) * u 2, u 3, u 4]
      ![(↑(a⁻¹) : K) * v 0, (↑(a⁻¹) : K) * v 1, v 2, v 3, v 4] w r ↔
      LocalEquation shapeA x y z t u v w r := by
  simp [localEquation_shapeA_iff, CorrA, unit_pair]

/-- The same unit gauge preserves every B solution. -/
theorem shapeB_unit_gauge_iff (a : Kˣ) (x y z t u v w r : Fin 5 → K) :
    LocalEquation shapeB x y z t
      ![(a : K) * u 0, u 1, (a : K) * u 2, u 3, u 4]
      ![(↑(a⁻¹) : K) * v 0, (↑(a⁻¹) : K) * v 1, v 2, v 3, v 4] w r ↔
      LocalEquation shapeB x y z t u v w r := by
  simp [localEquation_shapeB_iff, CorrB, unit_pair]

/-- In B, the fifth `w` coordinate is invisible to the local equation, at every input. -/
theorem shapeB_free_w5_iff (a : K) (x y z t u v w r : Fin 5 → K) :
    LocalEquation shapeB x y z t u v (Function.update w 4 a) r ↔
      LocalEquation shapeB x y z t u v w r := by
  simp [localEquation_shapeB_iff, CorrB, Function.update]

/-- A unit rescales C's first/fourth `u` coordinates and inversely rescales `w₁`.
In particular this operation preserves nonzero support. -/
theorem shapeC_unit_gauge_iff (a : Kˣ) (x y z t u v w r : Fin 4 → K) :
    LocalEquation shapeC x y z t
      ![(a : K) * u 0, u 1, u 2, (a : K) * u 3] v
      ![(↑(a⁻¹) : K) * w 0, w 1, w 2, w 3] r ↔
      LocalEquation shapeC x y z t u v w r := by
  simp [localEquation_shapeC_iff, CorrC, unit_pair]

/-- A diagonal A-block with unit first entry. -/
def diagA (a : Kˣ) : Fin 5 → K := ![(a : K), 0, 0, 1, 1]

/-- The all-identity A input has a unit-parameter family of solutions. -/
theorem shapeA_identity_fibre (a : Kˣ) :
    LocalEquation shapeA (diagA 1) (diagA 1) (diagA 1) (diagA 1)
      (diagA a) (diagA (a⁻¹)) (diagA 1) (diagA 1) := by
  simp [localEquation_shapeA_iff, CorrA, diagA]

/-- Every varying A block in the identity fibre is invertible, with the displayed inverse. -/
theorem shapeA_diagA_mul_inverse (a : Kˣ) :
    shapeA (diagA a) * shapeA (diagA (a⁻¹)) = 1 := by
  simp [shapeA, diagA, Matrix.one_fin_three]

/-- The unit parameter is recoverable from the first A coordinate. -/
theorem diagA_injective : Function.Injective (diagA (K := K)) := by
  intro a b h
  exact Units.ext (congrFun h 0)

/-- A has two different outputs over the zero input in every nontrivial commutative ring. -/
theorem shapeA_nonunique [Nontrivial K] :
    ∃ u u' : Fin 5 → K, u ≠ u' ∧
      LocalEquation shapeA 0 0 0 0 u 0 0 0 ∧ LocalEquation shapeA 0 0 0 0 u' 0 0 0 :=
  ⟨![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], fun h ↦ zero_ne_one (congrFun h 0),
    shapeA_zero_fibre 0, shapeA_zero_fibre 1⟩

/-- B has two different outputs over the zero input in every nontrivial commutative ring. -/
theorem shapeB_nonunique [Nontrivial K] :
    ∃ u u' : Fin 5 → K, u ≠ u' ∧
      LocalEquation shapeB 0 0 0 0 u 0 0 0 ∧ LocalEquation shapeB 0 0 0 0 u' 0 0 0 :=
  ⟨![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], fun h ↦ zero_ne_one (congrFun h 0),
    shapeB_zero_fibre 0, shapeB_zero_fibre 1⟩

/-- C has two different outputs over the zero input in every nontrivial commutative ring. -/
theorem shapeC_nonunique [Nontrivial K] :
    ∃ u u' : Fin 4 → K, u ≠ u' ∧
      LocalEquation shapeC 0 0 0 0 u 0 0 0 ∧ LocalEquation shapeC 0 0 0 0 u' 0 0 0 :=
  ⟨![0, 0, 0, 0], ![1, 0, 0, 0], fun h ↦ zero_ne_one (congrFun h 0),
    shapeC_zero_fibre 0, shapeC_zero_fibre 1⟩

/-- D has two different outputs over every input in every nontrivial commutative ring. -/
theorem shapeD_nonunique [Nontrivial K] (x y z t : Fin 3 → K) :
    ∃ u u' v w r : Fin 3 → K, u ≠ u' ∧
      LocalEquation shapeD x y z t u v w r ∧ LocalEquation shapeD x y z t u' v w r :=
  ⟨![0, 0, 0], ![1, 0, 0], _, _, _, fun h ↦ zero_ne_one (congrFun h 0),
    shapeD_solution x y z t _, shapeD_solution x y z t _⟩

omit [CommRing K] in
/-- The freely changeable fifth B coordinate parametrizes distinct outputs. -/
theorem shapeB_free_w5_injective (w : Fin 5 → K) :
    Function.Injective (fun a : K ↦ Function.update w 4 a) := by
  intro a b h
  simpa using congrFun h 4

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3
