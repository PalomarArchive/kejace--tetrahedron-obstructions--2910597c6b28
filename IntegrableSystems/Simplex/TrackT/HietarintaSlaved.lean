module

public import IntegrableSystems.Simplex.TrackT.SlavedFourth
public import IntegrableSystems.Simplex.GroupTetrahedronMaps

/-!
# A published affine four-simplex family with a strongly slaved fourth factor

Hietarinta, q-alg/9702006v3, section 6.8, first displayed matrix, gives
`(x,y,z,t) ↦ (x+y-z+p,z,y,-y+z+t+q)`. We verify the full four-simplex equation
over any commutative ring and both accepted slaving predicates over any
nontrivial commutative ring. The domain is the whole space.

This is a published example outside the seven-map catalogue of arXiv:2303.13333.
A faithful shape-A local realization is checked separately in `HietarintaBlockDiagonal.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HietarintaSlaved

variable {K : Type*} [CommRing K]

/-- The affine family in the first matrix of Hietarinta's section 6.8. -/
def map (p q : K) (x : Quadruple K) : Quadruple K :=
  (x.1 + x.2.1 - x.2.2.1 + p, x.2.2.1, x.2.1,
    -x.2.1 + x.2.2.1 + x.2.2.2 + q)

/-- The actual ten-factor four-simplex equation, with no denominator chart. -/
theorem fourSimplex (p q : K) (x : FourSimplex.State K) :
    FourSimplex.leftPath (map p q) x = FourSimplex.rightPath (map p q) x := by
  funext i
  fin_cases i <;> simp [FourSimplex.leftPath, FourSimplex.rightPath,
    FourSimplex.stepA, FourSimplex.stepB, FourSimplex.stepC, FourSimplex.stepD,
    FourSimplex.stepE, onQuadruple, readQuadruple, map]
  all_goals ring

/-- The same scalar family in the one-coordinate-factor convention used by slaving. -/
def vectorMap (p q : K) : Quadruple (Fin 1 → K) → Quadruple (Fin 1 → K) :=
  map (fun _ ↦ p) (fun _ ↦ q)

/-- The one-coordinate presentation satisfies the same full four-simplex equation. -/
theorem fourSimplex_vectorMap (p q : K) (x : FourSimplex.State (Fin 1 → K)) :
    FourSimplex.leftPath (vectorMap p q) x = FourSimplex.rightPath (vectorMap p q) x :=
  fourSimplex _ _ x

/-- The first three outputs ignore the whole fourth input. -/
theorem closedFirstThree (p q : K) :
    Slaving.ClosedFirstThree (vectorMap p q) Set.univ := by
  rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ rfl rfl rfl
  exact ⟨rfl, rfl, rfl⟩

/-- Varying the sole fourth-input coordinate changes the fourth output. -/
theorem active [Nontrivial K] (p q : K) :
    Slaving.Active (vectorMap p q) Set.univ 0 := by
  refine ⟨(0, 0, 0, 0), trivial, (0, 0, 0, 1), trivial, ?_, ?_⟩
  all_goals simp [Slaving.DiffersOnlyAt, vectorMap, map, Fin.eq_zero]

/-- Hietarinta's family satisfies the accepted strong slaving predicate. -/
theorem stronglySlavedFourth [Nontrivial K] (p q : K) :
    Slaving.StronglySlavedFourth (vectorMap p q) Set.univ :=
  ⟨closedFirstThree p q, 0, active p q⟩

/-- It also satisfies the accepted weak slaving predicate. -/
theorem slavedFourth [Nontrivial K] (p q : K) :
    Slaving.SlavedFourth (vectorMap p q) Set.univ :=
  ⟨0, fun x hx y hy h ↦ closedFirstThree p q x hx y hy h.1 h.2.1 h.2.2.1, active p q⟩

/-- The closed first-three-output subsystem in the displayed coordinates. -/
def core (p : K) (x : Triple K) : Triple K :=
  (x.1 + x.2.1 - x.2.2 + p, x.2.2, x.2.1)

/-- The proposed three-factor subsystem is literally the projection of the published map. -/
theorem firstThree_map (p q : K) (x : Quadruple K) :
    ((map p q x).1, (map p q x).2.1, (map p q x).2.2.1) =
      core p (x.1, x.2.1, x.2.2.1) := rfl

/-- In this particular published family, the closed subsystem is a tetrahedron map. -/
theorem core_tetrahedron (p : K) : GroupTetrahedronMaps.IsTetrahedronMap (core p) := by
  intro x
  funext i
  fin_cases i <;> simp [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
    RefactorizationPrinciple.step₁₂₃, RefactorizationPrinciple.step₁₂₄,
    RefactorizationPrinciple.step₁₃₄, RefactorizationPrinciple.step₂₃₄,
    onTriple, readTriple, core]
  all_goals ring

end IntegrableSystems.Simplex.TrackT.HietarintaSlaved
