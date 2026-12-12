module

public import IntegrableSystems.Simplex.TrackT.SlavedFourth
public import IntegrableSystems.Polygon.LayeredFourSimplex

/-!
# Coordinate transport and the pentagon exclusion for slaving

The accepted weak and strong slaving predicates are invariant under independent
bijections of each scalar coordinate, applied uniformly to the four factors, with
exactly the transported domain. This does not allow mixing scalar coordinates or
permuting output factors.

The Kashaev–Sergeev four-factor construction has no active fourth-input coordinate
on any domain: its fourth output depends only on its first and third inputs.
This excludes both slaving predicates without any pentagon or regularity premise.
It does not classify alternative matrix realizations or settle F-ORIGIN.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.Slaving

variable {K L : Type*} {d : ℕ}

/-- Independent scalar-coordinate bijections, with the coordinate order unchanged. -/
def coordinateEquiv (e : Fin d → K ≃ L) : (Fin d → K) ≃ (Fin d → L) :=
  Equiv.piCongrRight e

/-- Apply the same coordinate reparameterization to each of the four factors. -/
def quadrupleEquiv (e : Fin d → K ≃ L) :
    Quadruple (Fin d → K) ≃ Quadruple (Fin d → L) :=
  (coordinateEquiv e).prodCongr
    ((coordinateEquiv e).prodCongr ((coordinateEquiv e).prodCongr (coordinateEquiv e)))

/-- Conjugate a map by these coordinate bijections. -/
def conjugate (e : Fin d → K ≃ L)
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K)) :
    Quadruple (Fin d → L) → Quadruple (Fin d → L) :=
  fun q ↦ quadrupleEquiv e (S ((quadrupleEquiv e).symm q))

/-- Changing only coordinate `j` is preserved and reflected by this reparameterization. -/
theorem differsOnlyAt_equiv_iff (e : Fin d → K ≃ L) (j : Fin d)
    (q q' : Quadruple (Fin d → K)) :
    DiffersOnlyAt j (quadrupleEquiv e q) (quadrupleEquiv e q') ↔
      DiffersOnlyAt j q q' := by
  simp [DiffersOnlyAt, quadrupleEquiv, coordinateEquiv]

/-- Passivity is invariant on the exact image of the original domain. -/
theorem passive_conjugate_iff (e : Fin d → K ≃ L)
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (D : Set (Quadruple (Fin d → K))) (j : Fin d) :
    Passive (conjugate e S) (quadrupleEquiv e '' D) j ↔ Passive S D j := by
  simp only [Passive, Set.forall_mem_image]
  simp [conjugate, DiffersOnlyAt, quadrupleEquiv, coordinateEquiv]

/-- Activity is invariant; no witness is lost by replacing the domain with its exact image. -/
theorem active_conjugate_iff (e : Fin d → K ≃ L)
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (D : Set (Quadruple (Fin d → K))) (j : Fin d) :
    Active (conjugate e S) (quadrupleEquiv e '' D) j ↔ Active S D j := by
  simp only [Active, Set.exists_mem_image]
  simp [conjugate, DiffersOnlyAt, quadrupleEquiv, coordinateEquiv]

/-- Weak slaving is equivalent before and after independent coordinate bijections. -/
theorem slavedFourth_conjugate_iff (e : Fin d → K ≃ L)
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (D : Set (Quadruple (Fin d → K))) :
    SlavedFourth (conjugate e S) (quadrupleEquiv e '' D) ↔ SlavedFourth S D := by
  simp only [SlavedFourth, passive_conjugate_iff, active_conjugate_iff]

/-- Closure of the first three outputs is invariant on the transported domain. -/
theorem closedFirstThree_conjugate_iff (e : Fin d → K ≃ L)
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (D : Set (Quadruple (Fin d → K))) :
    ClosedFirstThree (conjugate e S) (quadrupleEquiv e '' D) ↔ ClosedFirstThree S D := by
  simp only [ClosedFirstThree, Set.forall_mem_image]
  simp [conjugate, quadrupleEquiv, coordinateEquiv]

/-- Strong slaving is equivalent before and after independent coordinate bijections. -/
theorem stronglySlavedFourth_conjugate_iff (e : Fin d → K ≃ L)
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (D : Set (Quadruple (Fin d → K))) :
    StronglySlavedFourth (conjugate e S) (quadrupleEquiv e '' D) ↔
      StronglySlavedFourth S D := by
  simp only [StronglySlavedFourth, closedFirstThree_conjugate_iff, active_conjugate_iff]

/-- In the KS formula, no coordinate of input four can change output four, on any domain. -/
theorem not_active_layered (S B : (Fin d → K) × (Fin d → K) →
    (Fin d → K) × (Fin d → K)) (D : Set (Quadruple (Fin d → K))) (j : Fin d) :
    ¬ Active (Polygon.LayeredFourSimplex.quadruple S B) D j := by
  rintro ⟨⟨x, y, z, t⟩, _, ⟨x', y', z', t'⟩, _, ⟨rfl, rfl, rfl, _⟩, hne⟩
  exact hne rfl

/-- The KS construction has no weakly slaved fourth coordinate on any domain. -/
theorem not_slavedFourth_layered (S B : (Fin d → K) × (Fin d → K) →
    (Fin d → K) × (Fin d → K)) (D : Set (Quadruple (Fin d → K))) :
    ¬ SlavedFourth (Polygon.LayeredFourSimplex.quadruple S B) D :=
  fun ⟨j, _, ha⟩ ↦ not_active_layered S B D j ha

/-- The KS construction also fails the strong slaving predicate on every domain. -/
theorem not_stronglySlavedFourth_layered (S B : (Fin d → K) × (Fin d → K) →
    (Fin d → K) × (Fin d → K)) (D : Set (Quadruple (Fin d → K))) :
    ¬ StronglySlavedFourth (Polygon.LayeredFourSimplex.quadruple S B) D :=
  fun ⟨_, j, ha⟩ ↦ not_active_layered S B D j ha

/-- Independent coordinate bijections cannot make the KS construction weakly slaved. -/
theorem not_slavedFourth_conjugate_layered (e : Fin d → K ≃ L)
    (S B : (Fin d → K) × (Fin d → K) → (Fin d → K) × (Fin d → K))
    (D : Set (Quadruple (Fin d → K))) :
    ¬ SlavedFourth (conjugate e (Polygon.LayeredFourSimplex.quadruple S B))
      (quadrupleEquiv e '' D) :=
  fun h ↦ not_slavedFourth_layered S B D ((slavedFourth_conjugate_iff e _ D).mp h)

end IntegrableSystems.Simplex.TrackT.Slaving
