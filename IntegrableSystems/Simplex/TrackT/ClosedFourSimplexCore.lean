module

public import IntegrableSystems.Simplex.TrackT.SlavedFourth
public import IntegrableSystems.Simplex.GroupTetrahedronMaps

/-!
# Projection of a closed four-simplex subsystem to tetrahedron

Project the ten-coordinate identity onto slots `0,1,2,4,5,7`. The fifth
four-simplex update is invisible there, and the other four updates induce the
four tetrahedron updates when the first three local outputs form a closed core.
For partial domains every local compatibility statement retains its chart.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ClosedFourSimplexCore

variable {X : Type*}

/-- Forget the last factor without rearranging the first three. -/
def firstThree (q : Quadruple X) : Triple X := (q.1, q.2.1, q.2.2.1)

/-- A specified core describes the first three outputs on the declared local chart. -/
def ClosedOver (S : Quadruple X → Quadruple X) (R : Triple X → Triple X)
    (D : Quadruple X → Prop) : Prop :=
  ∀ q, D q → firstThree (S q) = R (firstThree q)

/-- The six coordinates supporting the closed tetrahedron subsystem. -/
def project (s : FourSimplex.State X) : RefactorizationPrinciple.State X :=
  ![s 0, s 1, s 2, s 4, s 5, s 7]

/-- Complete a six-coordinate state with four independently chosen remaining coordinates. -/
def lift (s : RefactorizationPrinciple.State X) (t : Fin 4 → X) : FourSimplex.State X :=
  ![s 0, s 1, s 2, t 0, s 3, s 4, t 1, s 5, t 2, t 3]

/-- The completion preserves exactly the six original coordinates. -/
theorem project_lift (s : RefactorizationPrinciple.State X) (t : Fin 4 → X) :
    project (lift s t) = s := by
  funext i
  fin_cases i <;> rfl

/-- The fifth update changes only coordinates outside the projection. -/
theorem project_stepE (S : Quadruple X → Quadruple X) (s : FourSimplex.State X) :
    project (FourSimplex.stepE S s) = project s := by
  funext i
  fin_cases i <;> simp [project, FourSimplex.stepE, onQuadruple]

/-- The first regular local update projects to the first tetrahedron update. -/
theorem project_stepA (S : Quadruple X → Quadruple X) (R : Triple X → Triple X)
    (D : Quadruple X → Prop) (hc : ClosedOver S R D) (s : FourSimplex.State X)
    (h : D (readQuadruple s 0 1 2 3)) :
    project (FourSimplex.stepA S s) = RefactorizationPrinciple.step₁₂₃ R (project s) := by
  have he := hc _ h
  funext i
  fin_cases i <;> simp [project, FourSimplex.stepA, RefactorizationPrinciple.step₁₂₃,
    onQuadruple, onTriple, readQuadruple, readTriple]
  all_goals first
    | exact congrArg Prod.fst he
    | exact congrArg (fun q : Triple X ↦ q.2.1) he
    | exact congrArg (fun q : Triple X ↦ q.2.2) he

/-- The second regular local update projects to the second tetrahedron update. -/
theorem project_stepB (S : Quadruple X → Quadruple X) (R : Triple X → Triple X)
    (D : Quadruple X → Prop) (hc : ClosedOver S R D) (s : FourSimplex.State X)
    (h : D (readQuadruple s 0 4 5 6)) :
    project (FourSimplex.stepB S s) = RefactorizationPrinciple.step₁₂₄ R (project s) := by
  have he := hc _ h
  funext i
  fin_cases i <;> simp [project, FourSimplex.stepB, RefactorizationPrinciple.step₁₂₄,
    onQuadruple, onTriple, readQuadruple, readTriple]
  all_goals first
    | exact congrArg Prod.fst he
    | exact congrArg (fun q : Triple X ↦ q.2.1) he
    | exact congrArg (fun q : Triple X ↦ q.2.2) he

/-- The third regular local update projects to the third tetrahedron update. -/
theorem project_stepC (S : Quadruple X → Quadruple X) (R : Triple X → Triple X)
    (D : Quadruple X → Prop) (hc : ClosedOver S R D) (s : FourSimplex.State X)
    (h : D (readQuadruple s 1 4 7 8)) :
    project (FourSimplex.stepC S s) = RefactorizationPrinciple.step₁₃₄ R (project s) := by
  have he := hc _ h
  funext i
  fin_cases i <;> simp [project, FourSimplex.stepC, RefactorizationPrinciple.step₁₃₄,
    onQuadruple, onTriple, readQuadruple, readTriple]
  all_goals first
    | exact congrArg Prod.fst he
    | exact congrArg (fun q : Triple X ↦ q.2.1) he
    | exact congrArg (fun q : Triple X ↦ q.2.2) he

/-- The fourth regular local update projects to the fourth tetrahedron update. -/
theorem project_stepD (S : Quadruple X → Quadruple X) (R : Triple X → Triple X)
    (D : Quadruple X → Prop) (hc : ClosedOver S R D) (s : FourSimplex.State X)
    (h : D (readQuadruple s 2 5 7 9)) :
    project (FourSimplex.stepD S s) = RefactorizationPrinciple.step₂₃₄ R (project s) := by
  have he := hc _ h
  funext i
  fin_cases i <;> simp [project, FourSimplex.stepD, RefactorizationPrinciple.step₂₃₄,
    onQuadruple, onTriple, readQuadruple, readTriple]
  all_goals first
    | exact congrArg Prod.fst he
    | exact congrArg (fun q : Triple X ↦ q.2.1) he
    | exact congrArg (fun q : Triple X ↦ q.2.2) he


/-- The whole left four-simplex path projects to the left tetrahedron path. -/
theorem project_leftPath (S : Quadruple X → Quadruple X) (R : Triple X → Triple X)
    (D : Quadruple X → Prop) (hc : ClosedOver S R D) (s : FourSimplex.State X)
    (h : FourSimplex.PathsRegular S D s) :
    project (FourSimplex.leftPath S s) = RefactorizationPrinciple.leftPath R (project s) := by
  rcases h with ⟨ha, hb, hc', hd, _⟩
  rw [FourSimplex.leftPath, project_stepE, project_stepD S R D hc _ hd,
    project_stepC S R D hc _ hc', project_stepB S R D hc _ hb, project_stepA S R D hc _ ha]
  rfl

/-- The whole right path projects in the reverse tetrahedron order. -/
theorem project_rightPath (S : Quadruple X → Quadruple X) (R : Triple X → Triple X)
    (D : Quadruple X → Prop) (hc : ClosedOver S R D) (s : FourSimplex.State X)
    (h : FourSimplex.PathsRegular S D s) :
    project (FourSimplex.rightPath S s) = RefactorizationPrinciple.rightPath R (project s) := by
  rcases h with ⟨_, _, _, _, _, _, hd, hc', hb, ha⟩
  rw [FourSimplex.rightPath, project_stepA S R D hc _ ha, project_stepB S R D hc _ hb,
    project_stepC S R D hc _ hc', project_stepD S R D hc _ hd, project_stepE]
  rfl

/-- An actual regular four-simplex identity gives tetrahedron at its projected state. -/
theorem tetrahedron_at_projection (S : Quadruple X → Quadruple X)
    (R : Triple X → Triple X) (D : Quadruple X → Prop) (hc : ClosedOver S R D)
    (s : FourSimplex.State X) (h : FourSimplex.PathsRegular S D s)
    (hS : FourSimplex.leftPath S s = FourSimplex.rightPath S s) :
    RefactorizationPrinciple.leftPath R (project s) =
      RefactorizationPrinciple.rightPath R (project s) := by
  have he := congrArg project hS
  rwa [project_leftPath S R D hc s h, project_rightPath S R D hc s h] at he

/-- For partial charts, every core state must have a lift whose ten actual calls are regular. -/
theorem tetrahedron_of_regular_lifts (S : Quadruple X → Quadruple X)
    (R : Triple X → Triple X) (D : Quadruple X → Prop) (hc : ClosedOver S R D)
    (hS : ∀ s, FourSimplex.PathsRegular S D s →
      FourSimplex.leftPath S s = FourSimplex.rightPath S s)
    (hl : ∀ x : RefactorizationPrinciple.State X,
      ∃ s, project s = x ∧ FourSimplex.PathsRegular S D s) :
    GroupTetrahedronMaps.IsTetrahedronMap R := by
  intro x
  obtain ⟨s, hx, hs⟩ := hl x
  simpa only [hx] using tetrahedron_at_projection S R D hc s hs (hS s hs)

/-- A globally closed four-simplex subsystem is a tetrahedron map, with no fixed-point premise. -/
theorem tetrahedron_of_global_closed (S : Quadruple X → Quadruple X)
    (R : Triple X → Triple X) (hc : ClosedOver S R (fun _ ↦ True))
    (hS : ∀ s, FourSimplex.leftPath S s = FourSimplex.rightPath S s) :
    GroupTetrahedronMaps.IsTetrahedronMap R := by
  apply tetrahedron_of_regular_lifts S R (fun _ ↦ True) hc (fun s _ ↦ hS s)
  intro x
  exact ⟨lift x (fun _ ↦ x 0), project_lift _ _, by simp [FourSimplex.PathsRegular]⟩

/-- A canonical candidate core, using its first input to fill the fourth slot. -/
def core (S : Quadruple X → Quadruple X) (q : Triple X) : Triple X :=
  firstThree (S (q.1, q.2.1, q.2.2, q.1))

/-- The accepted global closure predicate makes the canonical candidate an actual closed core. -/
theorem closedOver_core {K : Type*} {d : ℕ}
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (h : Slaving.ClosedFirstThree S Set.univ) : ClosedOver S (core S) (fun _ ↦ True) := by
  intro q _
  have he := h q trivial (q.1, q.2.1, q.2.2.1, q.1) trivial rfl rfl rfl
  exact Prod.ext he.1.symm (Prod.ext he.2.1.symm he.2.2.symm)

/-- Global four-simplex consistency and the accepted closure predicate imply core tetrahedron. -/
theorem core_tetrahedron_of_closed {K : Type*} {d : ℕ}
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (hc : Slaving.ClosedFirstThree S Set.univ)
    (hS : ∀ s, FourSimplex.leftPath S s = FourSimplex.rightPath S s) :
    GroupTetrahedronMaps.IsTetrahedronMap (core S) :=
  tetrahedron_of_global_closed S (core S) (closedOver_core S hc) hS

/-- Strong slaving supplies closure; activity is not needed for the projection argument. -/
theorem core_tetrahedron_of_strong {K : Type*} {d : ℕ}
    (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (hc : Slaving.StronglySlavedFourth S Set.univ)
    (hS : ∀ s, FourSimplex.leftPath S s = FourSimplex.rightPath S s) :
    GroupTetrahedronMaps.IsTetrahedronMap (core S) :=
  core_tetrahedron_of_closed S hc.1 hS

end IntegrableSystems.Simplex.TrackT.ClosedFourSimplexCore
