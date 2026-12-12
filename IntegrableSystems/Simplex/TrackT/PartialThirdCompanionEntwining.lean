module

public import IntegrableSystems.Simplex.TrackT.EntwiningCompanions

/-!
# Pointwise third-companion transport with explicit partial charts

Kassotakis, arXiv:2410.06888, §4, equation `en2`, motivates the same
coordinate exchange as the total companion theorem. Here both local
graphs carry input predicates. Only the ordinary tetrahedron equality at
the reconstructed seed is assumed. All eight actual mixed-call charts
are recovered from the first three companion charts and the seed's
ordinary eight-call domain; no carrier-wide total graph is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialThirdCompanionEntwining

open RefactorizationPrinciple

variable {X : Type*}

/-- A local map graph includes the input chart as part of the relation. -/
def LocalGraph (F : Triple X → Triple X) (D : Triple X → Prop)
    (q o : Triple X) : Prop := D q ∧ F q = o

/-- Exact exchange of the third input/output coordinates, including both chart guards. -/
def PartialCompanion3 (T C : Triple X → Triple X) (DT DC : Triple X → Prop) : Prop :=
  ∀ x y z u v w,
    LocalGraph T DT (x, y, z) (u, v, w) ↔
      LocalGraph C DC (x, y, w) (u, v, z)

variable {T C : Triple X → Triple X} {DT DC : Triple X → Prop}

/-- A charted companion input reconstructs a charted original input and its value. -/
theorem recover (hC : PartialCompanion3 T C DT DC) (q : Triple X) (hq : DC q) :
    LocalGraph T DT (q.1, q.2.1, (C q).2.2) ((C q).1, (C q).2.1, q.2.2) :=
  (hC _ _ _ _ _ _).mpr ⟨hq, rfl⟩

/-- A charted original input evaluates the companion on the exchanged, charted input. -/
theorem evaluate (hC : PartialCompanion3 T C DT DC) (q : Triple X) (hq : DT q) :
    LocalGraph C DC (q.1, q.2.1, (T q).2.2) ((T q).1, (T q).2.1, q.2.2) :=
  (hC _ _ _ _ _ _).mp ⟨hq, rfl⟩

/-- The first actual left companion output. -/
def firstOutput (C : Triple X → Triple X) (s : State X) : Triple X := C (s 0, s 1, s 2)

/-- The second actual left companion output. -/
def secondOutput (C : Triple X → Triple X) (s : State X) : Triple X :=
  C ((firstOutput C s).1, s 3, s 4)

/-- The third actual left companion output. -/
def thirdOutput (C : Triple X → Triple X) (s : State X) : Triple X :=
  C ((firstOutput C s).2.1, (secondOutput C s).2.1, s 5)

/-- The ordinary seed uses the three recovered third input coordinates. -/
def seed (C : Triple X → Triple X) (s : State X) : State X :=
  ![s 0, s 1, (firstOutput C s).2.2, s 3,
    (secondOutput C s).2.2, (thirdOutput C s).2.2]

/-- Exactly the first three actual left companion charts. -/
def FirstThreeCharts (C : Triple X → Triple X) (DC : Triple X → Prop) (s : State X) : Prop :=
  DC (s 0, s 1, s 2) ∧ DC ((firstOutput C s).1, s 3, s 4) ∧
    DC ((firstOutput C s).2.1, (secondOutput C s).2.1, s 5)

/-- Three charted graph recoveries reconstruct the ordinary left prefix. -/
theorem reconstructed_left_prefix (hC : PartialCompanion3 T C DT DC)
    (s : State X) (h : FirstThreeCharts C DC s) :
    step₁₃₄ T (step₁₂₄ T (step₁₂₃ T (seed C s))) =
      ![(secondOutput C s).1, (thirdOutput C s).1, s 2,
        (thirdOutput C s).2.1, s 4, s 5] := by
  have ha : LocalGraph T DT (s 0, s 1, (firstOutput C s).2.2)
      ((firstOutput C s).1, (firstOutput C s).2.1, s 2) := recover hC _ h.1
  have hb : LocalGraph T DT ((firstOutput C s).1, s 3, (secondOutput C s).2.2)
      ((secondOutput C s).1, (secondOutput C s).2.1, s 4) := recover hC _ h.2.1
  have hc : LocalGraph T DT
      ((firstOutput C s).2.1, (secondOutput C s).2.1, (thirdOutput C s).2.2)
      ((thirdOutput C s).1, (thirdOutput C s).2.1, s 5) := recover hC _ h.2.2
  funext i
  fin_cases i <;>
    simp [seed, step₁₂₃, step₁₂₄, step₁₃₄, onTriple, readTriple,
      Function.update, ha.2, hb.2, hc.2]

/-- The recovered ordinary prefix inputs satisfy the original chart predicate. -/
theorem reconstructed_left_charts (hC : PartialCompanion3 T C DT DC)
    (s : State X) (h : FirstThreeCharts C DC s) :
    ∀ i : Fin 3, DT (RefactorizationPrinciple.leftInputs T (seed C s) i.castSucc) := by
  have ha : LocalGraph T DT (s 0, s 1, (firstOutput C s).2.2)
      ((firstOutput C s).1, (firstOutput C s).2.1, s 2) := recover hC _ h.1
  have hb : LocalGraph T DT ((firstOutput C s).1, s 3, (secondOutput C s).2.2)
      ((secondOutput C s).1, (secondOutput C s).2.1, s 4) := recover hC _ h.2.1
  have hc : LocalGraph T DT
      ((firstOutput C s).2.1, (secondOutput C s).2.1, (thirdOutput C s).2.2)
      ((thirdOutput C s).1, (thirdOutput C s).2.1, s 5) := recover hC _ h.2.2
  intro i
  fin_cases i
  · simpa [RefactorizationPrinciple.leftInputs, seed, readTriple] using ha.1
  · simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, onTriple,
      readTriple, Function.update, ha.2] using hb.1
  · simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, step₁₂₄,
      onTriple, readTriple, Function.update, ha.2, hb.2] using hc.1

/-- The initial companion charts and the reconstructed ordinary actual-call domain. -/
def Guard (T C : Triple X → Triple X) (DT DC : Triple X → Prop) (s : State X) : Prop :=
  DC (s 0, s 1, s 2) ∧ DC ((firstOutput C s).1, s 3, s 4) ∧
    DC ((firstOutput C s).2.1, (secondOutput C s).2.1, s 5) ∧
    PathsDomain T DT (seed C s)

/-- The left path's actual local inputs, in chronological order. -/
def leftInputs (C : Triple X → Triple X) (s : State X) : Fin 4 → Triple X :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ C s) 0 3 4,
    readTriple (step₁₂₄ C (step₁₂₃ C s)) 1 3 5,
    readTriple (step₁₃₄ C (step₁₂₄ C (step₁₂₃ C s))) 2 4 5]

/-- The right path's actual local inputs, in chronological order. -/
def rightInputs (T C : Triple X → Triple X) (s : State X) : Fin 4 → Triple X :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ T s) 1 3 5,
    readTriple (step₁₃₄ C (step₂₃₄ T s)) 0 3 4,
    readTriple (step₁₂₄ C (step₁₃₄ C (step₂₃₄ T s))) 0 1 2]

/-- Every actual input belongs to the chart for its map at that chronological call. -/
def ActualCharts (T C : Triple X → Triple X) (DT DC : Triple X → Prop)
    (s : State X) : Prop :=
  ∀ i : Fin 4,
    (if i = 3 then DT (leftInputs C s i) else DC (leftInputs C s i)) ∧
    (if i = 0 then DT (rightInputs T C s i) else DC (rightInputs T C s i))

private def d (T C : Triple X → Triple X) (s : State X) : Triple X :=
  T ((firstOutput C s).2.2, (secondOutput C s).2.2, (thirdOutput C s).2.2)

private def e (T : Triple X → Triple X) (s : State X) : Triple X := T (s 2, s 4, s 5)

private def f (T C : Triple X → Triple X) (s : State X) : Triple X :=
  T (s 1, s 3, (d T C s).2.2)

private def g (T C : Triple X → Triple X) (s : State X) : Triple X :=
  T (s 0, (f T C s).2.1, (d T C s).2.1)

private def j (T C : Triple X → Triple X) (s : State X) : Triple X :=
  T ((g T C s).1, (f T C s).1, (d T C s).1)

private structure Certificate (T C : Triple X → Triple X) (DT DC : Triple X → Prop)
    (s : State X) : Prop where
  originalLeft : DT ((firstOutput C s).2.2, (secondOutput C s).2.2, (thirdOutput C s).2.2)
  originalRight : DT (s 2, s 4, s 5)
  companionFirst : LocalGraph C DC (s 1, s 3, (e T s).2.2)
    ((f T C s).1, (f T C s).2.1, (d T C s).2.2)
  companionSecond : LocalGraph C DC (s 0, (f T C s).2.1, (e T s).2.1)
    ((g T C s).1, (g T C s).2.1, (d T C s).2.1)
  companionThird : LocalGraph C DC ((g T C s).1, (f T C s).1, (e T s).1)
    ((j T C s).1, (j T C s).2.1, (d T C s).1)
  endpointFirst : (secondOutput C s).1 = (j T C s).1
  endpointSecond : (thirdOutput C s).1 = (j T C s).2.1
  endpointFourth : (thirdOutput C s).2.1 = (g T C s).2.1

private theorem certificate (hC : PartialCompanion3 T C DT DC)
    (s : State X) (hGuard : Guard T C DT DC s)
    (hTE : RefactorizationPrinciple.leftPath T (seed C s) =
      RefactorizationPrinciple.rightPath T (seed C s)) : Certificate T C DT DC s := by
  have ha : LocalGraph T DT (s 0, s 1, (firstOutput C s).2.2)
      ((firstOutput C s).1, (firstOutput C s).2.1, s 2) := recover hC _ hGuard.1
  have hb : LocalGraph T DT ((firstOutput C s).1, s 3, (secondOutput C s).2.2)
      ((secondOutput C s).1, (secondOutput C s).2.1, s 4) := recover hC _ hGuard.2.1
  have hc : LocalGraph T DT
      ((firstOutput C s).2.1, (secondOutput C s).2.1, (thirdOutput C s).2.2)
      ((thirdOutput C s).1, (thirdOutput C s).2.1, s 5) := recover hC _ hGuard.2.2.1
  have hOrd := hGuard.2.2.2
  have he : ![(secondOutput C s).1, (thirdOutput C s).1, (e T s).1,
      (thirdOutput C s).2.1, (e T s).2.1, (e T s).2.2] =
      ![(j T C s).1, (j T C s).2.1, (j T C s).2.2,
        (g T C s).2.1, (g T C s).2.2, (f T C s).2.2] := by
    funext i
    have hi := congrArg (fun q : State X ↦ q i) hTE
    fin_cases i <;>
      simpa [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
        seed, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha.2, hb.2, hc.2, d, e, f, g, j] using hi
  have he0 : (secondOutput C s).1 = (j T C s).1 := congrArg (fun q : State X ↦ q 0) he
  have he1 : (thirdOutput C s).1 = (j T C s).2.1 := congrArg (fun q : State X ↦ q 1) he
  have he2 : (e T s).1 = (j T C s).2.2 := congrArg (fun q : State X ↦ q 2) he
  have he3 : (thirdOutput C s).2.1 = (g T C s).2.1 := congrArg (fun q : State X ↦ q 3) he
  have he4 : (e T s).2.1 = (g T C s).2.2 := congrArg (fun q : State X ↦ q 4) he
  have he5 : (e T s).2.2 = (f T C s).2.2 := congrArg (fun q : State X ↦ q 5) he
  have hod : DT ((firstOutput C s).2.2, (secondOutput C s).2.2, (thirdOutput C s).2.2) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, readTriple] using (hOrd 0).2
  have hoe : DT (s 2, s 4, s 5) := by
    simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, step₁₂₄, step₁₃₄,
      onTriple, readTriple, Function.update, ha.2, hb.2, hc.2] using (hOrd 3).1
  have hof : DT (s 1, s 3, (d T C s).2.2) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, onTriple,
      readTriple, Function.update, d] using (hOrd 1).2
  have hog : DT (s 0, (f T C s).2.1, (d T C s).2.1) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄, onTriple,
      readTriple, Function.update, d, f] using (hOrd 2).2
  have hoj : DT ((g T C s).1, (f T C s).1, (d T C s).1) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄, step₁₂₄,
      onTriple, readTriple, Function.update, d, f, g] using (hOrd 3).2
  refine ⟨hod, hoe, ?_, ?_, ?_, he0, he1, he3⟩
  · rw [he5]
    exact evaluate hC _ hof
  · rw [he4]
    exact evaluate hC _ hog
  · rw [he2]
    exact evaluate hC _ hoj

/-- The partial third-companion equation follows from ordinary TE at this single seed. -/
theorem entwining (hC : PartialCompanion3 T C DT DC)
    (s : State X) (hGuard : Guard T C DT DC s)
    (hTE : RefactorizationPrinciple.leftPath T (seed C s) =
      RefactorizationPrinciple.rightPath T (seed C s)) :
    EntwiningTetrahedron.leftPath C C C T s = EntwiningTetrahedron.rightPath C C C T s := by
  have h := certificate hC s hGuard hTE
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show C (s 0, s 1, s 2) = firstOutput C s from rfl,
      show C ((firstOutput C s).1, s 3, s 4) = secondOutput C s from rfl,
      show C ((firstOutput C s).2.1, (secondOutput C s).2.1, s 5) = thirdOutput C s from rfl,
      show T ((firstOutput C s).2.2, (secondOutput C s).2.2, (thirdOutput C s).2.2) =
        d T C s from rfl,
      show T (s 2, s 4, s 5) = e T s from rfl,
      h.companionFirst.2, h.companionSecond.2, h.companionThird.2,
      h.endpointFirst, h.endpointSecond, h.endpointFourth]

/-- The same pointwise hypotheses recover every actual chronological input chart. -/
theorem actualCharts (hC : PartialCompanion3 T C DT DC)
    (s : State X) (hGuard : Guard T C DT DC s)
    (hTE : RefactorizationPrinciple.leftPath T (seed C s) =
      RefactorizationPrinciple.rightPath T (seed C s)) : ActualCharts T C DT DC s := by
  have h := certificate hC s hGuard hTE
  intro i
  fin_cases i <;>
    simp [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple,
      readTriple, Function.update,
      show C (s 0, s 1, s 2) = firstOutput C s from rfl,
      show C ((firstOutput C s).1, s 3, s 4) = secondOutput C s from rfl,
      show C ((firstOutput C s).2.1, (secondOutput C s).2.1, s 5) = thirdOutput C s from rfl,
      show T (s 2, s 4, s 5) = e T s from rfl,
      h.companionFirst.2, h.companionSecond.2, hGuard.1, hGuard.2.1, hGuard.2.2.1,
      h.originalLeft, h.originalRight, h.companionFirst.1, h.companionSecond.1,
      h.companionThird.1]

end IntegrableSystems.Simplex.TrackT.PartialThirdCompanionEntwining
