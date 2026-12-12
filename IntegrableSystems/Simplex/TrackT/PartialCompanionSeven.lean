module

public import IntegrableSystems.Simplex.TrackT.PartialThirdCompanionEntwining

/-!
# Pointwise first/inverse-third transport with separate partial charts

Kassotakis, arXiv:2410.06888, §4, equation `en7`, uses only a first
companion and an inverse-third relation. Both relations here retain their
own input charts. Four actual right-call charts, the reconstructed
ordinary domain, and ordinary TE at that one seed imply the mixed
equality and all eight actual mixed-call charts over an arbitrary type.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialCompanionSeven

open RefactorizationPrinciple PartialThirdCompanionEntwining

variable {X : Type*}

/-- Exchange the first input/output coordinate, retaining both input charts. -/
def PartialCompanion1 (T A : Triple X → Triple X) (DT DA : Triple X → Prop) : Prop :=
  ∀ x y z u v w,
    LocalGraph T DT (x, y, z) (u, v, w) ↔ LocalGraph A DA (u, y, z) (x, v, w)

/-- An exact partial inverse graph, with potentially different input and inverse-input charts. -/
def PartialInverse (C L : Triple X → Triple X) (DC DL : Triple X → Prop) : Prop :=
  ∀ q o, LocalGraph C DC q o ↔ LocalGraph L DL o q

/-- Exchange the first two input/output coordinates, retaining both input charts. -/
def PartialInverseThird (T L : Triple X → Triple X) (DT DL : Triple X → Prop) : Prop :=
  ∀ x y z u v w,
    LocalGraph T DT (x, y, z) (u, v, w) ↔ LocalGraph L DL (u, v, z) (x, y, w)

variable {T A C L : Triple X → Triple X} {DT DA DC DL : Triple X → Prop}

/-- Composing a partial third companion and its partial inverse loses no chart condition. -/
theorem inverseThird_of_companion (hC : PartialCompanion3 T C DT DC)
    (hL : PartialInverse C L DC DL) : PartialInverseThird T L DT DL := by
  intro x y z u v w
  exact (hC x y z u v w).trans (hL (x, y, w) (u, v, z))

/-- Recover an original charted graph from an inverse-third input in its own chart. -/
theorem inverseThird_recover (hL : PartialInverseThird T L DT DL)
    (q : Triple X) (hq : DL q) :
    LocalGraph T DT ((L q).1, (L q).2.1, q.2.2) (q.1, q.2.1, (L q).2.2) :=
  (hL _ _ _ _ _ _).mpr ⟨hq, rfl⟩

/-- Evaluate an inverse-third map at a recovered input, including its chart. -/
theorem inverseThird_evaluate (hL : PartialInverseThird T L DT DL)
    (q : Triple X) (hq : DT q) :
    LocalGraph L DL ((T q).1, (T q).2.1, q.2.2) (q.1, q.2.1, (T q).2.2) :=
  (hL _ _ _ _ _ _).mp ⟨hq, rfl⟩

/-- Recover an original charted graph from a first-companion input in its own chart. -/
theorem first_recover (hA : PartialCompanion1 T A DT DA) (q : Triple X) (hq : DA q) :
    LocalGraph T DT ((A q).1, q.2.1, q.2.2) (q.1, (A q).2.1, (A q).2.2) :=
  (hA _ _ _ _ _ _).mpr ⟨hq, rfl⟩

/-- Evaluate the first companion at a recovered input, including its chart. -/
theorem first_evaluate (hA : PartialCompanion1 T A DT DA) (q : Triple X) (hq : DT q) :
    LocalGraph A DA ((T q).1, q.2.1, q.2.2) (q.1, (T q).2.1, (T q).2.2) :=
  (hA _ _ _ _ _ _).mp ⟨hq, rfl⟩

/-- The first actual right inverse-third output. -/
def rightFirst (L : Triple X → Triple X) (s : State X) : Triple X := L (s 2, s 4, s 5)

/-- The second actual right inverse-third output. -/
def rightSecond (L : Triple X → Triple X) (s : State X) : Triple X :=
  L (s 1, s 3, (rightFirst L s).2.2)

/-- The third actual right output, from the first companion. -/
def rightThird (A L : Triple X → Triple X) (s : State X) : Triple X :=
  A (s 0, (rightSecond L s).2.1, (rightFirst L s).2.1)

/-- The fourth actual right output, from the first companion. -/
def rightFourth (A L : Triple X → Triple X) (s : State X) : Triple X :=
  A ((rightThird A L s).1, (rightSecond L s).1, (rightFirst L s).1)

/-- The ordinary seed reconstructed from the four actual right outputs. -/
def seed (A L : Triple X → Triple X) (s : State X) : State X :=
  ![(rightFourth A L s).1, (rightSecond L s).1, (rightFirst L s).1,
    (rightSecond L s).2.1, (rightFirst L s).2.1, s 5]

/-- The four actual right input charts and the reconstructed ordinary eight-call domain. -/
def Guard (T A L : Triple X → Triple X) (DT DA DL : Triple X → Prop)
    (s : State X) : Prop :=
  DL (s 2, s 4, s 5) ∧ DL (s 1, s 3, (rightFirst L s).2.2) ∧
    DA (s 0, (rightSecond L s).2.1, (rightFirst L s).2.1) ∧
    DA ((rightThird A L s).1, (rightSecond L s).1, (rightFirst L s).1) ∧
    PathsDomain T DT (seed A L s)

/-- The actual left inputs for `(A,A,L,L)`, in chronological order. -/
def leftInputs (A L : Triple X → Triple X) (s : State X) : Fin 4 → Triple X :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ A s) 0 3 4,
    readTriple (step₁₂₄ A (step₁₂₃ A s)) 1 3 5,
    readTriple (step₁₃₄ L (step₁₂₄ A (step₁₂₃ A s))) 2 4 5]

/-- The actual right inputs for `(A,A,L,L)`, in chronological order. -/
def rightInputs (A L : Triple X → Triple X) (s : State X) : Fin 4 → Triple X :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ L s) 1 3 5,
    readTriple (step₁₃₄ L (step₂₃₄ L s)) 0 3 4,
    readTriple (step₁₂₄ A (step₁₃₄ L (step₂₃₄ L s))) 0 1 2]

/-- Every actual call uses its map's own chart; no equality of the two charts is assumed. -/
def ActualCharts (A L : Triple X → Triple X) (DA DL : Triple X → Prop)
    (s : State X) : Prop :=
  ∀ i : Fin 4,
    (if i < 2 then DA (leftInputs A L s i) else DL (leftInputs A L s i)) ∧
    (if i < 2 then DL (rightInputs A L s i) else DA (rightInputs A L s i))

private def e (T A L : Triple X → Triple X) (s : State X) : Triple X :=
  T ((rightFourth A L s).2.1, (rightThird A L s).2.1, s 5)

private def f (T A L : Triple X → Triple X) (s : State X) : Triple X :=
  T ((rightFourth A L s).2.2, (rightThird A L s).2.2, (e T A L s).2.2)

private def g (T A L : Triple X → Triple X) (s : State X) : Triple X :=
  T ((rightFourth A L s).1, s 3, s 4)

private def j (T A L : Triple X → Triple X) (s : State X) : Triple X :=
  T ((g T A L s).1, s 1, s 2)

private structure Certificate (T A L : Triple X → Triple X) (DA DL : Triple X → Prop)
    (s : State X) : Prop where
  firstOne : LocalGraph A DA (s 0, s 1, s 2)
    ((g T A L s).1, (j T A L s).2.1, (j T A L s).2.2)
  firstTwo : LocalGraph A DA ((g T A L s).1, s 3, s 4)
    ((rightFourth A L s).1, (g T A L s).2.1, (g T A L s).2.2)
  inverseOne : LocalGraph L DL ((j T A L s).2.1, (g T A L s).2.1, s 5)
    ((rightFourth A L s).2.1, (rightThird A L s).2.1, (e T A L s).2.2)
  inverseTwo : LocalGraph L DL ((j T A L s).2.2, (g T A L s).2.2, (e T A L s).2.2)
    ((rightFourth A L s).2.2, (rightThird A L s).2.2, (f T A L s).2.2)
  lastCoordinate : (f T A L s).2.2 = (rightSecond L s).2.2

private theorem certificate (hA : PartialCompanion1 T A DT DA)
    (hL : PartialInverseThird T L DT DL) (s : State X) (hGuard : Guard T A L DT DA DL s)
    (hTE : RefactorizationPrinciple.leftPath T (seed A L s) =
      RefactorizationPrinciple.rightPath T (seed A L s)) : Certificate T A L DA DL s := by
  have ha : LocalGraph T DT ((rightFirst L s).1, (rightFirst L s).2.1, s 5)
      (s 2, s 4, (rightFirst L s).2.2) := inverseThird_recover hL _ hGuard.1
  have hb : LocalGraph T DT ((rightSecond L s).1, (rightSecond L s).2.1, (rightFirst L s).2.2)
      (s 1, s 3, (rightSecond L s).2.2) := inverseThird_recover hL _ hGuard.2.1
  have hc : LocalGraph T DT ((rightThird A L s).1, (rightSecond L s).2.1, (rightFirst L s).2.1)
      (s 0, (rightThird A L s).2.1, (rightThird A L s).2.2) :=
    first_recover hA _ hGuard.2.2.1
  have hd : LocalGraph T DT ((rightFourth A L s).1, (rightSecond L s).1, (rightFirst L s).1)
      ((rightThird A L s).1, (rightFourth A L s).2.1, (rightFourth A L s).2.2) :=
    first_recover hA _ hGuard.2.2.2.1
  have hOrd := hGuard.2.2.2.2
  have he : ![s 0, (e T A L s).1, (f T A L s).1,
      (e T A L s).2.1, (f T A L s).2.1, (f T A L s).2.2] =
      ![(j T A L s).1, (j T A L s).2.1, (j T A L s).2.2,
        (g T A L s).2.1, (g T A L s).2.2, (rightSecond L s).2.2] := by
    funext i
    have hi := congrArg (fun q : State X ↦ q i) hTE
    fin_cases i <;>
      simpa [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
        seed, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha.2, hb.2, hc.2, hd.2, e, f, g, j] using hi
  have he0 : s 0 = (j T A L s).1 := congrArg (fun q : State X ↦ q 0) he
  have he1 : (e T A L s).1 = (j T A L s).2.1 := congrArg (fun q : State X ↦ q 1) he
  have he2 : (f T A L s).1 = (j T A L s).2.2 := congrArg (fun q : State X ↦ q 2) he
  have he3 : (e T A L s).2.1 = (g T A L s).2.1 := congrArg (fun q : State X ↦ q 3) he
  have he4 : (f T A L s).2.1 = (g T A L s).2.2 := congrArg (fun q : State X ↦ q 4) he
  have he5 : (f T A L s).2.2 = (rightSecond L s).2.2 := congrArg (fun q : State X ↦ q 5) he
  have hoe : DT ((rightFourth A L s).2.1, (rightThird A L s).2.1, s 5) := by
    simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, step₁₂₄,
      onTriple, readTriple, Function.update, hd.2, hc.2] using (hOrd 2).1
  have hof : DT ((rightFourth A L s).2.2, (rightThird A L s).2.2, (e T A L s).2.2) := by
    simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, step₁₂₄, step₁₃₄,
      onTriple, readTriple, Function.update, hd.2, hc.2, e] using (hOrd 3).1
  have hog : DT ((rightFourth A L s).1, s 3, s 4) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄,
      onTriple, readTriple, Function.update, ha.2, hb.2] using (hOrd 2).2
  have hoj : DT ((g T A L s).1, s 1, s 2) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄, step₁₂₄,
      onTriple, readTriple, Function.update, ha.2, hb.2, g] using (hOrd 3).2
  refine ⟨?_, first_evaluate hA _ hog, ?_, ?_, he5⟩
  · rw [he0]
    exact first_evaluate hA _ hoj
  · rw [← he1, ← he3]
    exact inverseThird_evaluate hL _ hoe
  · rw [← he2, ← he4]
    exact inverseThird_evaluate hL _ hof

/-- Partial `en7` uses ordinary TE only at the explicitly reconstructed seed. -/
theorem entwining (hA : PartialCompanion1 T A DT DA) (hL : PartialInverseThird T L DT DL)
    (s : State X) (hGuard : Guard T A L DT DA DL s)
    (hTE : RefactorizationPrinciple.leftPath T (seed A L s) =
      RefactorizationPrinciple.rightPath T (seed A L s)) :
    EntwiningTetrahedron.leftPath A A L L s = EntwiningTetrahedron.rightPath A A L L s := by
  have h := certificate hA hL s hGuard hTE
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show L (s 2, s 4, s 5) = rightFirst L s from rfl,
      show L (s 1, s 3, (rightFirst L s).2.2) = rightSecond L s from rfl,
      show A (s 0, (rightSecond L s).2.1, (rightFirst L s).2.1) = rightThird A L s from rfl,
      show A ((rightThird A L s).1, (rightSecond L s).1, (rightFirst L s).1) =
        rightFourth A L s from rfl,
      h.firstOne.2, h.firstTwo.2, h.inverseOne.2, h.inverseTwo.2, h.lastCoordinate]

/-- The same hypotheses recover all eight actual calls in their separate map charts. -/
theorem actualCharts (hA : PartialCompanion1 T A DT DA) (hL : PartialInverseThird T L DT DL)
    (s : State X) (hGuard : Guard T A L DT DA DL s)
    (hTE : RefactorizationPrinciple.leftPath T (seed A L s) =
      RefactorizationPrinciple.rightPath T (seed A L s)) : ActualCharts A L DA DL s := by
  have h := certificate hA hL s hGuard hTE
  intro i
  fin_cases i <;>
    simp [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple,
      readTriple, Function.update,
      show L (s 2, s 4, s 5) = rightFirst L s from rfl,
      show L (s 1, s 3, (rightFirst L s).2.2) = rightSecond L s from rfl,
      show A (s 0, (rightSecond L s).2.1, (rightFirst L s).2.1) = rightThird A L s from rfl,
      h.firstOne.2, h.firstTwo.2, h.inverseOne.2,
      hGuard.1, hGuard.2.1, hGuard.2.2.1, hGuard.2.2.2.1,
      h.firstOne.1, h.firstTwo.1, h.inverseOne.1, h.inverseTwo.1]

end IntegrableSystems.Simplex.TrackT.PartialCompanionSeven
