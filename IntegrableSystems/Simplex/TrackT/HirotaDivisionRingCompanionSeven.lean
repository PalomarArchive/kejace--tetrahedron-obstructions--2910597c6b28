module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverses
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingTetrahedron

/-!
# Pointwise Hirota first/inverse-third entwining

This is Kassotakis, arXiv:2410.06888, §4 `en7`, over every division ring.
The literal third inverse is retained. Four actual right-call charts and
the reconstructed ordinary seed actual eight-call domain imply the identity and all eight
actual local-call charts. No total companion relation is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingCompanionSeven

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- The third inverse's partial graph, including its chart. -/
def InverseThirdGraph (q o : Triple K) : Prop :=
  ThirdChart q ∧ thirdInverse q = o

/-- Exchanging the first two original coordinates gives the partial inverse-third graph. -/
theorem inverseThird_graph_iff (x y z u v w : K) :
    OriginalGraph (x, y, z) (u, v, w) ↔ InverseThirdGraph (u, v, z) (x, y, w) :=
  (HirotaDivisionRingGraphs.third_graph_iff x y z u v w).trans (HirotaDivisionRingInverses.third_graph_inverse (x, y, w) (u, v, z))

/-- The first actual inverse-third output on the right path. -/
def rightFirst (s : State K) : Triple K := thirdInverse (s 2, s 4, s 5)

/-- The second actual inverse-third output on the right path. -/
def rightSecond (s : State K) : Triple K := thirdInverse (s 1, s 3, (rightFirst s).2.2)

/-- The third actual output, using the first companion. -/
def rightThird (s : State K) : Triple K :=
  first (s 0, (rightSecond s).2.1, (rightFirst s).2.1)

/-- The fourth actual output, using the first companion again. -/
def rightFourth (s : State K) : Triple K :=
  first ((rightThird s).1, (rightSecond s).1, (rightFirst s).1)

/-- The ordinary seed reconstructed from the four actual right outputs. -/
def seed (s : State K) : State K :=
  ![(rightFourth s).1, (rightSecond s).1, (rightFirst s).1,
    (rightSecond s).2.1, (rightFirst s).2.1, s 5]

/-- Four explicit right-call charts and the ordinary reconstructed-seed chart. -/
def Guard (s : State K) : Prop :=
  ThirdChart (s 2, s 4, s 5) ∧
    ThirdChart (s 1, s 3, (rightFirst s).2.2) ∧
    FirstChart (s 0, (rightSecond s).2.1, (rightFirst s).2.1) ∧
    FirstChart ((rightThird s).1, (rightSecond s).1, (rightFirst s).1) ∧
    PathsDomain original OriginalChart (seed s)

/-- The four actual left inputs for `(first,first,thirdInverse,thirdInverse)`. -/
def leftInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ first s) 0 3 4,
    readTriple (step₁₂₄ first (step₁₂₃ first s)) 1 3 5,
    readTriple (step₁₃₄ thirdInverse (step₁₂₄ first (step₁₂₃ first s))) 2 4 5]

/-- The four actual right inputs in chronological evaluation order. -/
def rightInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ thirdInverse s) 1 3 5,
    readTriple (step₁₃₄ thirdInverse (step₂₃₄ thirdInverse s)) 0 3 4,
    readTriple (step₁₂₄ first (step₁₃₄ thirdInverse (step₂₃₄ thirdInverse s))) 0 1 2]

/-- Every actual first or inverse-third call lies in its corresponding chart. -/
def ActualCharts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i < 2 then FirstChart (leftInputs s i) else ThirdChart (leftInputs s i)) ∧
    (if i < 2 then ThirdChart (rightInputs s i) else FirstChart (rightInputs s i))

private def e (s : State K) : Triple K :=
  original ((rightFourth s).2.1, (rightThird s).2.1, s 5)

private def f (s : State K) : Triple K :=
  original ((rightFourth s).2.2, (rightThird s).2.2, (e s).2.2)

private def g (s : State K) : Triple K := original ((rightFourth s).1, s 3, s 4)

private def j (s : State K) : Triple K := original ((g s).1, s 1, s 2)

private theorem inverseThird_recover (q : Triple K) (h : ThirdChart q) :
    OriginalGraph ((thirdInverse q).1, (thirdInverse q).2.1, q.2.2)
      (q.1, q.2.1, (thirdInverse q).2.2) :=
  (inverseThird_graph_iff _ _ _ _ _ _).mpr ⟨h, rfl⟩

private theorem inverseThird_evaluate (q : Triple K) (h : OriginalChart q) :
    InverseThirdGraph ((original q).1, (original q).2.1, q.2.2)
      (q.1, q.2.1, (original q).2.2) :=
  (inverseThird_graph_iff _ _ _ _ _ _).mp ⟨h, rfl⟩

private theorem first_recover (q : Triple K) (h : FirstChart q) :
    OriginalGraph ((first q).1, q.2.1, q.2.2) (q.1, (first q).2.1, (first q).2.2) :=
  (HirotaDivisionRingGraphs.first_graph_iff _ _ _ _ _ _).mpr ⟨h, rfl⟩

private theorem first_evaluate (q : Triple K) (h : OriginalChart q) :
    FirstGraph ((original q).1, q.2.1, q.2.2) (q.1, (original q).2.1, (original q).2.2) :=
  (HirotaDivisionRingGraphs.first_graph_iff _ _ _ _ _ _).mp ⟨h, rfl⟩

/-- The rational candidate reconstructs exactly the checked ordinary seed. -/
theorem rational_seed :
    seed (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) = ![1, 1, 1, 1, 1, 1] := by
  ext i
  fin_cases i <;>
    norm_num [seed, rightFirst, rightSecond, rightThird, rightFourth, thirdInverse, first]

/-- The four right-call charts and reconstructed-seed chart hold at the rational control. -/
theorem rational_guard : Guard (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [ThirdChart]
  · norm_num [ThirdChart, rightFirst, thirdInverse]
  · norm_num [FirstChart, rightFirst, rightSecond, thirdInverse]
  · norm_num [FirstChart, rightFirst, rightSecond, rightThird, thirdInverse, first]
  · rw [rational_seed]
    exact HirotaDivisionRingTetrahedron.rational_control.1

private structure Certificate (s : State K) : Prop where
  firstOne : FirstGraph (s 0, s 1, s 2) ((g s).1, (j s).2.1, (j s).2.2)
  firstTwo : FirstGraph ((g s).1, s 3, s 4)
    ((rightFourth s).1, (g s).2.1, (g s).2.2)
  inverseOne : InverseThirdGraph ((j s).2.1, (g s).2.1, s 5)
    ((rightFourth s).2.1, (rightThird s).2.1, (e s).2.2)
  inverseTwo : InverseThirdGraph ((j s).2.2, (g s).2.2, (e s).2.2)
    ((rightFourth s).2.2, (rightThird s).2.2, (f s).2.2)
  lastCoordinate : (f s).2.2 = (rightSecond s).2.2

private theorem certificate (s : State K) (hGuard : Guard s) : Certificate s := by
  have ha : OriginalGraph ((rightFirst s).1, (rightFirst s).2.1, s 5)
      (s 2, s 4, (rightFirst s).2.2) := inverseThird_recover _ hGuard.1
  have hb : OriginalGraph ((rightSecond s).1, (rightSecond s).2.1, (rightFirst s).2.2)
      (s 1, s 3, (rightSecond s).2.2) := inverseThird_recover _ hGuard.2.1
  have hc : OriginalGraph ((rightThird s).1, (rightSecond s).2.1, (rightFirst s).2.1)
      (s 0, (rightThird s).2.1, (rightThird s).2.2) := first_recover _ hGuard.2.2.1
  have hd : OriginalGraph ((rightFourth s).1, (rightSecond s).1, (rightFirst s).1)
      ((rightThird s).1, (rightFourth s).2.1, (rightFourth s).2.2) :=
    first_recover _ hGuard.2.2.2.1
  have hOrd := hGuard.2.2.2.2
  have hTE := HirotaDivisionRingTetrahedron.tetrahedron (seed s) hOrd
  have he : ![s 0, (e s).1, (f s).1, (e s).2.1, (f s).2.1, (f s).2.2] =
      ![(j s).1, (j s).2.1, (j s).2.2, (g s).2.1, (g s).2.2, (rightSecond s).2.2] := by
    funext i
    have hi := congrArg (fun q : State K ↦ q i) hTE
    fin_cases i <;>
      simpa [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
        seed, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha.2, hb.2, hc.2, hd.2, e, f, g, j] using hi
  have he0 : s 0 = (j s).1 := congrArg (fun q : State K ↦ q 0) he
  have he1 : (e s).1 = (j s).2.1 := congrArg (fun q : State K ↦ q 1) he
  have he2 : (f s).1 = (j s).2.2 := congrArg (fun q : State K ↦ q 2) he
  have he3 : (e s).2.1 = (g s).2.1 := congrArg (fun q : State K ↦ q 3) he
  have he4 : (f s).2.1 = (g s).2.2 := congrArg (fun q : State K ↦ q 4) he
  have he5 : (f s).2.2 = (rightSecond s).2.2 := congrArg (fun q : State K ↦ q 5) he
  have hoe : OriginalChart ((rightFourth s).2.1, (rightThird s).2.1, s 5) := by
    simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, step₁₂₄,
      onTriple, readTriple, Function.update, hd.2, hc.2] using (hOrd 2).1
  have hof : OriginalChart ((rightFourth s).2.2, (rightThird s).2.2, (e s).2.2) := by
    simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, step₁₂₄, step₁₃₄,
      onTriple, readTriple, Function.update, hd.2, hc.2, e] using (hOrd 3).1
  have hog : OriginalChart ((rightFourth s).1, s 3, s 4) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄,
      onTriple, readTriple, Function.update, ha.2, hb.2] using (hOrd 2).2
  have hoj : OriginalChart ((g s).1, s 1, s 2) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄, step₁₂₄,
      onTriple, readTriple, Function.update, ha.2, hb.2, g] using (hOrd 3).2
  refine ⟨?_, first_evaluate _ hog, ?_, ?_, he5⟩
  · rw [he0]
    exact first_evaluate _ hoj
  · rw [← he1, ← he3]
    exact inverseThird_evaluate _ hoe
  · rw [← he2, ← he4]
    exact inverseThird_evaluate _ hof

/-- Source `en7` holds pointwise under the four right-call and reconstructed-seed guards. -/
theorem entwining (s : State K) (hGuard : Guard s) :
    EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s =
      EntwiningTetrahedron.rightPath first first thirdInverse thirdInverse s := by
  have h := certificate s hGuard
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show thirdInverse (s 2, s 4, s 5) = rightFirst s from rfl,
      show thirdInverse (s 1, s 3, (rightFirst s).2.2) = rightSecond s from rfl,
      show first (s 0, (rightSecond s).2.1, (rightFirst s).2.1) = rightThird s from rfl,
      show first ((rightThird s).1, (rightSecond s).1, (rightFirst s).1) =
        rightFourth s from rfl,
      h.firstOne.2, h.firstTwo.2, h.inverseOne.2, h.inverseTwo.2, h.lastCoordinate]

/-- The explicit guard implies all eight actual first/inverse-third call charts. -/
theorem actualCharts (s : State K) (hGuard : Guard s) : ActualCharts s := by
  have h := certificate s hGuard
  intro i
  fin_cases i <;>
    simp [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple,
      readTriple, Function.update,
      show thirdInverse (s 2, s 4, s 5) = rightFirst s from rfl,
      show thirdInverse (s 1, s 3, (rightFirst s).2.2) = rightSecond s from rfl,
      show first (s 0, (rightSecond s).2.1, (rightFirst s).2.1) = rightThird s from rfl,
      h.firstOne.2, h.firstTwo.2, h.inverseOne.2,
      hGuard.1, hGuard.2.1, hGuard.2.2.1, hGuard.2.2.2.1,
      h.firstOne.1, h.firstTwo.1, h.inverseOne.1, h.inverseTwo.1]

/-- The rational control has all eight actual calls in their respective charts. -/
theorem rational_actualCharts :
    ActualCharts (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) :=
  actualCharts _ rational_guard

/-- Both rational paths attain the explicitly checked common endpoint. -/
theorem rational_endpoints :
    EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse
        (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) =
      ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3] ∧
    EntwiningTetrahedron.rightPath first first thirdInverse thirdInverse
        (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) =
      ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3] := by
  have hr : EntwiningTetrahedron.rightPath first first thirdInverse thirdInverse
      (![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1] : State ℚ) =
      ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3] := by
    ext i
    fin_cases i <;>
      norm_num [EntwiningTetrahedron.rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
        onTriple, readTriple, first, thirdInverse]
  exact ⟨(entwining _ rational_guard).trans hr, hr⟩

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingCompanionSeven
