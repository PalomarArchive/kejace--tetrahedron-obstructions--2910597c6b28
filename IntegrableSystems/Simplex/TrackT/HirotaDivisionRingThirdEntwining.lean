module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingGraphs
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingTetrahedron

/-!
# Ordered Hirota third-companion entwining on an explicit partial domain

Kassotakis, arXiv:2410.06888, §4, equation `en2`, over any division ring.
The first three actual third-companion inputs must lie in their charts, and
the reconstructed ordinary seed must satisfy its actual eight-call domain.
The result derives all eight actual entwining charts. No total companion
relation or converse from those entwining charts is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingThirdEntwining

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- The first actual left third-companion output. -/
def firstOutput (s : State K) : Triple K := third (s 0, s 1, s 2)

/-- The second actual left third-companion output. -/
def secondOutput (s : State K) : Triple K := third ((firstOutput s).1, s 3, s 4)

/-- The third actual left third-companion output. -/
def thirdOutput (s : State K) : Triple K :=
  third ((firstOutput s).2.1, (secondOutput s).2.1, s 5)

/-- The ordinary seed reconstructed from the three actual companion outputs. -/
def seed (s : State K) : State K :=
  ![s 0, s 1, (firstOutput s).2.2, s 3, (secondOutput s).2.2, (thirdOutput s).2.2]

/-- Exactly the first three actual left companion charts, without any ordinary seed guard. -/
def FirstThreeCharts (s : State K) : Prop :=
  ThirdChart (s 0, s 1, s 2) ∧
    ThirdChart ((firstOutput s).1, s 3, s 4) ∧
    ThirdChart ((firstOutput s).2.1, (secondOutput s).2.1, s 5)

private theorem recover (q : Triple K) (h : ThirdChart q) :
    OriginalGraph (q.1, q.2.1, (third q).2.2)
      ((third q).1, (third q).2.1, q.2.2) :=
  HirotaDivisionRingGraphs.original_recovery q h

/-- The first three ordinary calls reconstruct the exact source left prefix. -/
theorem reconstructed_left_prefix (s : State K) (h : FirstThreeCharts s) :
    step₁₃₄ original (step₁₂₄ original (step₁₂₃ original (seed s))) =
      ![(secondOutput s).1, (thirdOutput s).1, s 2, (thirdOutput s).2.1, s 4, s 5] := by
  have ha : OriginalGraph (s 0, s 1, (firstOutput s).2.2)
      ((firstOutput s).1, (firstOutput s).2.1, s 2) := recover _ h.1
  have hb : OriginalGraph ((firstOutput s).1, s 3, (secondOutput s).2.2)
      ((secondOutput s).1, (secondOutput s).2.1, s 4) := recover _ h.2.1
  have hc : OriginalGraph
      ((firstOutput s).2.1, (secondOutput s).2.1, (thirdOutput s).2.2)
      ((thirdOutput s).1, (thirdOutput s).2.1, s 5) := recover _ h.2.2
  funext i
  fin_cases i <;>
    simp [seed, step₁₂₃, step₁₂₄, step₁₃₄, onTriple, readTriple,
      Function.update, ha.2, hb.2, hc.2]

/-- The same three graph recoveries prove all three actual ordinary input chart memberships. -/
theorem reconstructed_left_charts (s : State K) (h : FirstThreeCharts s) :
    ∀ i : Fin 3, OriginalChart (leftInputs original (seed s) i.castSucc) := by
  have ha : OriginalGraph (s 0, s 1, (firstOutput s).2.2)
      ((firstOutput s).1, (firstOutput s).2.1, s 2) := recover _ h.1
  have hb : OriginalGraph ((firstOutput s).1, s 3, (secondOutput s).2.2)
      ((secondOutput s).1, (secondOutput s).2.1, s 4) := recover _ h.2.1
  have hc : OriginalGraph
      ((firstOutput s).2.1, (secondOutput s).2.1, (thirdOutput s).2.2)
      ((thirdOutput s).1, (thirdOutput s).2.1, s 5) := recover _ h.2.2
  intro i
  fin_cases i
  · simpa [leftInputs, seed, readTriple] using ha.1
  · simpa [leftInputs, seed, step₁₂₃, onTriple, readTriple,
      Function.update, ha.2] using hb.1
  · simpa [leftInputs, seed, step₁₂₃, step₁₂₄, onTriple, readTriple,
      Function.update, ha.2, hb.2] using hc.1

/-- Explicit partial-domain hypotheses for the pointwise construction. -/
def Guard (s : State K) : Prop :=
  ThirdChart (s 0, s 1, s 2) ∧
    ThirdChart ((firstOutput s).1, s 3, s 4) ∧
    ThirdChart ((firstOutput s).2.1, (secondOutput s).2.1, s 5) ∧
    PathsDomain original OriginalChart (seed s)

/-- The four actual left-path inputs for the quadruple `(third,third,third,original)`. -/
def leftInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 0 1 2,
    readTriple (step₁₂₃ third s) 0 3 4,
    readTriple (step₁₂₄ third (step₁₂₃ third s)) 1 3 5,
    readTriple (step₁₃₄ third (step₁₂₄ third (step₁₂₃ third s))) 2 4 5]

/-- The four actual right-path inputs, in the order in which they are evaluated. -/
def rightInputs (s : State K) : Fin 4 → Triple K :=
  ![readTriple s 2 4 5,
    readTriple (step₂₃₄ original s) 1 3 5,
    readTriple (step₁₃₄ third (step₂₃₄ original s)) 0 3 4,
    readTriple (step₁₂₄ third (step₁₃₄ third (step₂₃₄ original s))) 0 1 2]

/-- All eight actual calls satisfy the chart belonging to the map used at that call. -/
def ActualCharts (s : State K) : Prop :=
  ∀ i : Fin 4,
    (if i = 3 then OriginalChart (leftInputs s i) else ThirdChart (leftInputs s i)) ∧
    (if i = 0 then OriginalChart (rightInputs s i) else ThirdChart (rightInputs s i))

private def d (s : State K) : Triple K :=
  original ((firstOutput s).2.2, (secondOutput s).2.2, (thirdOutput s).2.2)

private def e (s : State K) : Triple K := original (s 2, s 4, s 5)

private def f (s : State K) : Triple K := original (s 1, s 3, (d s).2.2)

private def g (s : State K) : Triple K := original (s 0, (f s).2.1, (d s).2.1)

private def j (s : State K) : Triple K := original ((g s).1, (f s).1, (d s).1)

private theorem evaluate (q : Triple K) (h : OriginalChart q) :
    ThirdGraph (q.1, q.2.1, (original q).2.2)
      ((original q).1, (original q).2.1, q.2.2) :=
  (HirotaDivisionRingGraphs.third_graph_iff _ _ _ _ _ _).mp ⟨h, rfl⟩

/-- The explicit rational point reconstructs the ordinary all-ones seed. -/
theorem rational_seed :
    seed (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) = ![1, 1, 1, 1, 1, 1] := by
  ext i
  fin_cases i <;> norm_num [seed, firstOutput, secondOutput, thirdOutput, third]

/-- The pointwise guard has a regular rational instance. -/
theorem rational_guard : Guard (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [ThirdChart]
  · norm_num [firstOutput, third, ThirdChart]
  · norm_num [firstOutput, secondOutput, third, ThirdChart]
  · rw [rational_seed]
    exact HirotaDivisionRingTetrahedron.rational_control.1

private structure Certificate (s : State K) : Prop where
  originalLeft : OriginalChart
    ((firstOutput s).2.2, (secondOutput s).2.2, (thirdOutput s).2.2)
  originalRight : OriginalChart (s 2, s 4, s 5)
  companionFirst : ThirdGraph (s 1, s 3, (e s).2.2) ((f s).1, (f s).2.1, (d s).2.2)
  companionSecond : ThirdGraph (s 0, (f s).2.1, (e s).2.1)
    ((g s).1, (g s).2.1, (d s).2.1)
  companionThird : ThirdGraph ((g s).1, (f s).1, (e s).1)
    ((j s).1, (j s).2.1, (d s).1)
  endpointFirst : (secondOutput s).1 = (j s).1
  endpointSecond : (thirdOutput s).1 = (j s).2.1
  endpointFourth : (thirdOutput s).2.1 = (g s).2.1

private theorem certificate (s : State K) (hGuard : Guard s) : Certificate s := by
  have ha : OriginalGraph (s 0, s 1, (firstOutput s).2.2)
      ((firstOutput s).1, (firstOutput s).2.1, s 2) := recover _ hGuard.1
  have hb : OriginalGraph ((firstOutput s).1, s 3, (secondOutput s).2.2)
      ((secondOutput s).1, (secondOutput s).2.1, s 4) := recover _ hGuard.2.1
  have hc : OriginalGraph
      ((firstOutput s).2.1, (secondOutput s).2.1, (thirdOutput s).2.2)
      ((thirdOutput s).1, (thirdOutput s).2.1, s 5) := recover _ hGuard.2.2.1
  have hOrd := hGuard.2.2.2
  have hTE := HirotaDivisionRingTetrahedron.tetrahedron (seed s) hOrd
  have he : ![(secondOutput s).1, (thirdOutput s).1, (e s).1,
      (thirdOutput s).2.1, (e s).2.1, (e s).2.2] =
      ![(j s).1, (j s).2.1, (j s).2.2, (g s).2.1, (g s).2.2, (f s).2.2] := by
    funext i
    have hi := congrArg (fun q : State K ↦ q i) hTE
    fin_cases i <;>
      simpa [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
        seed, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        ha.2, hb.2, hc.2, d, e, f, g, j] using hi
  have he0 : (secondOutput s).1 = (j s).1 := congrArg (fun q : State K ↦ q 0) he
  have he1 : (thirdOutput s).1 = (j s).2.1 := congrArg (fun q : State K ↦ q 1) he
  have he2 : (e s).1 = (j s).2.2 := congrArg (fun q : State K ↦ q 2) he
  have he3 : (thirdOutput s).2.1 = (g s).2.1 := congrArg (fun q : State K ↦ q 3) he
  have he4 : (e s).2.1 = (g s).2.2 := congrArg (fun q : State K ↦ q 4) he
  have he5 : (e s).2.2 = (f s).2.2 := congrArg (fun q : State K ↦ q 5) he
  have hod : OriginalChart
      ((firstOutput s).2.2, (secondOutput s).2.2, (thirdOutput s).2.2) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, readTriple] using (hOrd 0).2
  have hoe : OriginalChart (s 2, s 4, s 5) := by
    simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃, step₁₂₄, step₁₃₄,
      onTriple, readTriple, Function.update, ha.2, hb.2, hc.2] using (hOrd 3).1
  have hof : OriginalChart (s 1, s 3, (d s).2.2) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, onTriple,
      readTriple, Function.update, d] using (hOrd 1).2
  have hog : OriginalChart (s 0, (f s).2.1, (d s).2.1) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄, onTriple,
      readTriple, Function.update, d, f] using (hOrd 2).2
  have hoj : OriginalChart ((g s).1, (f s).1, (d s).1) := by
    simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄, step₁₃₄, step₁₂₄,
      onTriple, readTriple, Function.update, d, f, g] using (hOrd 3).2
  refine ⟨hod, hoe, ?_, ?_, ?_, he0, he1, he3⟩
  · rw [he5]
    exact evaluate _ hof
  · rw [he4]
    exact evaluate _ hog
  · rw [he2]
    exact evaluate _ hoj

/-- Source `en2` holds pointwise under the explicit companion and reconstructed-seed guards. -/
theorem entwining (s : State K) (hGuard : Guard s) :
    EntwiningTetrahedron.leftPath third third third original s =
      EntwiningTetrahedron.rightPath third third third original s := by
  have h := certificate s hGuard
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      show third (s 0, s 1, s 2) = firstOutput s from rfl,
      show third ((firstOutput s).1, s 3, s 4) = secondOutput s from rfl,
      show third ((firstOutput s).2.1, (secondOutput s).2.1, s 5) = thirdOutput s from rfl,
      show original ((firstOutput s).2.2, (secondOutput s).2.2, (thirdOutput s).2.2) =
        d s from rfl,
      show original (s 2, s 4, s 5) = e s from rfl,
      h.companionFirst.2, h.companionSecond.2, h.companionThird.2,
      h.endpointFirst, h.endpointSecond, h.endpointFourth]

/-- The stated guard implies every actual local chart on both entwining paths. -/
theorem actualCharts (s : State K) (hGuard : Guard s) : ActualCharts s := by
  have h := certificate s hGuard
  intro i
  fin_cases i <;>
    simp [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple,
      readTriple, Function.update,
      show third (s 0, s 1, s 2) = firstOutput s from rfl,
      show third ((firstOutput s).1, s 3, s 4) = secondOutput s from rfl,
      show third ((firstOutput s).2.1, (secondOutput s).2.1, s 5) = thirdOutput s from rfl,
      show original (s 2, s 4, s 5) = e s from rfl,
      h.companionFirst.2, h.companionSecond.2, hGuard.1, hGuard.2.1, hGuard.2.2.1,
      h.originalLeft, h.originalRight, h.companionFirst.1, h.companionSecond.1,
      h.companionThird.1]

/-- The rational control satisfies all eight actual entwining-call charts. -/
theorem rational_actualCharts :
    ActualCharts (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) :=
  actualCharts _ rational_guard

/-- Both rational control paths have the predicted explicit endpoint. -/
theorem rational_endpoints :
    EntwiningTetrahedron.leftPath third third third original
        (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) =
      ![1 / 3, 1, 1 / 2, 3, 2, 1 / 2] ∧
    EntwiningTetrahedron.rightPath third third third original
        (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) =
      ![1 / 3, 1, 1 / 2, 3, 2, 1 / 2] := by
  have hl : EntwiningTetrahedron.leftPath third third third original
      (![1, 1, 1 / 2, 1, 2 / 3, 1 / 2] : State ℚ) =
      ![1 / 3, 1, 1 / 2, 3, 2, 1 / 2] := by
    ext i
    fin_cases i <;>
      norm_num [EntwiningTetrahedron.leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
        onTriple, readTriple, original, third]
  exact ⟨hl, (entwining _ rational_guard).symm.trans hl⟩

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingThirdEntwining
