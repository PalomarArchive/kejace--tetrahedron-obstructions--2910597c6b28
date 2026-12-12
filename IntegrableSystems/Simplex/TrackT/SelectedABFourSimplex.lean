module

public import IntegrableSystems.Simplex.TrackT.ABCoreTetrahedron
public import IntegrableSystems.Simplex.TrackT.PairedGaugeFourSimplex

/-!
# Lifting the selected A/B core through the five four-simplex supports

This file separates the common six-block tetrahedron identity from the scalar
and gauge wiring of the literal selected maps. The local charts retain their
original determinant and denominator hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedABFourSimplex

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected ABPlaneRefactorization
open NormalizedSixBlockFactorization
open RefactorizationPrinciple

variable {K : Type*} [Field K]

/-- A block and its separate scalar coordinate. -/
abbrev Factor (K : Type*) := Block K × K

/-- Separate the four block coordinates from the fifth scalar. -/
def splitFactor (x : Fin 5 → K) : Factor K := (block x, x 4)

/-- Diagonal conjugation written as a total field formula on blocks. -/
def blockGauge (a : K) (x : Block K) : Block K :=
  ![x 0, a * x 1, x 2 / a, x 3]

omit [Field K] in
/-- The projection to block and scalar loses no coordinate. -/
theorem splitFactor_injective : Function.Injective (splitFactor (K := K)) := by
  intro x y h
  simp [splitFactor, block, funext_iff, Fin.forall_fin_succ] at h ⊢
  tauto

/-- Block gauges compose even for the totalized zero values. -/
theorem blockGauge_mul (a b : K) (x : Block K) :
    blockGauge a (blockGauge b x) = blockGauge (a * b) x := by
  ext i
  fin_cases i <;> simp [blockGauge, div_div, mul_assoc, mul_comm]

/-- Projection of the existing unit gauge is the block gauge. -/
theorem block_abGauge (a : Kˣ) (x : Fin 5 → K) :
    block (abGauge a x) = blockGauge (a : K) (block x) := by
  ext i
  fin_cases i <;> simp [block, abGauge, blockGauge, div_eq_mul_inv, mul_comm]

/-- Padding commutes with the unit gauge. -/
theorem pad_blockGauge (a : Kˣ) (x : Block K) :
    pad (blockGauge (a : K) x) = abGauge a (pad x) := by
  ext i
  fin_cases i <;> simp [pad, abGauge, blockGauge, div_eq_mul_inv, mul_comm]

/-- The common block core has the compatible triple gauge covariance. -/
theorem core_gauge (a c : Kˣ) (x y z : Block K) :
    core (blockGauge (a : K) x, blockGauge ((a * c : Kˣ) : K) y,
      blockGauge (c : K) z) =
    (blockGauge (a : K) (core (x, y, z)).1,
      blockGauge ((a * c : Kˣ) : K) (core (x, y, z)).2.1,
      blockGauge (c : K) (core (x, y, z)).2.2) := by
  simp only [core, pad_blockGauge, abU_gauge, abV_gauge, abW_gauge, block_abGauge]

private theorem pad_block_update (x : Fin 5 → K) :
    pad (block x) = Function.update x 4 0 := by
  ext i
  fin_cases i <;> simp [pad, block, Function.update]

private theorem block_abU (x y z : Fin 5 → K) :
    block (abU x y z) = (core (block x, block y, block z)).1 := by
  change block (abU x y z) = block (abU (pad (block x)) (pad (block y)) (pad (block z)))
  rw [pad_block_update, pad_block_update, pad_block_update]
  ext i
  fin_cases i <;> simp [block, abU, abDet, abDenom, Function.update]

private theorem block_abV (x y z : Fin 5 → K) :
    block (abV x y z) = (core (block x, block y, block z)).2.1 := by
  change block (abV x y z) = block (abV (pad (block x)) (pad (block y)) (pad (block z)))
  rw [pad_block_update, pad_block_update, pad_block_update]
  ext i
  fin_cases i <;> simp [block, abV, abDet, abDenom, Function.update]

private theorem block_abW (x y z : Fin 5 → K) (s : K) :
    block (abW x y z s) = (core (block x, block y, block z)).2.2 := by
  change block (abW x y z s) = block (abW (pad (block x)) (pad (block y)) (pad (block z)) 0)
  rw [pad_block_update, pad_block_update, pad_block_update]
  ext i
  fin_cases i <;> simp [block, abW, abDet, abDenom, Function.update]

/-- The two selected maps after separating their common blocks and scalar flow. -/
def pairedMap (R : Triple (Block K) → Triple (Block K)) (isB : Bool)
    (q : Quadruple (Factor K)) : Quadruple (Factor K) :=
  let r := R (q.1.1, q.2.1.1, q.2.2.1.1)
  ((r.1, q.1.2), (r.2.1, q.2.1.2),
    (r.2.2, if isB then q.2.1.2 * q.2.2.2.2 else q.2.2.1.2),
    (blockGauge (q.2.1.2 / q.1.2) (if isB then q.2.2.1.1 else q.2.2.2.1),
      if isB then q.2.2.1.2 / q.2.1.2 else q.2.2.2.2))

/-- The original local chart, split into its core and scalar parts. -/
def PairedRegular (q : Quadruple (Factor K)) : Prop :=
  CoreRegular (q.1.1, q.2.1.1, q.2.2.1.1) ∧ q.1.2 ≠ 0 ∧ q.2.1.2 ≠ 0

/-- Project all four factors to their block/scalar pairs. -/
def splitQuad (q : Quadruple (Fin 5 → K)) : Quadruple (Factor K) :=
  (splitFactor q.1, splitFactor q.2.1, splitFactor q.2.2.1, splitFactor q.2.2.2)

/-- Splitting factors preserves exactly the original local chart. -/
theorem pairedRegular_splitQuad (q : Quadruple (Fin 5 → K)) :
    PairedRegular (splitQuad q) ↔ ABRegular q.1 q.2.1 q.2.2.1 := by
  simp [PairedRegular, splitQuad, splitFactor, CoreRegular, ABRegular, block, pad,
    abDet, abDenom, and_assoc]

/-- The literal A formula is the A branch of the paired presentation. -/
theorem splitQuad_selectedA (q : Quadruple (Fin 5 → K)) :
    splitQuad (selectedA q) = pairedMap core false (splitQuad q) := by
  rcases q with ⟨x, y, z, t⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact Prod.ext (block_abU x y z) rfl
  · exact Prod.ext (block_abV x y z) rfl
  · exact Prod.ext (block_abW x y z (z 4)) rfl
  · apply Prod.ext
    · change block (aFourth x y t) = blockGauge (y 4 / x 4) (block t)
      ext i
      fin_cases i <;>
        simp [aFourth, block, blockGauge, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    · rfl

/-- The literal B formula is the B branch of the paired presentation. -/
theorem splitQuad_selectedB (q : Quadruple (Fin 5 → K)) :
    splitQuad (selectedB q) = pairedMap core true (splitQuad q) := by
  rcases q with ⟨x, y, z, t⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact Prod.ext (block_abU x y z) rfl
  · exact Prod.ext (block_abV x y z) rfl
  · exact Prod.ext (block_abW x y z (y 4 * t 4)) rfl
  · apply Prod.ext
    · change block (bFourth x y z) = blockGauge (y 4 / x 4) (block z)
      ext i
      fin_cases i <;>
        simp [bFourth, block, blockGauge, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    · rfl

/-- Select the literal A or B map for common transport statements. -/
def selectedMap (isB : Bool) : Quadruple (Fin 5 → K) → Quadruple (Fin 5 → K) :=
  if isB then selectedB else selectedA

/-- The literal selected map and its block/scalar presentation agree exactly. -/
theorem splitQuad_selectedMap (isB : Bool) (q : Quadruple (Fin 5 → K)) :
    splitQuad (selectedMap isB q) = pairedMap core isB (splitQuad q) := by
  cases isB
  · simpa [selectedMap] using splitQuad_selectedA q
  · simpa [selectedMap] using splitQuad_selectedB q

omit [Field K] in
/-- Splitting factors commutes with reading any ordered quadruple. -/
theorem splitQuad_read (s : FourSimplex.State (Fin 5 → K)) (i j k l : Fin 10) :
    splitQuad (readQuadruple s i j k l) =
      readQuadruple (fun m ↦ splitFactor (s m)) i j k l := rfl

/-- Splitting factors commutes with every supported selected update. -/
theorem splitFactor_onQuadruple (isB : Bool) (i j k l : Fin 10)
    (s : FourSimplex.State (Fin 5 → K)) :
    (fun m ↦ splitFactor (onQuadruple (selectedMap isB) i j k l s m)) =
      onQuadruple (pairedMap core isB) i j k l (fun m ↦ splitFactor (s m)) := by
  have h := splitQuad_selectedMap isB (readQuadruple s i j k l)
  have h₀ := congrArg (fun q : Quadruple (Factor K) ↦ q.1) h
  have h₁ := congrArg (fun q : Quadruple (Factor K) ↦ q.2.1) h
  have h₂ := congrArg (fun q : Quadruple (Factor K) ↦ q.2.2.1) h
  have h₃ := congrArg (fun q : Quadruple (Factor K) ↦ q.2.2.2) h
  funext m
  simp only [onQuadruple, Function.update_apply]
  split_ifs <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | rfl

/-- Splitting factors transports both entire five-step paths. -/
theorem splitFactor_paths (isB : Bool) (s : FourSimplex.State (Fin 5 → K)) :
    (fun i ↦ splitFactor (FourSimplex.leftPath (selectedMap isB) s i)) =
      FourSimplex.leftPath (pairedMap core isB) (fun i ↦ splitFactor (s i)) ∧
    (fun i ↦ splitFactor (FourSimplex.rightPath (selectedMap isB) s i)) =
      FourSimplex.rightPath (pairedMap core isB) (fun i ↦ splitFactor (s i)) := by
  simp only [FourSimplex.leftPath, FourSimplex.rightPath, FourSimplex.stepA,
    FourSimplex.stepB, FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE,
    splitFactor_onQuadruple, and_self]

/-- Every actual original local chart transports to the paired presentation. -/
theorem pairedPathsRegular (isB : Bool) (s : FourSimplex.State (Fin 5 → K))
    (h : FourSimplex.PathsRegular (selectedMap isB)
      (fun q ↦ ABRegular q.1 q.2.1 q.2.2.1) s) :
    FourSimplex.PathsRegular (pairedMap core isB) PairedRegular
      (fun i ↦ splitFactor (s i)) := by
  simpa only [FourSimplex.PathsRegular, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE,
    ← splitFactor_onQuadruple, ← splitQuad_read, pairedRegular_splitQuad] using h

/-- The six main blocks in the ordered plane enumeration `(12,13,23,14,24,34)`. -/
def mainBlocks (s : FourSimplex.State (Factor K)) : State (Block K) :=
  ![(s 0).1, (s 1).1, (s 2).1, (s 4).1, (s 5).1, (s 7).1]

private theorem main_stepA (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K)) :
    mainBlocks (FourSimplex.stepA (pairedMap R isB) s) = step₁₂₃ R (mainBlocks s) := by
  funext i
  fin_cases i <;>
    simp [mainBlocks, FourSimplex.stepA, step₁₂₃, onQuadruple, onTriple,
      readQuadruple, readTriple, pairedMap, Function.update]

private theorem main_stepB (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K)) :
    mainBlocks (FourSimplex.stepB (pairedMap R isB) s) = step₁₂₄ R (mainBlocks s) := by
  funext i
  fin_cases i <;>
    simp [mainBlocks, FourSimplex.stepB, step₁₂₄, onQuadruple, onTriple,
      readQuadruple, readTriple, pairedMap, Function.update]

private theorem main_stepC (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K)) :
    mainBlocks (FourSimplex.stepC (pairedMap R isB) s) = step₁₃₄ R (mainBlocks s) := by
  funext i
  fin_cases i <;>
    simp [mainBlocks, FourSimplex.stepC, step₁₃₄, onQuadruple, onTriple,
      readQuadruple, readTriple, pairedMap, Function.update]

private theorem main_stepD (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K)) :
    mainBlocks (FourSimplex.stepD (pairedMap R isB) s) = step₂₃₄ R (mainBlocks s) := by
  funext i
  fin_cases i <;>
    simp [mainBlocks, FourSimplex.stepD, step₂₃₄, onQuadruple, onTriple,
      readQuadruple, readTriple, pairedMap, Function.update]

private theorem main_stepE (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K)) :
    mainBlocks (FourSimplex.stepE (pairedMap R isB) s) = mainBlocks s := by
  funext i
  fin_cases i <;>
    simp [mainBlocks, FourSimplex.stepE, onQuadruple, Function.update]

/-- Both paired paths project to the four supported core moves. -/
theorem mainBlocks_paths (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K)) :
    mainBlocks (FourSimplex.leftPath (pairedMap R isB) s) = leftPath R (mainBlocks s) ∧
    mainBlocks (FourSimplex.rightPath (pairedMap R isB) s) = rightPath R (mainBlocks s) := by
  simp only [FourSimplex.leftPath, FourSimplex.rightPath, main_stepA, main_stepB,
    main_stepC, main_stepD, main_stepE, leftPath, rightPath, and_self]

/-- The eight core updates inherit exactly their local block charts from the paired paths. -/
theorem mainBlocks_pathsDomain (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K))
    (h : FourSimplex.PathsRegular (pairedMap R isB) PairedRegular s) :
    PathsDomain R CoreRegular (mainBlocks s) := by
  rcases h with ⟨hA, hB, hC, hD, _, _, hD', hC', hB', hA'⟩
  have l₀ := hA.1
  change CoreRegular (readTriple (mainBlocks s) 0 1 2) at l₀
  have l₁ := hB.1
  change CoreRegular
    (readTriple (mainBlocks (FourSimplex.stepA (pairedMap R isB) s)) 0 3 4) at l₁
  rw [main_stepA] at l₁
  have l₂ := hC.1
  change CoreRegular (readTriple
    (mainBlocks (FourSimplex.stepB (pairedMap R isB)
      (FourSimplex.stepA (pairedMap R isB) s))) 1 3 5) at l₂
  rw [main_stepB, main_stepA] at l₂
  have l₃ := hD.1
  change CoreRegular (readTriple
    (mainBlocks (FourSimplex.stepC (pairedMap R isB)
      (FourSimplex.stepB (pairedMap R isB)
        (FourSimplex.stepA (pairedMap R isB) s)))) 2 4 5) at l₃
  rw [main_stepC, main_stepB, main_stepA] at l₃
  have r₀ := hD'.1
  change CoreRegular
    (readTriple (mainBlocks (FourSimplex.stepE (pairedMap R isB) s)) 2 4 5) at r₀
  rw [main_stepE] at r₀
  have r₁ := hC'.1
  change CoreRegular (readTriple
    (mainBlocks (FourSimplex.stepD (pairedMap R isB)
      (FourSimplex.stepE (pairedMap R isB) s))) 1 3 5) at r₁
  rw [main_stepD, main_stepE] at r₁
  have r₂ := hB'.1
  change CoreRegular (readTriple
    (mainBlocks (FourSimplex.stepC (pairedMap R isB)
      (FourSimplex.stepD (pairedMap R isB)
        (FourSimplex.stepE (pairedMap R isB) s)))) 0 3 4) at r₂
  rw [main_stepC, main_stepD, main_stepE] at r₂
  have r₃ := hA'.1
  change CoreRegular (readTriple
    (mainBlocks (FourSimplex.stepB (pairedMap R isB)
      (FourSimplex.stepC (pairedMap R isB)
        (FourSimplex.stepD (pairedMap R isB)
          (FourSimplex.stepE (pairedMap R isB) s))))) 0 1 2) at r₃
  rw [main_stepB, main_stepC, main_stepD, main_stepE] at r₃
  intro i
  fin_cases i
  · exact ⟨l₀, r₀⟩
  · exact ⟨l₁, r₁⟩
  · exact ⟨l₂, r₂⟩
  · exact ⟨l₃, r₃⟩

/-- The seven scalar gauge pivots follow from the actual two computation paths. -/
theorem paired_scalar_nonzero (R : Triple (Block K) → Triple (Block K))
    (isB : Bool) (s : FourSimplex.State (Factor K))
    (h : FourSimplex.PathsRegular (pairedMap R isB) PairedRegular s) :
    ∀ i : Fin 7, (s i.castSucc.castSucc.castSucc).2 ≠ 0 := by
  rcases h with ⟨hA, hB, _, _, _, hE', hD', _, _, _⟩
  have ha : (s 0).2 ≠ 0 := hA.2.1
  have hb : (s 1).2 ≠ 0 := hA.2.2
  have he : (s 4).2 ≠ 0 := by
    simpa [FourSimplex.stepA, onQuadruple, readQuadruple, Function.update] using hB.2.2
  have hd : (s 3).2 ≠ 0 := hE'.2.1
  have hg : (s 6).2 ≠ 0 := hE'.2.2
  have hc : (s 2).2 ≠ 0 := by
    simpa [FourSimplex.stepE, onQuadruple, readQuadruple, Function.update] using hD'.2.1
  have hf : (s 5).2 ≠ 0 := by
    simpa [FourSimplex.stepE, onQuadruple, readQuadruple, Function.update] using hD'.2.2
  intro i
  fin_cases i <;> assumption

/-- The unit-gauge identity also has the explicit nonzero-scalar form used in paired wiring. -/
theorem core_gauge_of_ne_zero (a c : K) (ha : a ≠ 0) (hc : c ≠ 0)
    (x y z : Block K) :
    core (blockGauge a x, blockGauge (a * c) y, blockGauge c z) =
      (blockGauge a (core (x, y, z)).1,
        blockGauge (a * c) (core (x, y, z)).2.1,
        blockGauge c (core (x, y, z)).2.2) := by
  simpa using core_gauge (Units.mk0 a ha) (Units.mk0 c hc) x y z

/-- A tetrahedron theorem for the common core proves either literal selected-map identity
on its original ten local charts. The core hypothesis uses its actual eight-call domain. -/
theorem selectedMap_paths_eq_of_core
    (hcore : ∀ p : State (Block K), PathsDomain core CoreRegular p →
      leftPath core p = rightPath core p)
    (isB : Bool) (s : FourSimplex.State (Fin 5 → K))
    (h : FourSimplex.PathsRegular (selectedMap isB)
      (fun q ↦ ABRegular q.1 q.2.1 q.2.2.1) s) :
    FourSimplex.leftPath (selectedMap isB) s = FourSimplex.rightPath (selectedMap isB) s := by
  have hp := pairedPathsRegular isB s h
  have ht := hcore (mainBlocks (fun i ↦ splitFactor (s i)))
    (mainBlocks_pathsDomain core isB (fun i ↦ splitFactor (s i)) hp)
  have hs := paired_scalar_nonzero core isB (fun i ↦ splitFactor (s i)) hp
  have he := PairedGaugeFourSimplex.paired_paths_eq core blockGauge
    blockGauge_mul core_gauge_of_ne_zero isB (fun i ↦ splitFactor (s i)) hs ht
  funext i
  apply splitFactor_injective
  exact congrFun ((splitFactor_paths isB s).1.trans
    (he.trans (splitFactor_paths isB s).2.symm)) i

/-- The literal selected A map satisfies the four-simplex equation on its original domain. -/
theorem selectedA_fourSimplex : AFourSimplexObligation K := by
  intro s h
  simpa [selectedMap] using selectedMap_paths_eq_of_core core_tetrahedron false s h

/-- The literal selected B map satisfies the four-simplex equation on its original domain. -/
theorem selectedB_fourSimplex : BFourSimplexObligation K := by
  intro s h
  simpa [selectedMap] using selectedMap_paths_eq_of_core core_tetrahedron true s h

end IntegrableSystems.Simplex.TrackT.SelectedABFourSimplex
