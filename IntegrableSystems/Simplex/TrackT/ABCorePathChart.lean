module

public import IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization

/-!
# The actual A/B core paths lie in the normalized factorization chart

The local core retains its original two determinant pivots and common denominator.
The middle determinant, corresponding to plane14 in the six-factor problem,
is not assumed nonzero. This file supplies endpoint chart facts, not injectivity.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization

open LocalTetrahedron3x3.Selected NormalizedSixBlockFactorization RefactorizationPrinciple

variable {K : Type*} [Field K]

/-- Every local core output preserves its corresponding input determinant. -/
theorem core_det (q : Triple (Block K)) (h : CoreRegular q) :
    det (core q).1 = det q.1 ∧ det (core q).2.1 = det q.2.1 ∧
      det (core q).2.2 = det q.2.2 := by
  simpa only [core, det_block, abDet_pad] using
    And.intro (abU_det (pad q.1) (pad q.2.1) (pad q.2.2) h.2.2)
      (And.intro (abV_det (pad q.1) (pad q.2.1) (pad q.2.2) h.1 h.2.1)
        (abW_det (pad q.1) (pad q.2.1) (pad q.2.2) 0 h.1 h.2.2))

/-- The short middle-output pivot at one actual core input. -/
def corePivot (q : Triple (Block K)) : K :=
  abCorePivot (pad q.1) (pad q.2.1) (pad q.2.2)

/-- The original core chart makes its short pivot nonzero. -/
theorem corePivot_ne_zero (q : Triple (Block K)) (h : CoreRegular q) : corePivot q ≠ 0 :=
  (abCorePivot_ne_zero_iff (pad q.1) (pad q.2.1) (pad q.2.2) h.1 h.2.1).2 h.2.2

/-- First entry of the first core output, including singular totalized inputs. -/
theorem core_first_zero (q : Triple (Block K)) : (core q).1 0 = q.1 0 * q.2.1 0 := rfl

/-- The middle core output is normalized at every input. -/
theorem core_middle_zero (q : Triple (Block K)) : (core q).2.1 0 = 1 := rfl

/-- First entry of the third core output, including singular totalized inputs. -/
theorem core_third_zero (q : Triple (Block K)) : (core q).2.2 0 = q.2.1 0 * q.2.2 0 := rfl

/-- The three output lower-right entries in the compact pivot presentation. -/
theorem core_diagonals (q : Triple (Block K)) (h : CoreRegular q) :
    (core q).1 3 = q.1 3 * q.2.1 3 / corePivot q ∧
    (core q).2.1 3 = corePivot q ∧
    (core q).2.2 3 = q.2.1 3 * q.2.2 3 / corePivot q := by
  simpa [core, block, pad, corePivot] using
    And.intro (congrArg (fun f : Fin 5 → K ↦ f 3)
      (abU_compact (pad q.1) (pad q.2.1) (pad q.2.2) h.1 h.2.1 h.2.2))
      (And.intro (congrArg (fun f : Fin 5 → K ↦ f 3)
        (abV_compact (pad q.1) (pad q.2.1) (pad q.2.2) h.1 h.2.1))
        (congrArg (fun f : Fin 5 → K ↦ f 3)
          (abW_compact (pad q.1) (pad q.2.1) (pad q.2.2) 0 h.1 h.2.1 h.2.2)))

/-- Supporting a regular core update preserves the determinant at every state coordinate. -/
theorem core_onTriple_det (s : State (Block K)) (i j k : Fin 6)
    (h : CoreRegular (readTriple s i j k)) :
    det ∘ onTriple core i j k s = det ∘ s := by
  have hd := core_det (s i, s j, s k) h
  simp [onTriple, Function.comp_update, hd.1, hd.2.1, hd.2.2, readTriple]
  change Function.update (Function.update (Function.update (det ∘ s) i ((det ∘ s) i))
    j ((det ∘ s) j)) k ((det ∘ s) k) = det ∘ s
  rw [Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]

/-- Both actual core paths preserve the full six-determinant profile. -/
theorem core_paths_det (s : State (Block K)) (h : PathsDomain core CoreRegular s) :
    det ∘ leftPath core s = det ∘ s ∧ det ∘ rightPath core s = det ∘ s :=
  let l1 := core_onTriple_det s 0 1 2 (h 0).1
  let l2 := core_onTriple_det (step₁₂₃ core s) 0 3 4 (h 1).1
  let l3 := core_onTriple_det (step₁₂₄ core (step₁₂₃ core s)) 1 3 5 (h 2).1
  let l4 := core_onTriple_det (step₁₃₄ core (step₁₂₄ core (step₁₂₃ core s)))
    2 4 5 (h 3).1
  let r1 := core_onTriple_det s 2 4 5 (h 0).2
  let r2 := core_onTriple_det (step₂₃₄ core s) 1 3 5 (h 1).2
  let r3 := core_onTriple_det (step₁₃₄ core (step₂₃₄ core s)) 0 3 4 (h 2).2
  let r4 := core_onTriple_det (step₁₂₄ core (step₁₃₄ core (step₂₃₄ core s)))
    0 1 2 (h 3).2
  ⟨l4.trans (l3.trans (l2.trans l1)), r4.trans (r3.trans (r2.trans r1))⟩

/-- The actual calls force exactly the five initial determinant pivots needed for recovery. -/
theorem core_initial_det_pivots (s : State (Block K)) (h : PathsDomain core CoreRegular s) :
    det (s 0) ≠ 0 ∧ det (s 1) ≠ 0 ∧ det (s 2) ≠ 0 ∧
      det (s 4) ≠ 0 ∧ det (s 5) ≠ 0 :=
  ⟨(h 0).1.1, (h 1).2.1, (h 0).1.2.1, (h 1).1.2.1, (h 0).2.2.1⟩

/-- Both endpoints have the three required first entries equal to one, without chart assumptions. -/
theorem core_paths_normalized (s : State (Block K)) :
    Normalized (leftPath core s) ∧ Normalized (rightPath core s) := by
  simp [Normalized, leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, Function.update, core_first_zero, core_middle_zero, core_third_zero]

/-- The short pivot at a numbered actual forward call. -/
def coreLeftPivot (s : State (Block K)) (i : Fin 4) : K :=
  corePivot (leftInputs core s i)

/-- The short pivot at a numbered actual reverse call. -/
def coreRightPivot (s : State (Block K)) (i : Fin 4) : K :=
  corePivot (rightInputs core s i)

/-- All eight named path pivots are nonzero on the original actual path domain. -/
theorem core_path_pivots_ne_zero (s : State (Block K)) (h : PathsDomain core CoreRegular s) :
    (∀ i, coreLeftPivot s i ≠ 0) ∧ (∀ i, coreRightPivot s i ≠ 0) :=
  ⟨fun i ↦ corePivot_ne_zero (leftInputs core s i) (h i).1,
    fun i ↦ corePivot_ne_zero (rightInputs core s i) (h i).2⟩

/-- The exact six lower-right endpoint coordinates use only the actual short pivots. -/
theorem core_endpoint_diagonals (s : State (Block K)) (h : PathsDomain core CoreRegular s) :
    leftPath core s 1 3 = coreLeftPivot s 0 * coreLeftPivot s 1 / coreLeftPivot s 2 ∧
    leftPath core s 3 3 = coreLeftPivot s 2 ∧
    leftPath core s 4 3 = coreLeftPivot s 3 ∧
    rightPath core s 1 3 = coreRightPivot s 3 ∧
    rightPath core s 3 3 = coreRightPivot s 2 ∧
    rightPath core s 4 3 = coreRightPivot s 1 * coreRightPivot s 0 / coreRightPivot s 2 := by
  have hd := And.intro (core_diagonals (leftInputs core s 0) (h 0).1)
    (And.intro (core_diagonals (leftInputs core s 1) (h 1).1)
    (And.intro (core_diagonals (leftInputs core s 2) (h 2).1)
    (And.intro (core_diagonals (leftInputs core s 3) (h 3).1)
    (And.intro (core_diagonals (rightInputs core s 0) (h 0).2)
    (And.intro (core_diagonals (rightInputs core s 1) (h 1).2)
    (And.intro (core_diagonals (rightInputs core s 2) (h 2).2)
    ((core_diagonals (rightInputs core s 3) (h 3).2))))))))
  simp [leftPath, rightPath, coreLeftPivot, coreRightPivot, leftInputs, rightInputs,
    step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update] at hd ⊢
  rcases hd with ⟨l0, l1, l2, l3, r0, r1, r2, r3⟩
  simp [l0.2.1, l1.2.1, l2.1, l2.2.1, l3.2.1, r0.2.1, r1.2.1, r2.2.1,
    r2.2.2, r3.2.1]

/-- Both actual endpoints satisfy exactly the five determinant and three diagonal guards. -/
theorem core_paths_regular (s : State (Block K)) (h : PathsDomain core CoreRegular s) :
    Regular (leftPath core s) ∧ Regular (rightPath core s) :=
  let hd := core_paths_det s h
  let hi := core_initial_det_pivots s h
  let hp := core_path_pivots_ne_zero s h
  let he := core_endpoint_diagonals s h
  ⟨⟨(congrFun hd.1 0).trans_ne hi.1,
      (congrFun hd.1 1).trans_ne hi.2.1,
      (congrFun hd.1 2).trans_ne hi.2.2.1,
      (congrFun hd.1 4).trans_ne hi.2.2.2.1,
      (congrFun hd.1 5).trans_ne hi.2.2.2.2,
      he.1.trans_ne (div_ne_zero (mul_ne_zero (hp.1 0) (hp.1 1)) (hp.1 2)),
      he.2.1.trans_ne (hp.1 2), he.2.2.1.trans_ne (hp.1 3)⟩,
    ⟨(congrFun hd.2 0).trans_ne hi.1,
      (congrFun hd.2 1).trans_ne hi.2.1,
      (congrFun hd.2 2).trans_ne hi.2.2.1,
      (congrFun hd.2 4).trans_ne hi.2.2.2.1,
      (congrFun hd.2 5).trans_ne hi.2.2.2.2,
      he.2.2.2.1.trans_ne (hp.2 3), he.2.2.2.2.1.trans_ne (hp.2 2),
      he.2.2.2.2.2.trans_ne (div_ne_zero (mul_ne_zero (hp.2 1) (hp.2 0)) (hp.2 2))⟩⟩

/-- Both actual endpoints lie in the normalized chart
with their common initial determinant labels. -/
theorem core_paths_factorChart (s : State (Block K)) (h : PathsDomain core CoreRegular s) :
    FactorChart (fun i ↦ det (s i)) (leftPath core s) ∧
      FactorChart (fun i ↦ det (s i)) (rightPath core s) :=
  let hn := core_paths_normalized s
  let hr := core_paths_regular s h
  let hd := core_paths_det s h
  ⟨⟨hn.1, hr.1, fun i ↦ congrFun hd.1 i⟩, ⟨hn.2, hr.2, fun i ↦ congrFun hd.2 i⟩⟩

/-- Identity blocks except for a singular all-ones block on the middle plane14. -/
def coreSingularMiddleControl : State (Block K) :=
  ![![1, 0, 0, 1], ![1, 0, 0, 1], ![1, 0, 0, 1],
    ![1, 1, 1, 1], ![1, 0, 0, 1], ![1, 0, 0, 1]]

/-- The allowed zero middle determinant occurs on the actual path domain over every field. -/
theorem core_singularMiddle_control :
    PathsDomain core CoreRegular (coreSingularMiddleControl (K := K)) ∧
      det (coreSingularMiddleControl (K := K) 3) = 0 := by
  norm_num [coreSingularMiddleControl, PathsDomain, leftInputs, rightInputs, CoreRegular,
    step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
    core, block, pad, abU, abV, abW, abDet, abDenom, det, Fin.forall_fin_succ]

end IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization
