module

public import IntegrableSystems.Simplex.TrackT.VaryingDiagonalLaxLocal
public import IntegrableSystems.Simplex.TrackT.HirotaPositive
public import IntegrableSystems.Simplex.TrackT.LowerTriangularLaxFolklore

/-!
# The literal Lax implication for one varying diagonal entry

Every fixed choice of the other three entries is retained. The only potentially
nontrivial slice is the Hirota family, where original solvability supplies every actual
path chart and original uniqueness separates carrier labels at the final outputs.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.VaryingDiagonalLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple VaryingDiagonalLaxLocal
open LowerTriangularLaxFolklore (labelTriple)

variable {K X : Type*} [Field K]

private theorem original_eq (q : Triple K) :
    HirotaCompanionCharts.original q =
      (q.1 * q.2.1 / (q.1 + q.2.2), q.1 + q.2.2, q.2.1 * q.2.2 / (q.1 + q.2.2)) := by
  simp only [HirotaCompanionCharts.original, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- On its displayed nonzero sum chart, the actual matrix equation is equivalent to the
literal Hirota update of the varying labels. Zero individual input labels are not excluded. -/
theorem hirota_local_output_iff (a : X → K) (q q' : Triple X)
    (hs : a q.1 + a q.2.2 ≠ 0) :
    LocalEquation 1 1 0 a q q' ↔
      labelTriple a q' = HirotaCompanionCharts.original (labelTriple a q) := by
  rw [hirota_local_iff, original_eq]
  simp only [labelTriple, Prod.mk.injEq]
  constructor
  · rintro ⟨hu, hw, hv⟩
    rw [hv] at hu
    refine ⟨(eq_div_iff hs).mpr hu, hv, (eq_div_iff hs).mpr ?_⟩
    linear_combination (a q.1 + a q.2.2) * hw - hu
  · rintro ⟨hu, hv, hw⟩
    refine ⟨?_, ?_, hv⟩
    · rw [hu, hv]
      field_simp [hs]
    · rw [hu, hw]
      field_simp [hs]

/-- When no varying label is zero, every required sum is a nonzero actual middle output.
The original local equations therefore supply all scalar Hirota input charts. -/
theorem hirota_chart_of_local (a : X → K) (R : Triple X → Triple X)
    (ha : ∀ x, a x ≠ 0) (h : ∀ q, LocalEquation 1 1 0 a q (R q)) (q : Triple X) :
    HirotaCompanionCharts.OriginalChart (labelTriple a q) := by
  refine ⟨ha _, ha _, ha _, ?_⟩
  have he := ((hirota_local_iff a q (R q)).mp (h q)).2.2
  exact he.symm.trans_ne (ha _)

omit [Field K] in
private theorem label_onTriple (a : X → K) (R : Triple X → Triple X)
    (T : Triple K → Triple K) (h : ∀ q, labelTriple a (R q) = T (labelTriple a q))
    (i j k : Fin 6) (s : State X) :
    a ∘ onTriple R i j k s = onTriple T i j k (a ∘ s) := by
  have he := h (readTriple s i j k)
  have h1 := congrArg (fun q : Triple K ↦ q.1) he
  have h2 := congrArg (fun q : Triple K ↦ q.2.1) he
  have h3 := congrArg (fun q : Triple K ↦ q.2.2) he
  funext l
  by_cases hk : l = k
  · subst l
    simpa [onTriple, Function.update, labelTriple, readTriple, Function.comp_def] using h3
  · by_cases hj : l = j
    · subst l
      simpa [onTriple, Function.update, hk, labelTriple, readTriple, Function.comp_def] using h2
    · by_cases hi : l = i
      · subst l
        simpa [onTriple, Function.update, hk, hj, labelTriple, readTriple,
          Function.comp_def] using h1
      · simp [onTriple, Function.update, hk, hj, hi, Function.comp_def]

/-- The original local iff implies the tetrahedron identity on the entire Hirota matrix
slice. Zero labels force carrier collapse; otherwise every actual rational chart follows
from solvability, and output separation needs no global injective-label assumption. -/
theorem hirota_tetrahedron (a : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation 1 1 0 a q q' ↔ q' = R q) : IsTetrahedronMap R := by
  by_cases ha : ∀ x, a x ≠ 0
  · have hl (q : Triple X) : LocalEquation 1 1 0 a q (R q) := (h q (R q)).mpr rfl
    have hc := hirota_chart_of_local a R ha hl
    have hs (q : Triple X) :
        labelTriple a (R q) = HirotaCompanionCharts.original (labelTriple a q) :=
      (hirota_local_output_iff a q (R q) (hc q).2.2.2).mp (hl q)
    have ht := label_onTriple a R HirotaCompanionCharts.original hs
    have hread (s : State X) (i j k : Fin 6) :
        readTriple (a ∘ s) i j k = labelTriple a (readTriple s i j k) := rfl
    intro s
    have hli (i : Fin 4) : leftInputs HirotaCompanionCharts.original (a ∘ s) i =
        labelTriple a (leftInputs R s i) := by
      fin_cases i <;>
        simp [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, ← ht, hread]
    have hri (i : Fin 4) : rightInputs HirotaCompanionCharts.original (a ∘ s) i =
        labelTriple a (rightInputs R s i) := by
      fin_cases i <;>
        simp [rightInputs, step₂₃₄, step₁₃₄, step₁₂₄, ← ht, hread]
    have hdom : PathsDomain HirotaCompanionCharts.original
        HirotaCompanionCharts.OriginalChart (a ∘ s) := by
      intro i
      rw [hli, hri]
      exact ⟨hc _, hc _⟩
    have hleft : a ∘ leftPath R s = leftPath HirotaCompanionCharts.original (a ∘ s) := by
      simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, ht]
    have hright : a ∘ rightPath R s = rightPath HirotaCompanionCharts.original (a ∘ s) := by
      simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, ht]
    have he := hleft.trans ((HirotaTetrahedron.tetrahedron (a ∘ s) hdom).trans hright.symm)
    funext i
    exact LaxOutputSeparation.eq_of_output_of_matrix_eq (fun x ↦ matrix 1 1 0 (a x)) R h
      _ _ (LaxOutputSeparation.outputLabel_leftPath R s i)
      (congrArg (matrix 1 1 0) (congrFun he i))
  · push Not at ha
    obtain ⟨o, ho⟩ := ha
    let := subsingleton_of_hirota_zero a R o ho h
    intro s
    exact Subsingleton.elim _ _

/-- The original literal Lax folklore implication for every family with one varying first
diagonal entry and the other three entries fixed. All fixed parameters, all field
characteristics and arbitrary carriers are included; no extra regularity or injectivity
hypothesis is imposed. -/
theorem varyingFirstDiagonal (b c d : K) (a : X → K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (matrix b c d (a q'.1)) * emb13 (matrix b c d (a q'.2.1)) *
          emb23 (matrix b c d (a q'.2.2)) =
        emb23 (matrix b c d (a q.2.2)) * emb13 (matrix b c d (a q.2.1)) *
          emb12 (matrix b c d (a q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  by_cases hd : d = 0
  · subst d
    by_cases hb : b = 1
    · subst b
      by_cases hc : c = 1
      · subst c
        exact hirota_tetrahedron a R h
      · let := subsingleton_unless_hirota 1 c a R (Or.inr hc) h
        intro s
        exact Subsingleton.elim _ _
    · let := subsingleton_unless_hirota b c a R (Or.inl hb) h
      intro s
      exact Subsingleton.elim _ _
  · let := subsingleton_of_nonzero_second_diagonal b c d a R hd h
    intro s
    exact Subsingleton.elim _ _

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The existing positive Hirota map satisfies exactly the original local matrix iff for
this varying-diagonal family, giving a total nontrivial realization of its surviving slice. -/
theorem positive_hirota_local_iff (q q' : Triple (HirotaPositive.Positive K)) :
    LocalEquation 1 1 0 (Subtype.val : HirotaPositive.Positive K → K) q q' ↔
      q' = HirotaPositive.map q := by
  rw [hirota_local_output_iff _ q q'
    (ne_of_gt (add_pos q.1.property q.2.2.property))]
  change HirotaPositive.tripleValue q' = HirotaPositive.tripleValue (HirotaPositive.map q) ↔ _
  exact HirotaPositive.tripleValue_injective.eq_iff

/-- The positive real Hirota realization has original local uniqueness, a total tetrahedron
identity, and an explicitly moved all-one input. -/
theorem positive_hirota_control :
    (∀ q q' : Triple (HirotaPositive.Positive ℝ),
      LocalEquation 1 1 0 Subtype.val q q' ↔ q' = HirotaPositive.map q) ∧
      IsTetrahedronMap (HirotaPositive.map (K := ℝ)) ∧
      HirotaPositive.map HirotaPositive.control ≠ HirotaPositive.control :=
  ⟨positive_hirota_local_iff, HirotaPositive.isTetrahedronMap,
    HirotaPositive.control_moved_and_fixed.1⟩

end IntegrableSystems.Simplex.TrackT.VaryingDiagonalLaxFolklore
