module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.SubdivisionVolume

/-! Actual determinant weights and independent edges of fully mixed cells. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- Three arbitrary endpoint pairs have determinant volume, including the
rank-deficient case. Translation and centering are proved geometrically. -/
theorem volume_three_pairs (first last : Fin 3 → R3) :
    (volume (∑ i, convexHull ℝ ({first i, last i} : Set R3))).toReal =
      |(Matrix.of (fun i => last i - first i)).det| := by
  classical
  let A : Fin 3 → Finset R3 := fun i => {first i, last i}
  have hc (i : Fin 3) : centeredHull (A i) (first i) = segment ℝ 0 (last i - first i) := by
    simp [centeredHull, A, convexHull_pair]
  have hcenter := centeredHullSum_volume A first (fun _ => (1 : ℝ))
  simp only [one_smul] at hcenter
  have hv := volume_three_segments (last 0 - first 0) (last 1 - first 1) (last 2 - first 2)
  have hrows : Matrix.of ![last 0 - first 0, last 1 - first 1, last 2 - first 2] =
      Matrix.of (fun i => last i - first i) := by
    ext i j
    fin_cases i <;> rfl
  rw [hrows] at hv
  have hreal := congrArg ENNReal.toReal hcenter
  simp only [hc] at hreal
  have hvsum : (volume (∑ i, segment ℝ 0 (last i - first i))).toReal =
      |(Matrix.of (fun i => last i - first i)).det| := by
    simpa [Fin.sum_univ_succ, add_assoc] using hv
  simpa [A] using hreal.trans hvsum

/-- In a fine coherent cell, selecting one nonbase endpoint in every slot
gives three independent edge vectors. -/
theorem fine_pair_edges_linearIndependent {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (hfine : FineHeights A h) (C : CoherentTuple A h) (first last : Fin 3 → R3)
    (hne : ∀ i, first i ≠ last i)
    (hpair : ∀ i, (C.val i).val = {first i, last i}) :
    LinearIndependent ℝ (fun i => last i - first i) := by
  classical
  let b : ∀ i, ↥((C.val i).val) := fun i =>
    ⟨first i, by rw [hpair i]; exact Finset.mem_insert_self _ _⟩
  let q : ∀ i, ↥((C.val i).val) := fun i =>
    ⟨last i, by rw [hpair i]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let e : Fin 3 → ColoredEdgeIndex (fun i => (C.val i).val) b := fun i =>
    ⟨i, ⟨q i, fun heq => hne i (congrArg Subtype.val heq).symm⟩⟩
  have hinj : Function.Injective e := fun _ _ heq => congrArg Sigma.fst heq
  exact (hfine C b).comp e hinj

theorem fine_pair_edges_det_ne_zero {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (hfine : FineHeights A h) (C : CoherentTuple A h) (first last : Fin 3 → R3)
    (hne : ∀ i, first i ≠ last i)
    (hpair : ∀ i, (C.val i).val = {first i, last i}) :
    (Matrix.of (fun i => last i - first i)).det ≠ 0 := by
  have hi : IsUnit (Matrix.of (fun i => last i - first i)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp (fine_pair_edges_linearIndependent hfine C first last hne hpair)
  exact (hi.map Matrix.detMonoidHom).ne_zero

theorem fine_mixed_cell_endpoints {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (hfine : FineHeights A h) (C : CoherentTuple A h)
    (hcard : ∀ i, ((C.val i).val).card = 2) :
    ∃ first last : Fin 3 → R3, (∀ i, first i ≠ last i ∧ (C.val i).val = {first i, last i}) ∧
      (Matrix.of (fun i => last i - first i)).det ≠ 0 := by
  classical
  choose first last hne hpair using fun i => Finset.card_eq_two.mp (hcard i)
  exact ⟨first, last, fun i => ⟨hne i, hpair i⟩,
    fine_pair_edges_det_ne_zero hfine C first last hne hpair⟩

/-- Actual geometric weight of a coherent cell with two vertices per slot. -/
theorem mixed_cell_volume_eq_abs_det {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (C : CoherentTuple A h) (first last : Fin 3 → R3)
    (hpair : ∀ i, (C.val i).val = {first i, last i}) :
    (volume (tupleCell C.val (fun _ => 1))).toReal =
      |(Matrix.of (fun i => last i - first i)).det| := by
  have heq : tupleCell C.val (fun _ => (1 : ℝ)) =
      ∑ i, convexHull ℝ ({first i, last i} : Set R3) := by
    unfold tupleCell
    apply Finset.sum_congr rfl
    intro i _
    rw [hpair i, one_smul]
    simp
  rw [heq]
  exact volume_three_pairs first last

abbrev MixedTuple (A : Fin 3 → Finset R3) (h : Fin 3 → R3 → ℝ) :=
  {C : CoherentTuple A h // ∀ i, ((C.val i).val).card = 2}

noncomputable instance mixedTupleFintype (A : Fin 3 → Finset R3) (h : Fin 3 → R3 → ℝ) :
    Fintype (MixedTuple A h) := by
  classical
  infer_instance

def mixedFirst {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (C : MixedTuple A h) (i : Fin 3) : R3 :=
  Classical.choose (Finset.card_eq_two.mp (C.property i))

def mixedLast {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (C : MixedTuple A h) (i : Fin 3) : R3 :=
  Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (C.property i)))

theorem mixedEndpoints_spec {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (C : MixedTuple A h) (i : Fin 3) :
    mixedFirst C i ≠ mixedLast C i ∧
      (C.val.val i).val = {mixedFirst C i, mixedLast C i} :=
  Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (C.property i)))

def mixedDeterminant {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (C : MixedTuple A h) : ℝ :=
  (Matrix.of (fun i => mixedLast C i - mixedFirst C i)).det

theorem mixedDeterminant_ne_zero {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (hfine : FineHeights A h) (C : MixedTuple A h) : mixedDeterminant C ≠ 0 :=
  fine_pair_edges_det_ne_zero hfine C.val (mixedFirst C) (mixedLast C)
    (fun i => (mixedEndpoints_spec C i).1) (fun i => (mixedEndpoints_spec C i).2)

theorem mixedCellSum_eq_determinant_sum (A : Fin 3 → Finset R3) (h : Fin 3 → R3 → ℝ) :
    mixedCellSum A h = ∑ C : MixedTuple A h, |mixedDeterminant C| := by
  classical
  calc
    mixedCellSum A h = ∑ C : MixedTuple A h,
        (volume (tupleCell C.val.val (fun _ => 1))).toReal := by
      unfold mixedCellSum
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun C => by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      exact mixed_cell_volume_eq_abs_det C.val (mixedFirst C) (mixedLast C)
        (fun i => (mixedEndpoints_spec C i).2)

theorem MV_eq_mixed_determinant_sum (A B C : Finset Z3) (h : Fin 3 → R3 → ℝ)
    (hfine : FineHeights (realSupportTriple A B C) h) :
    MV A B C = ∑ D : MixedTuple (realSupportTriple A B C) h, |mixedDeterminant D| := by
  rw [MV_eq_coherent_mixed_cells A B C h hfine, mixedCellSum_eq_determinant_sum]

end IntegrableSystems.Simplex.TetrahedronPolytopes
