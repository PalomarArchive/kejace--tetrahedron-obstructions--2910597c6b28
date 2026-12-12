module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.MixedCellVolume
public import IntegrableSystems.Simplex.TetrahedronPolytopes.FineGeneric

/-! Explicit factorial coefficients of fine coherent cells in dimension three. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

def groupedSupport (v : Fin 3 → R3) (colour : Fin 3 → Fin 3) (i : Fin 3) : Finset R3 := by
  classical
  exact insert 0 ((Finset.univ.filter fun j => colour j = i).image v)

def groupedCell (v : Fin 3 → R3) (colour : Fin 3 → Fin 3) : Set R3 :=
  ∑ i, convexHull ℝ (groupedSupport v colour i : Set R3)

private theorem volume_segment_triangle (u v w : R3) :
    (volume (segment ℝ 0 w + convexHull ℝ ({0, u, v} : Set R3))).toReal =
      |(Matrix.of ![u, v, w]).det| / 2 := by
  rw [add_comm]
  exact volume_triangle_prism u v w

private theorem volume_three_segments_assoc (u v w : R3) :
    (volume (segment ℝ 0 u + (segment ℝ 0 v + segment ℝ 0 w))).toReal =
      |(Matrix.of ![u, v, w]).det| := by
  rw [← add_assoc]
  exact volume_three_segments u v w

theorem standard_groupedCell_volume (a b c : Fin 3) :
    (volume (groupedCell (fun j => Pi.single j 1) ![a, b, c])).toReal =
      1 / ∏ i : Fin 3, (((Finset.univ : Finset (Fin 3)).filter
        fun j => (![a, b, c] : Fin 3 → Fin 3) j = i).card.factorial : ℝ) := by
  classical
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := rfl
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [groupedCell, groupedSupport, hu, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Finset.filter_insert, Finset.filter_singleton,
      convexHull_pair, Set.singleton_zero, volume_tetrahedron_zero, volume_triangle_prism,
      volume_segment_triangle, volume_three_segments_assoc, Matrix.det_fin_three, Pi.single_apply]

theorem groupedCell_image (F : R3 →ₗ[ℝ] R3) (v : Fin 3 → R3) (colour : Fin 3 → Fin 3) :
    F '' groupedCell v colour = groupedCell (F ∘ v) colour := by
  classical
  rw [groupedCell, Set.image_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.image_convexHull]
  congr 1
  simp [groupedSupport, Set.image_image, Function.comp_def]

theorem groupedCell_volume (v : Fin 3 → R3) (colour : Fin 3 → Fin 3) :
    (volume (groupedCell v colour)).toReal = |(Matrix.of v).det| /
      ∏ i : Fin 3, (((Finset.univ : Finset (Fin 3)).filter fun j => colour j = i).card.factorial : ℝ) := by
  have hcolour : ![colour 0, colour 1, colour 2] = colour := by
    funext i
    fin_cases i <;> rfl
  have hstd := standard_groupedCell_volume (colour 0) (colour 1) (colour 2)
  rw [hcolour] at hstd
  let F := Matrix.toLin' (Matrix.of v).transpose
  have himage : F '' groupedCell (fun j => Pi.single j 1) colour = groupedCell v colour := by
    rw [groupedCell_image]
    congr 1
    funext j
    ext i
    simp [F, Matrix.toLin'_apply, Matrix.col]
  have hv := Measure.addHaar_image_linearMap volume F (groupedCell (fun j => Pi.single j 1) colour)
  rw [himage] at hv
  have hr := congrArg ENNReal.toReal hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hr
  simpa only [F, LinearMap.det_toLin', Matrix.det_transpose, hstd, div_eq_mul_inv, one_mul] using hr

theorem fineHullSum_volume_zero_of_edge_card_lt (A : Fin 3 → Finset R3)
    (b : ∀ i, ↥(A i)) (hlin : LinearIndependent ℝ (coloredEdge b))
    (hcard : Fintype.card (ColoredEdgeIndex A b) < 3) :
    volume (∑ i, convexHull ℝ (A i : Set R3)) = 0 := by
  classical
  let S := Submodule.span ℝ (Set.range (coloredEdge b))
  have hproper : S ≠ ⊤ := by
    intro ht
    have hd := finrank_span_eq_card hlin
    change Module.finrank ℝ S = _ at hd
    rw [ht] at hd
    have : Fintype.card (ColoredEdgeIndex A b) = 3 := by simpa [R3] using hd.symm
    omega
  have hgen (i : Fin 3) : (fun a => a - (b i : R3)) '' (A i : Set R3) ⊆ S := by
    rintro x ⟨a, ha, rfl⟩
    change a - (b i : R3) ∈ S
    by_cases heq : a = (b i : R3)
    · rw [heq, sub_self]
      exact S.zero_mem
    · exact Submodule.subset_span ⟨⟨i, ⟨⟨a, ha⟩,
        fun he => heq (congrArg Subtype.val he)⟩⟩, rfl⟩
  have hPi (i : Fin 3) : centeredHull (A i) (b i) ⊆ S :=
    convexHull_min (hgen i) S.convex
  have hsum : (∑ i, centeredHull (A i) (b i)) ⊆ S := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum Finset.univ
      (fun i => centeredHull (A i) (b i)) x).mp hx
    exact S.sum_mem fun i hi => hPi i (hg hi)
  have hz := measure_mono_null hsum (Measure.addHaar_submodule volume S hproper)
  have hc := centeredHullSum_volume A (fun i => (b i : R3)) (fun _ => (1 : ℝ))
  simp only [one_smul] at hc
  exact hc.trans hz

theorem centeredHull_eq_grouped (A : Fin 3 → Finset R3) (b : ∀ i, ↥(A i))
    (e : Fin 3 ≃ ColoredEdgeIndex A b) (i : Fin 3) :
    centeredHull (A i) (b i) = convexHull ℝ
      (groupedSupport (fun j => coloredEdge b (e j)) (fun j => (e j).1) i : Set R3) := by
  classical
  unfold centeredHull
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a - (b i : R3) ∈ insert 0 ((Finset.univ.filter fun j => (e j).1 = i).image
      (fun j => coloredEdge b (e j)))
    by_cases heq : a = (b i : R3)
    · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mpr heq))
    · let q : ColoredEdgeIndex A b :=
        ⟨i, ⟨⟨a, ha⟩, fun he => heq (congrArg Subtype.val he)⟩⟩
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [e.apply_symm_apply]
      · rw [e.apply_symm_apply]
        rfl
  · intro hx
    change x ∈ insert 0 ((Finset.univ.filter fun j => (e j).1 = i).image
      (fun j => coloredEdge b (e j))) at hx
    rcases Finset.mem_insert.mp hx with hz | hx
    · subst x
      exact ⟨b i, (b i).property, sub_self _⟩
    · obtain ⟨j, hj, hx⟩ := Finset.mem_image.mp hx
      have hslot := (Finset.mem_filter.mp hj).2
      rcases he : e j with ⟨slot, a⟩
      rw [he] at hslot
      change slot = i at hslot
      subst slot
      refine ⟨a.val, a.val.property, ?_⟩
      rw [he] at hx
      exact hx

theorem edge_colour_card (A : Fin 3 → Finset R3) (b : ∀ i, ↥(A i))
    (e : Fin 3 ≃ ColoredEdgeIndex A b) (i : Fin 3) :
    ((Finset.univ : Finset (Fin 3)).filter fun j => (e j).1 = i).card = (A i).card - 1 := by
  classical
  let ψ : {a : ↥(A i) // a ≠ b i} → {j : Fin 3 // (e j).1 = i} := fun a =>
    ⟨e.symm ⟨i, a⟩, by rw [e.apply_symm_apply]⟩
  have hinj : Function.Injective ψ := by
    intro a d heq
    have hh := e.symm.injective (congrArg Subtype.val heq)
    exact eq_of_heq (Sigma.mk.inj hh).2
  have hsurj : Function.Surjective ψ := by
    intro j
    rcases he : e j.val with ⟨slot, a⟩
    have hslot : slot = i := by
      have hj := j.property
      rw [he] at hj
      exact hj
    subst slot
    refine ⟨a, Subtype.ext ?_⟩
    change e.symm ⟨i, a⟩ = j.val
    apply e.injective
    rw [e.apply_symm_apply, he]
  have hc := Fintype.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)
  have hcL : Fintype.card {a : ↥(A i) // a ≠ b i} = (A i).card - 1 := by
    simp [Fintype.card_subtype_compl]
  have hcR : Fintype.card {j : Fin 3 // (e j).1 = i} =
      ((Finset.univ : Finset (Fin 3)).filter fun j => (e j).1 = i).card := Fintype.card_subtype _
  exact hcR.symm.trans (hc.symm.trans hcL)

def threeEdgeOrder {κ : Type*} [Fintype κ] (hk : Fintype.card κ = 3) : Fin 3 ≃ κ :=
  Fintype.equivOfCardEq (by simpa using hk.symm)

/-- The determinant of all colored edges when there are three, and zero in
lower dimensions. The order is fixed by a finite equivalence. -/
def cellEdgeDeterminant (A : Fin 3 → Finset R3) (b : ∀ i, ↥(A i)) : ℝ := by
  classical
  exact if hk : Fintype.card (ColoredEdgeIndex A b) = 3 then
    (Matrix.of (fun j => coloredEdge b (threeEdgeOrder hk j))).det else 0

/-- Explicit unit-scale factorial volume of any independent-edge cell. -/
theorem fineHullSum_unitVolume (A : Fin 3 → Finset R3) (b : ∀ i, ↥(A i))
    (hlin : LinearIndependent ℝ (coloredEdge b)) :
    (volume (∑ i, convexHull ℝ (A i : Set R3))).toReal =
      |cellEdgeDeterminant A b| / ∏ i : Fin 3, (((A i).card - 1).factorial : ℝ) := by
  classical
  by_cases hk : Fintype.card (ColoredEdgeIndex A b) = 3
  · let e := threeEdgeOrder hk
    have hc := centeredHullSum_volume A (fun i => (b i : R3)) (fun _ => (1 : ℝ))
    simp only [one_smul] at hc
    have hgroups : (∑ i, centeredHull (A i) (b i)) =
        groupedCell (fun j => coloredEdge b (e j)) (fun j => (e j).1) :=
      Finset.sum_congr rfl fun i _ => centeredHull_eq_grouped A b e i
    have hdet : cellEdgeDeterminant A b = (Matrix.of (fun j => coloredEdge b (e j))).det := by
      simp [cellEdgeDeterminant, hk, e]
    rw [hc, hgroups, hdet]
    have hv := groupedCell_volume (fun j => coloredEdge b (e j)) (fun j => (e j).1)
    simpa only [edge_colour_card A b e] using hv
  · have hle : Fintype.card (ColoredEdgeIndex A b) ≤ 3 := by
      simpa [R3] using hlin.fintype_card_le_finrank
    have hlt : Fintype.card (ColoredEdgeIndex A b) < 3 := by omega
    rw [fineHullSum_volume_zero_of_edge_card_lt A b hlin hlt]
    simp only [cellEdgeDeterminant, dite_eq_right hk, abs_zero, zero_div, ENNReal.toReal_zero]

def chosenCellBases (A : Fin 3 → Finset R3) (hA : ∀ i, (A i).Nonempty) : ∀ i, ↥(A i) :=
  fun i => ⟨Classical.choose (hA i), Classical.choose_spec (hA i)⟩

def tupleEdgeDeterminant {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (C : CoherentTuple A h) : ℝ := by
  classical
  exact if hC : ∀ i, ((C.val i).val).Nonempty then
    cellEdgeDeterminant (fun i => (C.val i).val) (chosenCellBases _ hC) else 0

private theorem hullSum_eq_empty_of_not_nonempty (A : Fin 3 → Finset R3)
    (hA : ¬ ∀ i, (A i).Nonempty) : (∑ i, convexHull ℝ (A i : Set R3)) = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨g, hg, _⟩ := (Set.mem_finsetSum Finset.univ
    (fun i => convexHull ℝ (A i : Set R3)) x).mp hx
  apply hA
  intro i
  by_contra hAi
  have hAi' := Finset.not_nonempty_iff_eq_empty.mp hAi
  have hgi := hg (Finset.mem_univ i)
  simp [hAi'] at hgi

/-- Every fine coherent cell has the explicit determinant divided by the
product of its slot-dimension factorials. Lower-dimensional cells are null. -/
theorem fine_tuple_unitVolume {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (hfine : FineHeights A h) (C : CoherentTuple A h) :
    (volume (tupleCell C.val (fun _ => 1))).toReal = |tupleEdgeDeterminant C| /
      ∏ i : Fin 3, ((((C.val i).val).card - 1).factorial : ℝ) := by
  classical
  by_cases hC : ∀ i, ((C.val i).val).Nonempty
  · have hv := fineHullSum_unitVolume (fun i => (C.val i).val) (chosenCellBases _ hC)
      (hfine C (chosenCellBases _ hC))
    simpa only [tupleCell, one_smul, tupleEdgeDeterminant, dite_eq_left hC] using hv
  · have he : tupleCell C.val (fun _ => (1 : ℝ)) = ∅ := by
      simpa only [tupleCell, one_smul] using
        hullSum_eq_empty_of_not_nonempty (fun i => (C.val i).val) hC
    simp [he, tupleEdgeDeterminant, hC]

/-- The full coherent-subdivision volume formula with explicit factorial
determinant coefficients, valid after independent nonnegative scaling. -/
theorem coherent_volume_explicit_formula (A : Fin 3 → Finset R3) (h : Fin 3 → R3 → ℝ)
    (hfine : FineHeights A h) (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (volume (∑ i, r i • convexHull ℝ (A i : Set R3))).toReal =
      ∑ C : CoherentTuple A h,
        (|tupleEdgeDeterminant C| / ∏ i : Fin 3, ((((C.val i).val).card - 1).factorial : ℝ)) *
          ∏ i : Fin 3, r i ^ (((C.val i).val).card - 1) := by
  rw [coherent_volume_polynomial A h hfine r hr]
  apply Finset.sum_congr rfl
  intro C _
  rw [fine_tuple_unitVolume hfine C, mul_comm]

/-- Every finite triple admits an actual fine coherent subdivision with the
explicit factorial determinant volume formula at all nonnegative scales. -/
theorem exists_coherent_volume_explicit_formula (A : Fin 3 → Finset R3) :
    ∃ h : Fin 3 → R3 → ℝ, FineHeights A h ∧ ∀ r : Fin 3 → ℝ, (∀ i, 0 ≤ r i) →
      (volume (∑ i, r i • convexHull ℝ (A i : Set R3))).toReal =
        ∑ C : CoherentTuple A h,
          (|tupleEdgeDeterminant C| / ∏ i : Fin 3, ((((C.val i).val).card - 1).factorial : ℝ)) *
            ∏ i : Fin 3, r i ^ (((C.val i).val).card - 1) := by
  obtain ⟨h, hfine⟩ := exists_fineHeights A
  exact ⟨h, hfine, fun r hr => coherent_volume_explicit_formula A h hfine r hr⟩

end IntegrableSystems.Simplex.TetrahedronPolytopes
