module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.Subdivision
public import IntegrableSystems.Simplex.TetrahedronPolytopes.CellVolumes
public import Mathlib.Analysis.Convex.Measure

/-!
# Volumes of coherent subdivisions

The indexing type records actual lower support tuples. Its finiteness comes
from the powersets of the finite supports, not a supplied list of cells.
-/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

abbrev SupportChoices {ι : Type*} (A : ι → Finset R3) :=
  ∀ i, ↥((A i).powerset)

def normalTuple {ι : Type*} (A : ι → Finset R3) (h : ι → R3 → ℝ)
    (n : R3 →ₗ[ℝ] ℝ) : SupportChoices A := by
  classical
  intro i
  refine ⟨lowerSupport (A i) (h i) n, Finset.mem_powerset.mpr ?_⟩
  exact Finset.filter_subset _ _

abbrev CoherentTuple {ι : Type*} (A : ι → Finset R3) (h : ι → R3 → ℝ) :=
  {C : SupportChoices A // C ∈ Set.range (normalTuple A h)}

noncomputable instance coherentTupleFintype {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (h : ι → R3 → ℝ) : Fintype (CoherentTuple A h) := by
  classical
  infer_instance

def tupleNormal {ι : Type*} {A : ι → Finset R3} {h : ι → R3 → ℝ}
    (C : CoherentTuple A h) : R3 →ₗ[ℝ] ℝ := Classical.choose C.property

theorem tupleNormal_spec {ι : Type*} {A : ι → Finset R3} {h : ι → R3 → ℝ}
    (C : CoherentTuple A h) : normalTuple A h (tupleNormal C) = C.val :=
  Classical.choose_spec C.property

theorem tupleNormal_injective {ι : Type*} {A : ι → Finset R3} {h : ι → R3 → ℝ} :
    Function.Injective (tupleNormal (A := A) (h := h)) := by
  intro C D heq
  apply Subtype.ext
  rw [← tupleNormal_spec C, ← tupleNormal_spec D, heq]

def tupleCell {ι : Type*} [Fintype ι] {A : ι → Finset R3}
    (C : SupportChoices A) (r : ι → ℝ) : Set R3 :=
  ∑ i, r i • convexHull ℝ ((C i).val : Set R3)

def totalLift {ι : Type*} [Fintype ι] (A : ι → Finset R3)
    (h : ι → R3 → ℝ) (r : ι → ℝ) : Set (R3 × ℝ) :=
  ∑ i, r i • convexHull ℝ ((fun a => (a, h i a)) '' (A i : Set R3))

theorem lowerSupport_nonempty (A : Finset R3) (h : R3 → ℝ) (n : R3 →ₗ[ℝ] ℝ)
    (hA : A.Nonempty) : (lowerSupport A h n).Nonempty := by
  classical
  obtain ⟨p, hp, hm⟩ := A.exists_min_image (fun a => n a + h a) hA
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hm⟩⟩

theorem coherentTuple_support_spec {ι : Type*} {A : ι → Finset R3} {h : ι → R3 → ℝ}
    (C : CoherentTuple A h) (i : ι) :
    (C.val i).val = lowerSupport (A i) (h i) (tupleNormal C) :=
  (congrArg (fun D : SupportChoices A => (D i).val) (tupleNormal_spec C)).symm

def tupleBase {ι : Type*} {A : ι → Finset R3} {h : ι → R3 → ℝ}
    (hA : ∀ i, (A i).Nonempty) (C : CoherentTuple A h) (i : ι) : R3 :=
  Classical.choose (lowerSupport_nonempty (A i) (h i) (tupleNormal C) (hA i))

theorem tupleBase_mem {ι : Type*} {A : ι → Finset R3} {h : ι → R3 → ℝ}
    (hA : ∀ i, (A i).Nonempty) (C : CoherentTuple A h) (i : ι) :
    tupleBase hA C i ∈ lowerSupport (A i) (h i) (tupleNormal C) :=
  Classical.choose_spec (lowerSupport_nonempty (A i) (h i) (tupleNormal C) (hA i))

def tupleIntercept {ι : Type*} [Fintype ι] {A : ι → Finset R3} {h : ι → R3 → ℝ}
    (hA : ∀ i, (A i).Nonempty) (C : CoherentTuple A h) (r : ι → ℝ) : ℝ :=
  ∑ i, r i * (tupleNormal C (tupleBase hA C i) + h i (tupleBase hA C i))

/-- Every coherent tuple is the projection of its actual supporting face in
the scaled total lift, and its intercept is a supporting lower bound. -/
theorem tupleLift_supportingFace {ι : Type*} [Fintype ι]
    {A : ι → Finset R3} {h : ι → R3 → ℝ} (hA : ∀ i, (A i).Nonempty)
    (C : CoherentTuple A h) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∀ z ∈ totalLift A h r, tupleIntercept hA C r ≤ liftedFunctional (tupleNormal C) z) ∧
    Prod.fst '' (totalLift A h r ∩
      {z | liftedFunctional (tupleNormal C) z = tupleIntercept hA C r}) = tupleCell C.val r := by
  classical
  let n := tupleNormal C
  let p := tupleBase hA C
  let m (i : ι) := n (p i) + h i (p i)
  let L := liftedFunctional n
  let P (i : ι) := convexHull ℝ ((fun a => (a, h i a)) '' (A i : Set R3))
  have hp (i : ι) : p i ∈ A i ∧ ∀ a ∈ A i, m i ≤ n a + h i a :=
    Finset.mem_filter.mp (tupleBase_mem hA C i)
  have hbound (i : ι) : ∀ z ∈ P i, m i ≤ L z := by
    change P i ⊆ {z | m i ≤ L z}
    apply convexHull_min
    · rintro z ⟨a, ha, rfl⟩
      exact (hp i).2 a ha
    · exact Convex.affine_preimage L.toAffineMap (convex_Ici (m i))
  have hscaled : ∀ i ∈ (Finset.univ : Finset ι), ∀ z ∈ r i • P i, r i * m i ≤ L z := by
    rintro i _ z ⟨y, hy, rfl⟩
    simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hbound i y hy) (hr i)
  have hfaceP (i : ι) : (P i ∩ {z | L z = m i}).Nonempty :=
    ⟨(p i, h i (p i)), subset_convexHull ℝ _ ⟨p i, (hp i).1, rfl⟩, rfl⟩
  refine ⟨linearFunctional_sum_bound Finset.univ (fun i => r i • P i) L
    (fun i => r i * m i) hscaled, ?_⟩
  change Prod.fst '' ((∑ i, r i • P i) ∩ {z | L z = ∑ i, r i * m i}) = _
  rw [supportingFace_finset_sum Finset.univ (fun i => r i • P i) L (fun i => r i * m i) hscaled]
  have hscales : (∑ i, (r i • P i) ∩ {z | L z = r i * m i}) =
      ∑ i, r i • (P i ∩ {z | L z = m i}) :=
    Finset.sum_congr rfl fun i _ => supportingFace_smul_of_nonempty (P i) L (m i) (r i) (hfaceP i)
  rw [hscales]
  change (LinearMap.fst ℝ R3 ℝ) '' (∑ i, r i • (P i ∩ {z | L z = m i})) = _
  rw [Set.image_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Set.image_smul_comm (LinearMap.fst ℝ R3 ℝ) (r i) (P i ∩ {z | L z = m i}) (fun _ => rfl)]
  change r i • (Prod.fst '' (convexHull ℝ ((fun a => (a, h i a)) '' (A i : Set R3)) ∩
    {z | n z.1 + z.2 = m i})) = _
  rw [liftedHull_supportingFace (A i) (h i) n (m i) (hp i).2]
  rw [coherentTuple_support_spec C i, lowerSupport_eq_filter (A i) (h i) n (hp i).1 (hp i).2]

/-- Every proper affine level of a nonzero real functional has zero
three-dimensional Lebesgue measure. -/
theorem affineLevel_volume_zero (L : R3 →ₗ[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) :
    volume {x | L x = c} = 0 := by
  let H := ({c} : AffineSubspace ℝ ℝ).comap L.toAffineMap
  have hproper : H ≠ ⊤ := by
    intro ht
    have hall (x : R3) : L x = c := by
      have hx : x ∈ H := by rw [ht]; trivial
      exact hx
    have hc : c = 0 := by simpa using (hall 0).symm
    apply hL
    apply LinearMap.ext
    intro x
    change L x = 0
    rw [hall x, hc]
  exact Measure.addHaar_affineSubspace volume H hproper

/-- Two coherent cells can meet only where their affine lower-height
functions coincide. -/
theorem tupleCell_inter_subset_level {ι : Type*} [Fintype ι]
    {A : ι → Finset R3} {h : ι → R3 → ℝ} (hA : ∀ i, (A i).Nonempty)
    (C D : CoherentTuple A h) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    tupleCell C.val r ∩ tupleCell D.val r ⊆
      {x | (tupleNormal C - tupleNormal D) x =
        tupleIntercept hA C r - tupleIntercept hA D r} := by
  intro x hx
  obtain ⟨hxC, hxD⟩ := hx
  have hC := tupleLift_supportingFace hA C r hr
  have hD := tupleLift_supportingFace hA D r hr
  rw [← hC.2] at hxC
  rw [← hD.2] at hxD
  obtain ⟨z, ⟨hzK, hzL⟩, hzx⟩ := hxC
  obtain ⟨w, ⟨hwK, hwL⟩, hwx⟩ := hxD
  have hCbound := hC.1 w hwK
  have hDbound := hD.1 z hzK
  change tupleNormal C z.1 + z.2 = tupleIntercept hA C r at hzL
  change tupleNormal D w.1 + w.2 = tupleIntercept hA D r at hwL
  change tupleIntercept hA C r ≤ tupleNormal C w.1 + w.2 at hCbound
  change tupleIntercept hA D r ≤ tupleNormal D z.1 + z.2 at hDbound
  rw [hzx] at hzL hDbound
  rw [hwx] at hwL hCbound
  change tupleNormal C x - tupleNormal D x = tupleIntercept hA C r - tupleIntercept hA D r
  linarith

/-- Distinct coherent tuples give almost disjoint projected cells at every
independent nonnegative scaling. No fine-lifting hypothesis is needed. -/
theorem tupleCells_aedisjoint {ι : Type*} [Fintype ι]
    {A : ι → Finset R3} {h : ι → R3 → ℝ} (hA : ∀ i, (A i).Nonempty)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Pairwise (fun C D : CoherentTuple A h => AEDisjoint volume (tupleCell C.val r) (tupleCell D.val r)) := by
  intro C D hCD
  apply measure_mono_null (tupleCell_inter_subset_level hA C D r hr)
  apply affineLevel_volume_zero
  intro heq
  exact hCD (tupleNormal_injective (sub_eq_zero.mp heq))

theorem realHullSum_isCompact {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (r : ι → ℝ) :
    IsCompact (∑ i, r i • convexHull ℝ (A i : Set R3)) := by
  classical
  have hc (s : Finset ι) : IsCompact (∑ i ∈ s, r i • convexHull ℝ (A i : Set R3)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact isCompact_singleton
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (IsCompact.smul (r i) ((A i).finite_toSet.isCompact_convexHull ℝ)).add ih
  exact hc Finset.univ

theorem tupleCell_isCompact {ι : Type*} [Fintype ι] {A : ι → Finset R3}
    (C : SupportChoices A) (r : ι → ℝ) : IsCompact (tupleCell C r) :=
  realHullSum_isCompact (fun i => (C i).val) r

theorem tupleCell_convex {ι : Type*} [Fintype ι] {A : ι → Finset R3}
    (C : SupportChoices A) (r : ι → ℝ) : Convex ℝ (tupleCell C r) :=
  convex_sum (fun i => r i • convexHull ℝ ((C i).val : Set R3))
    (fun i _ => (convex_convexHull ℝ _).smul (r i))

theorem tupleCell_subset {ι : Type*} [Fintype ι] {A : ι → Finset R3}
    (C : SupportChoices A) (r : ι → ℝ) :
    tupleCell C r ⊆ ∑ i, r i • convexHull ℝ (A i : Set R3) := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum Finset.univ
    (fun i => r i • convexHull ℝ ((C i).val : Set R3)) x).mp hx
  apply (Set.mem_finsetSum Finset.univ (fun i => r i • convexHull ℝ (A i : Set R3)) _).mpr
  refine ⟨g, ?_, rfl⟩
  intro i hi
  obtain ⟨y, hy, heq⟩ := hg hi
  exact ⟨y, convexHull_mono (Finset.mem_powerset.mp (C i).property) hy, heq⟩

theorem coherentTuple_coverage {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (h : ι → R3 → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    interior (∑ i, r i • convexHull ℝ (A i : Set R3)) ⊆
      ⋃ C : CoherentTuple A h, tupleCell C.val r := by
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (coherent_interior_coverage A h r hr hx)
  exact Set.mem_iUnion.mpr ⟨⟨normalTuple A h n, ⟨n, rfl⟩⟩, hn⟩

/-- Genuine volume additivity over the finite family of all coherent cells.
Coverage and almost disjointness are proved, with arbitrary heights and
independent nonnegative scales; they are not hypotheses of this theorem. -/
theorem coherent_volume_additivity {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (h : ι → R3 → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    volume (∑ i, r i • convexHull ℝ (A i : Set R3)) =
      ∑ C : CoherentTuple A h, volume (tupleCell C.val r) := by
  classical
  by_cases hA : ∀ i, (A i).Nonempty
  · let S := ∑ i, r i • convexHull ℝ (A i : Set R3)
    let U := ⋃ C : CoherentTuple A h, tupleCell C.val r
    have hconvex : Convex ℝ S := convex_sum (fun i => r i • convexHull ℝ (A i : Set R3))
      (fun i _ => (convex_convexHull ℝ _).smul (r i))
    have hSU : volume S = volume U := by
      apply le_antisymm
      · rw [← measure_interior_of_null_frontier (hconvex.addHaar_frontier volume)]
        exact measure_mono (coherentTuple_coverage A h r hr)
      · exact measure_mono (Set.iUnion_subset fun C => tupleCell_subset C.val r)
    rw [hSU]
    exact (measure_iUnion₀ (tupleCells_aedisjoint hA r hr)
      (fun C => (tupleCell_convex C.val r).nullMeasurableSet volume)).trans (tsum_fintype _)
  · have hempty : (∑ i, r i • convexHull ℝ (A i : Set R3)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨g, hg, _⟩ := (Set.mem_finsetSum Finset.univ
        (fun i => r i • convexHull ℝ (A i : Set R3)) x).mp hx
      apply hA
      intro i
      by_contra hAi
      have hAi' := Finset.not_nonempty_iff_eq_empty.mp hAi
      have hgi := hg (Finset.mem_univ i)
      simp [hAi'] at hgi
    have hcells (C : CoherentTuple A h) : tupleCell C.val r = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => by
        have hmem := tupleCell_subset C.val r hx
        rw [hempty] at hmem
        exact hmem)
    simp only [hempty, hcells, measure_empty, Finset.sum_const_zero]

theorem coherent_volume_additivity_toReal {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (h : ι → R3 → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (volume (∑ i, r i • convexHull ℝ (A i : Set R3))).toReal =
      ∑ C : CoherentTuple A h, (volume (tupleCell C.val r)).toReal := by
  rw [coherent_volume_additivity A h r hr]
  exact ENNReal.toReal_sum fun C _ => (tupleCell_isCompact C.val r).measure_lt_top.ne

theorem basis_sumExtend_inl {κ : Type*} {v : κ → R3} (hv : LinearIndependent ℝ v) (j : κ) :
    (Module.Basis.sumExtend hv) (Sum.inl j) = v j := by
  simp [Module.Basis.sumExtend]
  rfl

/-- Independent edge vectors can be scaled separately by a linear map whose
determinant is the product of their scale factors. Complement directions
are fixed. The factors may vanish. -/
theorem independent_scaling_map {κ : Type*} [Fintype κ] {v : κ → R3}
    (hv : LinearIndependent ℝ v) (w : κ → ℝ) :
    ∃ F : R3 →ₗ[ℝ] R3, (∀ j, F (v j) = w j • v j) ∧ LinearMap.det F = ∏ j, w j := by
  classical
  let τ := Module.Basis.sumExtendIndex hv
  let b := Module.Basis.sumExtend hv
  have : Finite (κ ⊕ τ) := Module.Finite.finite_basis b
  have : Finite τ := Finite.of_injective (Sum.inr : τ → κ ⊕ τ) Sum.inr_injective
  let _ : Fintype τ := Fintype.ofFinite τ
  let a : κ ⊕ τ → ℝ := Sum.elim w (fun _ => 1)
  let F := b.constr ℝ (fun i => a i • b i)
  refine ⟨F, ?_, ?_⟩
  · intro j
    rw [← basis_sumExtend_inl hv j]
    exact b.constr_basis ℝ (fun i => a i • b i) (Sum.inl j)
  · have hmat : LinearMap.toMatrix b b F = Matrix.diagonal a := by
      ext i j
      simp [LinearMap.toMatrix_apply, F, Matrix.diagonal, Finsupp.single_apply, eq_comm]
      split_ifs with hij
      · exact congrArg a hij
      · rfl
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [a]

def centeredHull (A : Finset R3) (b : R3) : Set R3 :=
  convexHull ℝ ((fun a => a - b) '' (A : Set R3))

theorem hull_center_decomposition (A : Finset R3) (b : R3) :
    convexHull ℝ (A : Set R3) = {b} + centeredHull A b := by
  have hset : ({b} : Set R3) + (fun a => a - b) '' (A : Set R3) = A := by
    rw [Set.singleton_add, Set.image_image]
    calc
      _ = id '' (A : Set R3) := Set.image_congr (fun a _ => by dsimp; abel)
      _ = A := Set.image_id _
  calc
    convexHull ℝ (A : Set R3) =
        convexHull ℝ (({b} : Set R3) + (fun a => a - b) '' (A : Set R3)) :=
      congrArg (convexHull ℝ) hset.symm
    _ = {b} + centeredHull A b := by rw [convexHull_add, convexHull_singleton]; rfl

theorem centeredHullSum_volume {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (b : ι → R3) (r : ι → ℝ) :
    volume (∑ i, r i • convexHull ℝ (A i : Set R3)) =
      volume (∑ i, r i • centeredHull (A i) (b i)) := by
  have hsum : (∑ i, r i • convexHull ℝ (A i : Set R3)) =
      {∑ i, r i • b i} + ∑ i, r i • centeredHull (A i) (b i) := by
    calc
      _ = ∑ i, ({r i • b i} + r i • centeredHull (A i) (b i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hull_center_decomposition (A i) (b i), smul_add, Set.smul_set_singleton]
      _ = (∑ i, ({r i • b i} : Set R3)) + ∑ i, r i • centeredHull (A i) (b i) :=
        Finset.sum_add_distrib
      _ = _ := by rw [Set.finsetSum_singleton]
  rw [hsum, Set.singleton_add, Set.image_add_left]
  simp

abbrev ColoredEdgeIndex {ι : Type*} (A : ι → Finset R3) (b : ∀ i, ↥(A i)) :=
  Σ i, {a : ↥(A i) // a ≠ b i}

def coloredEdge {ι : Type*} {A : ι → Finset R3} (b : ∀ i, ↥(A i))
    (e : ColoredEdgeIndex A b) : R3 := (e.2.val : R3) - (b e.1 : R3)

/-- Fine-cell homogeneity follows from an actual linear map on independent
colored edges. Unit-scale cell volume remains a geometric coefficient. -/
theorem fineHullSum_scaled_volume {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (b : ∀ i, ↥(A i))
    (hlin : LinearIndependent ℝ (coloredEdge b)) (r : ι → ℝ) :
    (volume (∑ i, r i • convexHull ℝ (A i : Set R3))).toReal =
      (∏ i, |r i| ^ ((A i).card - 1)) *
        (volume (∑ i, convexHull ℝ (A i : Set R3))).toReal := by
  classical
  obtain ⟨F, hF, hdet⟩ := independent_scaling_map hlin (fun e => r e.1)
  have hgen (i : ι) (a : R3) (ha : a ∈ A i) :
      F (a - (b i : R3)) = r i • (a - (b i : R3)) := by
    by_cases heq : a = (b i : R3)
    · subst a
      simp
    · exact hF ⟨i, ⟨⟨a, ha⟩, fun he => heq (congrArg Subtype.val he)⟩⟩
  have hcenter (i : ι) : F '' centeredHull (A i) (b i) = r i • centeredHull (A i) (b i) := by
    have himg : F '' ((fun a => a - (b i : R3)) '' (A i : Set R3)) =
        r i • ((fun a => a - (b i : R3)) '' (A i : Set R3)) := by
      change F '' ((fun a => a - (b i : R3)) '' (A i : Set R3)) =
        (fun y => r i • y) '' ((fun a => a - (b i : R3)) '' (A i : Set R3))
      simp only [Set.image_image]
      exact Set.image_congr fun a ha => hgen i a ha
    change F '' convexHull ℝ _ = _
    rw [F.image_convexHull, himg, convexHull_smul]
    rfl
  have hsum : F '' (∑ i, centeredHull (A i) (b i)) =
      ∑ i, r i • centeredHull (A i) (b i) := by
    rw [Set.image_finsetSum]
    exact Finset.sum_congr rfl fun i _ => hcenter i
  have hv := Measure.addHaar_image_linearMap volume F (∑ i, centeredHull (A i) (b i))
  rw [hsum, hdet] at hv
  have hvReal := congrArg ENNReal.toReal hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hvReal
  have hcard (i : ι) : Fintype.card {a : ↥(A i) // a ≠ b i} = (A i).card - 1 := by
    simp [Fintype.card_subtype_compl]
  have hprod : |∏ e : ColoredEdgeIndex A b, r e.1| = ∏ i, |r i| ^ ((A i).card - 1) := by
    rw [Finset.abs_prod, Fintype.prod_sigma]
    simp [hcard]
  have hunit := centeredHullSum_volume A (fun i => (b i : R3)) (fun _ => (1 : ℝ))
  simp only [one_smul] at hunit
  rw [centeredHullSum_volume A (fun i => (b i : R3)) r, hunit]
  simpa only [hprod] using hvReal

theorem fineHullSum_scaled_volume_all {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (hlin : ∀ b : ∀ i, ↥(A i), LinearIndependent ℝ (coloredEdge b))
    (r : ι → ℝ) :
    (volume (∑ i, r i • convexHull ℝ (A i : Set R3))).toReal =
      (∏ i, |r i| ^ ((A i).card - 1)) *
        (volume (∑ i, convexHull ℝ (A i : Set R3))).toReal := by
  classical
  by_cases hA : ∀ i, (A i).Nonempty
  · choose p hp using hA
    let b : ∀ i, ↥(A i) := fun i => ⟨p i, hp i⟩
    exact fineHullSum_scaled_volume A b (hlin b) r
  · have hempty (s : ι → ℝ) : (∑ i, s i • convexHull ℝ (A i : Set R3)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨g, hg, _⟩ := (Set.mem_finsetSum Finset.univ
        (fun i => s i • convexHull ℝ (A i : Set R3)) x).mp hx
      apply hA
      intro i
      by_contra hAi
      have hAi' := Finset.not_nonempty_iff_eq_empty.mp hAi
      have hgi := hg (Finset.mem_univ i)
      simp [hAi'] at hgi
    have hone : (∑ i, convexHull ℝ (A i : Set R3)) = ∅ := by
      simpa only [one_smul] using hempty (fun _ => 1)
    simp only [hempty r, hone, measure_empty, ENNReal.toReal_zero, mul_zero]

/-- Every coherent tuple has independent within-slot edges. This is a
geometric condition on the heights, with no volume or subdivision axioms. -/
def FineHeights {ι : Type*} (A : ι → Finset R3) (h : ι → R3 → ℝ) : Prop :=
  ∀ C : CoherentTuple A h, ∀ b : ∀ i, ↥((C.val i).val), LinearIndependent ℝ (coloredEdge b)

/-- The volume polynomial of a fine coherent subdivision, with coefficients
given by actual unit-scale cell volumes. -/
theorem coherent_volume_polynomial {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (h : ι → R3 → ℝ) (hfine : FineHeights A h)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (volume (∑ i, r i • convexHull ℝ (A i : Set R3))).toReal =
      ∑ C : CoherentTuple A h, (∏ i, r i ^ (((C.val i).val).card - 1)) *
        (volume (tupleCell C.val (fun _ => 1))).toReal := by
  rw [coherent_volume_additivity_toReal A h r hr]
  apply Finset.sum_congr rfl
  intro C _
  have habs : ∀ i, |r i| = r i := fun i => abs_of_nonneg (hr i)
  simpa only [tupleCell, one_smul, habs] using
    fineHullSum_scaled_volume_all (fun i => (C.val i).val) (hfine C) r

namespace FineHeights

theorem mixed_card_eq_two {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (hfine : FineHeights A h) (C : CoherentTuple A h)
    (hpos : ∀ i, 2 ≤ ((C.val i).val).card) : ∀ i, ((C.val i).val).card = 2 := by
  classical
  have hnonempty (i : Fin 3) : ((C.val i).val).Nonempty :=
    Finset.card_pos.mp (by have := hpos i; omega)
  choose p hp using hnonempty
  let b : ∀ i, ↥((C.val i).val) := fun i => ⟨p i, hp i⟩
  have hc := (hfine C b).fintype_card_le_finrank
  have hcard (i : Fin 3) :
      Fintype.card {a : ↥((C.val i).val) // a ≠ b i} = ((C.val i).val).card - 1 := by
    simp [Fintype.card_subtype_compl]
  have hsum : (∑ i, (((C.val i).val).card - 1)) ≤ 3 := by
    simpa [ColoredEdgeIndex, Fintype.card_sigma, hcard, R3] using hc
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have heval : (((C.val 0).val).card - 1) + (((C.val 1).val).card - 1) +
      (((C.val 2).val).card - 1) ≤ 3 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using hsum
  have hc0 : ((C.val 0).val).card = 2 := by omega
  have hc1 : ((C.val 1).val).card = 2 := by omega
  have hc2 : ((C.val 2).val).card = 2 := by omega
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

end FineHeights

def polarization3 (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  f ![1, 1, 1] - f ![1, 1, 0] - f ![1, 0, 1] - f ![0, 1, 1] +
    f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1] - f ![0, 0, 0]

theorem polarization3_sum {κ : Type*} [Fintype κ] (f : κ → (Fin 3 → ℝ) → ℝ) :
    polarization3 (fun r => ∑ k, f k r) = ∑ k, polarization3 (f k) := by
  simp only [polarization3, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem polarization3_monomial (d : Fin 3 → ℕ) (c : ℝ) :
    polarization3 (fun r => (∏ i, r i ^ d i) * c) =
      if ∀ i, d i ≠ 0 then c else 0 := by
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0 <;>
    simp [polarization3, Fin.prod_univ_succ, Fin.forall_fin_succ, h0, h1, h2]

def scaledHullVolume (A : Fin 3 → Finset R3) (r : Fin 3 → ℝ) : ℝ :=
  (volume (∑ i, r i • convexHull ℝ (A i : Set R3))).toReal

def mixedCellSum (A : Fin 3 → Finset R3) (h : Fin 3 → R3 → ℝ) : ℝ :=
  ∑ C : CoherentTuple A h,
    if ∀ i, ((C.val i).val).card = 2 then (volume (tupleCell C.val (fun _ => 1))).toReal else 0

/-- Polarization extracts precisely the unit-scale volumes of fully mixed
coherent cells from the genuine volume polynomial. -/
theorem polarization3_eq_mixedCellSum (A : Fin 3 → Finset R3) (h : Fin 3 → R3 → ℝ)
    (hfine : FineHeights A h) : polarization3 (scaledHullVolume A) = mixedCellSum A h := by
  classical
  have hpoly : polarization3 (scaledHullVolume A) = polarization3 (fun r =>
      ∑ C : CoherentTuple A h, (∏ i, r i ^ (((C.val i).val).card - 1)) *
        (volume (tupleCell C.val (fun _ => 1))).toReal) := by
    simp [polarization3, scaledHullVolume, coherent_volume_polynomial A h hfine,
      Fin.forall_fin_succ]
  rw [hpoly, polarization3_sum]
  unfold mixedCellSum
  apply Finset.sum_congr rfl
  intro C _
  rw [polarization3_monomial]
  have hmixed : (∀ i, ((C.val i).val).card - 1 ≠ 0) ↔
      ∀ i, ((C.val i).val).card = 2 := by
    constructor
    · intro hpos
      apply hfine.mixed_card_eq_two C
      intro i
      have := hpos i
      omega
    · intro hm i
      rw [hm i]
      decide
  simp only [hmixed]

def realSupportTriple (A B C : Finset Z3) : Fin 3 → Finset R3 := by
  classical
  exact ![A.image embed, B.image embed, C.image embed]

/-- The semantic lattice mixed volume is the sum of the actual volumes of
fully mixed coherent cells for any fine height assignment. -/
theorem MV_eq_coherent_mixed_cells (A B C : Finset Z3) (h : Fin 3 → R3 → ℝ)
    (hfine : FineHeights (realSupportTriple A B C) h) :
    MV A B C = mixedCellSum (realSupportTriple A B C) h := by
  classical
  rw [← polarization3_eq_mixedCellSum (realSupportTriple A B C) h hfine]
  by_cases hA : A = ∅
  · subst A
    simp [MV, polarization3, scaledHullVolume, realSupportTriple, Fin.sum_univ_succ]
  by_cases hB : B = ∅
  · subst B
    simp [MV, polarization3, scaledHullVolume, realSupportTriple, Fin.sum_univ_succ]
  by_cases hC : C = ∅
  · subst C
    simp [MV, polarization3, scaledHullVolume, realSupportTriple, Fin.sum_univ_succ]
  have hhA : (hull A).Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun heq => hA ((hull_eq_empty_iff A).mp heq))
  have hhB : (hull B).Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun heq => hB ((hull_eq_empty_iff B).mp heq))
  have hhC : (hull C).Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun heq => hC ((hull_eq_empty_iff C).mp heq))
  have hsupp (i : Fin 3) : convexHull ℝ (realSupportTriple A B C i : Set R3) =
      ![hull A, hull B, hull C] i := by
    fin_cases i <;> simp [realSupportTriple, hull]
  have hzero : volume (0 : Set R3) = 0 := by
    change volume ({0} : Set R3) = 0
    simp
  simp [MV, hA, hB, hC, polarization3, scaledHullVolume, hsupp, Fin.sum_univ_succ,
    Set.zero_smul_set hhA, Set.zero_smul_set hhB, Set.zero_smul_set hhC,
    supportVolume, hull_add, add_assoc, hzero]

end IntegrableSystems.Simplex.TetrahedronPolytopes
