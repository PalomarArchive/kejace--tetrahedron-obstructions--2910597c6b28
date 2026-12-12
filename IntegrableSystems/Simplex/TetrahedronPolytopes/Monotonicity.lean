module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.GenericLifting
public import IntegrableSystems.Simplex.TetrahedronPolytopes.Subdivision
public import IntegrableSystems.Simplex.TetrahedronPolytopes.FineGeneric
public import IntegrableSystems.Simplex.TetrahedronPolytopes.MixedVolumePositivity
public import IntegrableSystems.Simplex.TetrahedronPolytopes.MixedCellVolume

/-! Strict mixed-cell preservation under perturbations of finite height data. -/

@[expose] public section

noncomputable section
open scoped BigOperators Pointwise
open MeasureTheory
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

abbrev RealHeights := Fin 3 → R3 → ℝ

/-- The three segment directions of a full mixed cell form an invertible matrix. -/
structure MixedCellGeometry where
  first : Fin 3 → R3
  last : Fin 3 → R3
  nondegenerate : (Matrix.of (fun i => last i - first i)).det ≠ 0

namespace MixedCellGeometry

def edgeMap (c : MixedCellGeometry) : R3 →ₗ[ℝ] R3 :=
  Matrix.toLin' (Matrix.of (fun i => c.last i - c.first i))

def edgeEquiv (c : MixedCellGeometry) : R3 ≃ₗ[ℝ] R3 :=
  c.edgeMap.equivOfDetNeZero (by
    simpa only [edgeMap, LinearMap.det_toLin'] using c.nondegenerate)

def normalVector (c : MixedCellGeometry) (h : RealHeights) : R3 :=
  c.edgeEquiv.symm (fun i => h i (c.first i) - h i (c.last i))

private theorem height_eval_continuous (i : Fin 3) (p : R3) :
    Continuous (fun h : RealHeights => h i p) :=
  (continuous_apply p).comp (continuous_apply i)

theorem normalVector_continuous (c : MixedCellGeometry) :
    Continuous (fun h : RealHeights => c.normalVector h) := by
  exact c.edgeEquiv.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_pi (fun i => (height_eval_continuous i (c.first i)).sub
      (height_eval_continuous i (c.last i))))

def normalForm (n : R3) : R3 →ₗ[ℝ] ℝ where
  toFun p := ∑ j : Fin 3, p j * n j
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a p := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

def normal (c : MixedCellGeometry) (h : RealHeights) : R3 →ₗ[ℝ] ℝ :=
  normalForm (c.normalVector h)

theorem edge_normal_equation (c : MixedCellGeometry) (h : RealHeights) (i : Fin 3) :
    c.normal h (c.last i - c.first i) = h i (c.first i) - h i (c.last i) := by
  exact congrFun (c.edgeEquiv.apply_symm_apply
    (fun i => h i (c.first i) - h i (c.last i))) i

theorem first_ne_last (c : MixedCellGeometry) (i : Fin 3) : c.first i ≠ c.last i := by
  intro h
  apply c.nondegenerate
  exact Matrix.det_eq_zero_of_row_eq_zero i (by intro j; simp [h])

theorem normal_eval_continuous (c : MixedCellGeometry) (p : R3) :
    Continuous (fun h : RealHeights => c.normal h p) := by
  change Continuous (fun h : RealHeights => ∑ j : Fin 3, p j * c.normalVector h j)
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul
    ((continuous_apply j).comp c.normalVector_continuous))

def level (c : MixedCellGeometry) (h : RealHeights) (i : Fin 3) : ℝ :=
  c.normal h (c.first i) + h i (c.first i)

theorem level_continuous (c : MixedCellGeometry) (i : Fin 3) :
    Continuous (fun h : RealHeights => c.level h i) :=
  (c.normal_eval_continuous (c.first i)).add (height_eval_continuous i (c.first i))

theorem last_level (c : MixedCellGeometry) (h : RealHeights) (i : Fin 3) :
    c.normal h (c.last i) + h i (c.last i) = c.level h i := by
  have he := c.edge_normal_equation h i
  rw [map_sub] at he
  dsimp [level]
  linarith

/-- All nonendpoint vertices remain strictly above the canonical mixed-cell plane. -/
def preservationRegion (c : MixedCellGeometry) (A : Fin 3 → Finset R3) : Set RealHeights :=
  {h | ∀ i, ∀ p : A i, (p : R3) ≠ c.first i → (p : R3) ≠ c.last i →
    c.level h i < c.normal h p + h i p}

theorem preservationRegion_isOpen (c : MixedCellGeometry) (A : Fin 3 → Finset R3) :
    IsOpen (c.preservationRegion A) := by
  classical
  simp only [preservationRegion, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro p
  apply isOpen_iInter_of_finite
  intro _hfirst
  apply isOpen_iInter_of_finite
  intro _hlast
  exact isOpen_lt (c.level_continuous i)
    ((c.normal_eval_continuous p).add (height_eval_continuous i p))

private theorem normalForm_coordinates (n : R3 →ₗ[ℝ] ℝ) :
    normalForm (fun j => n (Pi.single j 1)) = n := by
  apply (Pi.basisFun ℝ (Fin 3)).ext
  intro j
  simp [normalForm, Pi.single_apply]

/-- The canonical normal recovers every normal equating the endpoint levels. -/
theorem normal_eq_of_endpoint_levels (c : MixedCellGeometry) (h : RealHeights)
    (n : R3 →ₗ[ℝ] ℝ)
    (heq : ∀ i, n (c.last i) + h i (c.last i) = n (c.first i) + h i (c.first i)) :
    c.normal h = n := by
  let coeff : R3 := fun j => n (Pi.single j 1)
  have hn : normalForm coeff = n := normalForm_coordinates n
  have he : c.edgeEquiv coeff = (fun i => h i (c.first i) - h i (c.last i)) := by
    ext i
    change normalForm coeff (c.last i - c.first i) = _
    rw [hn, map_sub]
    linarith [heq i]
  have hvec : c.normalVector h = coeff := by
    change c.edgeEquiv.symm (fun i => h i (c.first i) - h i (c.last i)) = coeff
    rw [← he, c.edgeEquiv.symm_apply_apply]
  change normalForm (c.normalVector h) = n
  rw [hvec, hn]

/-- Any strict lower-cell certificate belongs to its open preservation region. -/
theorem mem_preservationRegion_of_strict (c : MixedCellGeometry) (A : Fin 3 → Finset R3)
    (h : RealHeights) (n : R3 →ₗ[ℝ] ℝ)
    (heq : ∀ i, n (c.last i) + h i (c.last i) = n (c.first i) + h i (c.first i))
    (hstrict : ∀ i, ∀ p : A i, (p : R3) ≠ c.first i → (p : R3) ≠ c.last i →
      n (c.first i) + h i (c.first i) < n p + h i p) :
    h ∈ c.preservationRegion A := by
  have hn := c.normal_eq_of_endpoint_levels h n heq
  intro i p hp hq
  simpa only [level, hn] using hstrict i p hp hq

/-- Every height assignment in the preservation region has precisely the same endpoint supports. -/
theorem lowerSupport_eq_pair_of_mem (c : MixedCellGeometry) (A : Fin 3 → Finset R3)
    (hmem : ∀ i, c.first i ∈ A i ∧ c.last i ∈ A i) {h : RealHeights}
    (hreg : h ∈ c.preservationRegion A) (i : Fin 3) :
    lowerSupport (A i) (h i) (c.normal h) = {c.first i, c.last i} := by
  classical
  have hmin : ∀ p ∈ A i, c.level h i ≤ c.normal h p + h i p := by
    intro p hp
    by_cases hf : p = c.first i
    · subst p
      exact le_rfl
    by_cases hl : p = c.last i
    · subst p
      rw [c.last_level]
    exact (hreg i ⟨p, hp⟩ hf hl).le
  rw [lowerSupport_eq_filter (A i) (h i) (c.normal h) (hmem i).1 hmin]
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, heq⟩
    by_cases hf : p = c.first i
    · exact Or.inl hf
    by_cases hl : p = c.last i
    · exact Or.inr hl
    exact False.elim ((ne_of_lt (hreg i ⟨p, hp⟩ hf hl)) heq.symm)
  · rintro (rfl | rfl)
    · exact ⟨(hmem i).1, rfl⟩
    · exact ⟨(hmem i).2, c.last_level h i⟩

/-- Only endpoint heights determine the canonical normal. -/
theorem normal_congr_endpoints (c : MixedCellGeometry) {h g : RealHeights}
    (hfirst : ∀ i, h i (c.first i) = g i (c.first i))
    (hlast : ∀ i, h i (c.last i) = g i (c.last i)) : c.normal h = c.normal g := by
  exact congrArg (fun t : R3 => normalForm (c.edgeEquiv.symm t))
    (funext fun i => by rw [hfirst i, hlast i])

/-- A known exact mixed lower face supplies a strict preservation certificate. -/
theorem mem_preservationRegion_of_lowerSupport (c : MixedCellGeometry)
    (A : Fin 3 → Finset R3) (h : RealHeights) (n : R3 →ₗ[ℝ] ℝ)
    (hface : ∀ i, lowerSupport (A i) (h i) n = {c.first i, c.last i}) :
    h ∈ c.preservationRegion A := by
  classical
  have hf (i : Fin 3) : c.first i ∈ lowerSupport (A i) (h i) n := by rw [hface]; simp
  have hl (i : Fin 3) : c.last i ∈ lowerSupport (A i) (h i) n := by rw [hface]; simp
  have hfmin (i : Fin 3) := Finset.mem_filter.mp (hf i)
  have hlmin (i : Fin 3) := Finset.mem_filter.mp (hl i)
  apply c.mem_preservationRegion_of_strict A h n
  · intro i
    exact le_antisymm ((hlmin i).2 _ (hfmin i).1) ((hfmin i).2 _ (hlmin i).1)
  · intro i p hp hq
    apply lt_of_le_of_ne ((hfmin i).2 p p.property)
    intro heq
    have hm : (p : R3) ∈ lowerSupport (A i) (h i) n := by
      apply Finset.mem_filter.mpr
      exact ⟨p.property, fun a ha => heq ▸ (hfmin i).2 a ha⟩
    rw [hface] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, hp, hq, or_self] at hm

end MixedCellGeometry
/-- Extend heights beyond an old support, above every one of finitely many retained planes. -/
def raisedHeights {K : Type*} [Fintype K] (A : Fin 3 → Finset R3)
    (cells : K → MixedCellGeometry) (h : RealHeights) : RealHeights := by
  classical
  exact fun i p => if p ∈ A i then h i p else
    1 + ∑ k, |(cells k).level h i - (cells k).normal h p|

/-- Raising new point heights retains all specified strict old mixed cells. -/
theorem raisedHeights_mem_preservationRegion {K : Type*} [Fintype K]
    (A B : Fin 3 → Finset R3) (cells : K → MixedCellGeometry) (h : RealHeights)
    (hmem : ∀ k i, (cells k).first i ∈ A i ∧ (cells k).last i ∈ A i)
    (hreg : ∀ k, h ∈ (cells k).preservationRegion A) :
    ∀ k, raisedHeights A cells h ∈ (cells k).preservationRegion B := by
  classical
  let g := raisedHeights A cells h
  have hfirst (k : K) (i : Fin 3) : g i ((cells k).first i) = h i ((cells k).first i) := by
    simp [g, raisedHeights, (hmem k i).1]
  have hlast (k : K) (i : Fin 3) : g i ((cells k).last i) = h i ((cells k).last i) := by
    simp [g, raisedHeights, (hmem k i).2]
  have hn (k : K) : (cells k).normal g = (cells k).normal h :=
    (cells k).normal_congr_endpoints (hfirst k) (hlast k)
  have hm (k : K) (i : Fin 3) : (cells k).level g i = (cells k).level h i := by
    simp only [MixedCellGeometry.level, hn, hfirst]
  intro k i p hp hq
  change (cells k).level g i < (cells k).normal g p + g i p
  rw [hm, hn]
  by_cases ha : (p : R3) ∈ A i
  · simpa only [g, raisedHeights, ha, ite_true] using hreg k i ⟨p, ha⟩ hp hq
  · have habs := Finset.single_le_sum
      (s := (Finset.univ : Finset K))
      (fun j _ => abs_nonneg ((cells j).level h i - (cells j).normal h p))
      (Finset.mem_univ k)
    have hle := le_abs_self ((cells k).level h i - (cells k).normal h p)
    simp only [g, raisedHeights, ha, ite_false]
    linarith

/-- A finite family of strict mixed cells can be retained in a fine lift of any
new support containing all its endpoints. The new support may add arbitrary points. -/
theorem exists_fineHeights_preserving_mixed_cells {K : Type*} [Fintype K]
    (A B : Fin 3 → Finset R3) (cells : K → MixedCellGeometry) (h : RealHeights)
    (hmemA : ∀ k i, (cells k).first i ∈ A i ∧ (cells k).last i ∈ A i)
    (hmemB : ∀ k i, (cells k).first i ∈ B i ∧ (cells k).last i ∈ B i)
    (hreg : ∀ k, h ∈ (cells k).preservationRegion A) :
    ∃ g : RealHeights, FineHeights B g ∧
      ∀ k i, lowerSupport (B i) (g i) ((cells k).normal g) =
        {(cells k).first i, (cells k).last i} := by
  let U : Set RealHeights := ⋂ k, (cells k).preservationRegion B
  have hU : IsOpen U := isOpen_iInter_of_finite (fun k => (cells k).preservationRegion_isOpen B)
  have hne : U.Nonempty := ⟨raisedHeights A cells h,
    Set.mem_iInter.mpr (raisedHeights_mem_preservationRegion A B cells h hmemA hreg)⟩
  obtain ⟨g, hg, hfine⟩ := exists_fineHeights_mem_open B hU hne
  refine ⟨g, hfine, ?_⟩
  intro k i
  exact (cells k).lowerSupport_eq_pair_of_mem B (hmemB k) (Set.mem_iInter.mp hg k) i

/-- Every finite family of distinct strict full mixed cells contributes its
actual determinant weight to the semantic mixed-volume lower bound. -/
theorem MV_lower_bound_of_strict_mixed_cells {K : Type*} [Fintype K]
    (A B C : Finset Z3) (cells : K → MixedCellGeometry) (h : RealHeights)
    (hmem : ∀ k i, (cells k).first i ∈ realSupportTriple A B C i ∧
      (cells k).last i ∈ realSupportTriple A B C i)
    (hreg : ∀ k, h ∈ (cells k).preservationRegion (realSupportTriple A B C))
    (hinj : Function.Injective
      (fun k => fun i => ({(cells k).first i, (cells k).last i} : Finset R3))) :
    (∑ k, |(Matrix.of (fun i => (cells k).last i - (cells k).first i)).det|) ≤ MV A B C := by
  classical
  let S := realSupportTriple A B C
  obtain ⟨g, hfine, hface⟩ := exists_fineHeights_preserving_mixed_cells S S cells h hmem hmem hreg
  let imageCell (k : K) : CoherentTuple S g :=
    ⟨normalTuple S g ((cells k).normal g), ⟨(cells k).normal g, rfl⟩⟩
  have hpair (k : K) (i : Fin 3) :
      ((imageCell k).val i).val = {(cells k).first i, (cells k).last i} := hface k i
  have hcard (k : K) : ∀ i, (((imageCell k).val i).val).card = 2 := by
    intro i
    rw [hpair]
    simp [(cells k).first_ne_last i]
  have hcellinj : Function.Injective imageCell := by
    intro k l heq
    apply hinj
    funext i
    calc
      {(cells k).first i, (cells k).last i} = ((imageCell k).val i).val := (hpair k i).symm
      _ = ((imageCell l).val i).val := congrArg (fun D : CoherentTuple S g => (D.val i).val) heq
      _ = {(cells l).first i, (cells l).last i} := hpair l i
  rw [MV_eq_coherent_mixed_cells A B C g hfine]
  unfold mixedCellSum
  apply Finset.sum_le_sum_of_injOn imageCell hcellinj.injOn (Finset.subset_univ _)
  · intro k _
    rw [ite_eq_left (hcard k), mixed_cell_volume_eq_abs_det
      (imageCell k) (cells k).first (cells k).last (hpair k)]
  · intro D _ _
    split_ifs <;> positivity

private def mixedGeometry {S : Fin 3 → Finset R3} {h : RealHeights}
    (hfine : FineHeights S h) (D : MixedTuple S h) : MixedCellGeometry where
  first := mixedFirst D
  last := mixedLast D
  nondegenerate := mixedDeterminant_ne_zero hfine D

/-- Support inclusion preserves every old fully mixed cell after a suitable fine lifting. -/
theorem MV_support_mono {A B C A' B' C' : Finset Z3}
    (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') : MV A B C ≤ MV A' B' C' := by
  classical
  let S := realSupportTriple A B C
  let T := realSupportTriple A' B' C'
  obtain ⟨h, hfine⟩ := exists_fineHeights S
  let K := MixedTuple S h
  let cells : K → MixedCellGeometry := mixedGeometry hfine
  have hST : ∀ i, S i ⊆ T i := by
    intro i
    fin_cases i
    · exact Finset.image_subset_image hA
    · exact Finset.image_subset_image hB
    · exact Finset.image_subset_image hC
  have hmemS (D : K) (i : Fin 3) :
      (cells D).first i ∈ S i ∧ (cells D).last i ∈ S i := by
    have hsub := Finset.mem_powerset.mp (D.val.val i).property
    refine ⟨hsub ?_, hsub ?_⟩
    · rw [(mixedEndpoints_spec D i).2]
      exact Finset.mem_insert_self _ _
    · rw [(mixedEndpoints_spec D i).2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hmemT (D : K) (i : Fin 3) :
      (cells D).first i ∈ T i ∧ (cells D).last i ∈ T i :=
    ⟨hST i (hmemS D i).1, hST i (hmemS D i).2⟩
  have hreg (D : K) : h ∈ (cells D).preservationRegion S := by
    apply (cells D).mem_preservationRegion_of_lowerSupport S h (tupleNormal D.val)
    intro i
    rw [← coherentTuple_support_spec D.val i]
    exact (mixedEndpoints_spec D i).2
  have hinj : Function.Injective
      (fun D : K => fun i => ({(cells D).first i, (cells D).last i} : Finset R3)) := by
    intro D E heq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rw [(mixedEndpoints_spec D i).2, (mixedEndpoints_spec E i).2]
    exact congrFun heq i
  have hb := MV_lower_bound_of_strict_mixed_cells A' B' C' cells (raisedHeights S cells h)
    hmemT (raisedHeights_mem_preservationRegion S T cells h hmemS hreg) hinj
  rw [MV_eq_mixed_determinant_sum A B C h hfine]
  simpa only [cells, mixedGeometry, mixedDeterminant] using hb

private theorem hull_union_eq_of_subset (A B : Finset Z3) (h : hull A ⊆ hull B) :
    hull (B ∪ A) = hull B := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ (embed '' (B : Set Z3)))
    rintro x ⟨p, hp, rfl⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · exact subset_convexHull ℝ _ ⟨p, hp, rfl⟩
    · exact h (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)
  · apply convexHull_mono
    rintro x ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_union.mpr (Or.inl hp), rfl⟩

/-- Genuine semantic mixed volume is monotone in all three convex hulls. -/
theorem MV_mono {A B C A' B' C' : Finset Z3}
    (hA : hull A ⊆ hull A') (hB : hull B ⊆ hull B') (hC : hull C ⊆ hull C') :
    MV A B C ≤ MV A' B' C' := by
  have hUA := hull_union_eq_of_subset A A' hA
  have hUB := hull_union_eq_of_subset B B' hB
  have hUC := hull_union_eq_of_subset C C' hC
  calc
    MV A B C ≤ MV (A' ∪ A) (B' ∪ B) (C' ∪ C) :=
      MV_support_mono
        (fun _ hp => Finset.mem_union.mpr (Or.inr hp))
        (fun _ hp => Finset.mem_union.mpr (Or.inr hp))
        (fun _ hp => Finset.mem_union.mpr (Or.inr hp))
    _ = MV A' B' C' := MV_hull_congr hUA hUB hUC

end IntegrableSystems.Simplex.TetrahedronPolytopes
