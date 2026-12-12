module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.RankDeficiency
public import IntegrableSystems.Simplex.TetrahedronPolytopes.SimplexVolume
public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeGeometry
public import IntegrableSystems.Simplex.TetrahedronPolytopes.Monotonicity

/-! Geometric transport for the finite mixed-volume certificates. -/

@[expose] public section

noncomputable section
open scoped BigOperators Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- The genuine determinant formula for three arbitrary endpoint pairs. -/
theorem MV_pairs (a b : Fin 3 → Z3) :
    MV {a 0, b 0} {a 1, b 1} {a 2, b 2} =
      |(detRows (b 0 - a 0) (b 1 - a 1) (b 2 - a 2) : ℝ)| := by
  have hpair (p q : Z3) : ({p, q} : Finset Z3) = {p} + latticeSegment (q - p) := by
    ext x
    simp [latticeSegment, Finset.mem_add, eq_comm]
  rw [hpair, hpair, hpair, MV_translate, MV_segments]

theorem hull_mono_of_subset {A B : Finset Z3} (h : A ⊆ B) : hull A ⊆ hull B :=
  convexHull_mono (Set.image_mono h)

theorem hull_image_endpoint_pair_subset (A : Finset Z3) (B : Mat3) (p q : Z3)
    (hp : p ∈ A) (hq : q ∈ A) :
    hull {rowImage B p, rowImage B q} ⊆ hull (A.image (rowImage B)) := by
  apply hull_mono_of_subset
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  · have hxq : x = rowImage B q := Finset.mem_singleton.mp hx
    exact Finset.mem_image.mpr ⟨q, hq, hxq.symm⟩

theorem MV_unimodular_vertex_family (v : Fin 4 → Z3)
    (hd : |detRows (v 1 - v 0) (v 2 - v 0) (v 3 - v 0)| = 1) :
    MV (Finset.univ.image v) (Finset.univ.image v) (Finset.univ.image v) = 1 := by
  have hv : Finset.univ.image v = {v 0, v 1, v 2, v 3} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [hv]
  exact MV_unimodular_simplex _ _ _ _ hd

namespace SimplexWitness.Valid

/-- The vertex containment of a simplex certificate implies actual hull
containment for each independently translated image polytope. -/
theorem translated_image_hull_subset {F R : Fin 3 → Mat3}
    {c : SimplexWitness} (hc : c.Valid F R) (s : Fin 3) :
    hull ({c.translations s} + c.support.image (rowImage ((if c.reverse then R else F) s))) ⊆
      hull (Finset.univ.image c.vertices) := by
  apply hull_mono_of_subset
  intro x hx
  obtain ⟨t, ht, y, hy, rfl⟩ := Finset.mem_add.mp hx
  have ht' : t = c.translations s := Finset.mem_singleton.mp ht
  subst t
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
  rw [add_comm]
  exact hc.2.1 s p hp

end SimplexWitness.Valid

private def listHeight (l : List (Z3 × ℤ)) (x : R3) : ℝ := by
  classical
  exact if hx : ∃ ph ∈ l, embed ph.1 = x then ((Classical.choose hx).2 : ℝ) else 0

private theorem listHeight_eval {l : List (Z3 × ℤ)} (hn : (l.map Prod.fst).Nodup)
    {ph : Z3 × ℤ} (hp : ph ∈ l) : listHeight l (embed ph.1) = (ph.2 : ℝ) := by
  classical
  have hx : ∃ q ∈ l, embed q.1 = embed ph.1 := ⟨ph, hp, rfl⟩
  rw [listHeight, dite_eq_left hx]
  have hch := Classical.choose_spec hx
  have heq : Classical.choose hx = ph :=
    List.inj_on_of_nodup_map hn hch.1 hp (embed_injective hch.2)
  rw [heq]

private def certificateNormal (n : Z3) : R3 →ₗ[ℝ] ℝ where
  toFun x := ∑ j : Fin 3, x j * (n j : ℝ)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem certificateNormal_embed (n v : Z3) :
    certificateNormal n (embed v) = (dot3 v n : ℝ) := by
  simp [certificateNormal, embed, dot3, Fin.sum_univ_succ, add_assoc]

private theorem lowerCell_eval {h : Fin 3 → List (Z3 × ℤ)}
    (hn : ∀ i, ((h i).map Prod.fst).Nodup) (c : LowerCell)
    (i : Fin 3) (ph : Z3 × ℤ) (hp : ph ∈ h i) :
    certificateNormal c.normal (embed ph.1) + listHeight (h i) (embed ph.1) =
      ((ph.2 + dot3 ph.1 c.normal : ℤ) : ℝ) := by
  rw [certificateNormal_embed, listHeight_eval (hn i) hp, Int.cast_add]
  ring

private theorem lowerCell_real_endpoint_levels {h : Fin 3 → List (Z3 × ℤ)}
    (hn : ∀ i, ((h i).map Prod.fst).Nodup) {c : LowerCell} (hc : c.Valid h) :
    (∀ i, certificateNormal c.normal (embed (c.first i)) +
      listHeight (h i) (embed (c.first i)) = (c.level i : ℝ)) ∧
    (∀ i, certificateNormal c.normal (embed (c.last i)) +
      listHeight (h i) (embed (c.last i)) = (c.level i : ℝ)) := by
  constructor
  · intro i
    obtain ⟨ph, hp, he⟩ := List.mem_map.mp (hc.1 i).2.1
    have hl := (hc.2.1 i ph hp).2.mpr (Or.inl he)
    calc
      _ = ((ph.2 + dot3 ph.1 c.normal : ℤ) : ℝ) := by
        simpa only [he] using lowerCell_eval hn c i ph hp
      _ = (c.level i : ℝ) := by exact_mod_cast hl
  · intro i
    obtain ⟨ph, hp, he⟩ := List.mem_map.mp (hc.1 i).2.2
    have hl := (hc.2.1 i ph hp).2.mpr (Or.inr he)
    calc
      _ = ((ph.2 + dot3 ph.1 c.normal : ℤ) : ℝ) := by
        simpa only [he] using lowerCell_eval hn c i ph hp
      _ = (c.level i : ℝ) := by exact_mod_cast hl

private theorem lowerCell_real_strict {h : Fin 3 → List (Z3 × ℤ)}
    (hn : ∀ i, ((h i).map Prod.fst).Nodup) {c : LowerCell} (hc : c.Valid h)
    (i : Fin 3) (ph : Z3 × ℤ) (hp : ph ∈ h i)
    (hf : embed ph.1 ≠ embed (c.first i)) (hl : embed ph.1 ≠ embed (c.last i)) :
    (c.level i : ℝ) < certificateNormal c.normal (embed ph.1) +
      listHeight (h i) (embed ph.1) := by
  have hne : c.level i ≠ ph.2 + dot3 ph.1 c.normal := by
    intro he
    rcases (hc.2.1 i ph hp).2.mp he.symm with he | he
    · exact hf (congrArg embed he)
    · exact hl (congrArg embed he)
  have hlt : c.level i < ph.2 + dot3 ph.1 c.normal := by
    have hle := (hc.2.1 i ph hp).1
    omega
  rw [lowerCell_eval hn c i ph hp]
  exact_mod_cast hlt

private theorem real_edge_det (a b : Fin 3 → Z3) :
    (Matrix.of (fun i => embed (b i) - embed (a i))).det =
      (detRows (b 0 - a 0) (b 1 - a 1) (b 2 - a 2) : ℝ) := by
  have hr : (fun i => embed (b i) - embed (a i)) =
      ![embed (b 0 - a 0), embed (b 1 - a 1), embed (b 2 - a 2)] := by
    ext i j
    fin_cases i <;> simp [map_sub]
  rw [hr, detRows_embed]

private def lowerCellGeometry {h : Fin 3 → List (Z3 × ℤ)}
    (c : LowerCell) (hc : c.Valid h) : MixedCellGeometry where
  first i := embed (c.first i)
  last i := embed (c.last i)
  nondegenerate := by
    rw [real_edge_det]
    have hd := hc.2.2
    have hne : detRows (c.last 0 - c.first 0) (c.last 1 - c.first 1)
        (c.last 2 - c.first 2) ≠ 0 := by
      intro he
      rw [he, abs_zero] at hd
      norm_num at hd
    exact_mod_cast hne

private theorem lowerCellGeometry_mem {h : Fin 3 → List (Z3 × ℤ)}
    {c : LowerCell} (hc : c.Valid h) (i : Fin 3) :
    (lowerCellGeometry c hc).first i ∈ ((h i).map Prod.fst).toFinset.image embed ∧
      (lowerCellGeometry c hc).last i ∈ ((h i).map Prod.fst).toFinset.image embed := by
  classical
  constructor
  · exact Finset.mem_image.mpr ⟨c.first i, List.mem_toFinset.mpr (hc.1 i).2.1, rfl⟩
  · exact Finset.mem_image.mpr ⟨c.last i, List.mem_toFinset.mpr (hc.1 i).2.2, rfl⟩

private theorem lowerCellGeometry_preserved {h : Fin 3 → List (Z3 × ℤ)}
    (hn : ∀ i, ((h i).map Prod.fst).Nodup) {c : LowerCell} (hc : c.Valid h) :
    (fun i => listHeight (h i)) ∈ (lowerCellGeometry c hc).preservationRegion
      (fun i => ((h i).map Prod.fst).toFinset.image embed) := by
  classical
  have hlevels := lowerCell_real_endpoint_levels hn hc
  apply (lowerCellGeometry c hc).mem_preservationRegion_of_strict _ _ (certificateNormal c.normal)
  · intro i
    change certificateNormal c.normal (embed (c.last i)) + listHeight (h i) (embed (c.last i)) =
      certificateNormal c.normal (embed (c.first i)) + listHeight (h i) (embed (c.first i))
    rw [hlevels.1 i, hlevels.2 i]
  · intro i p hf hl
    obtain ⟨z, hz, hzp⟩ := Finset.mem_image.mp p.property
    obtain ⟨ph, hp, hphz⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have he : embed ph.1 = (p : R3) := by rw [hphz]; exact hzp
    have hs := lowerCell_real_strict hn hc i ph hp
      (by simpa only [he, lowerCellGeometry] using hf)
      (by simpa only [he, lowerCellGeometry] using hl)
    change certificateNormal c.normal (embed (c.first i)) + listHeight (h i) (embed (c.first i)) <
      certificateNormal c.normal (p : R3) + listHeight (h i) (p : R3)
    rw [hlevels.1 i]
    simpa only [he] using hs

private theorem lowerCellGeometry_det_abs {h : Fin 3 → List (Z3 × ℤ)}
    {c : LowerCell} (hc : c.Valid h) :
    |(Matrix.of (fun i => (lowerCellGeometry c hc).last i -
      (lowerCellGeometry c hc).first i)).det| = 1 := by
  change |(Matrix.of (fun i => embed (c.last i) - embed (c.first i))).det| = 1
  rw [real_edge_det]
  exact_mod_cast hc.2.2

private theorem embed_endpoint_pair_injective {p q r s : Z3}
    (h : ({embed p, embed q} : Finset R3) = {embed r, embed s}) :
    ({p, q} : Finset Z3) = {r, s} := by
  classical
  apply Finset.image_injective embed_injective
  simpa only [Finset.image_insert, Finset.image_singleton] using h

private theorem twoCellGeometry_pair_injective {F R : Fin 3 → Mat3} {c : TwoCellWitness}
    (hc : c.Valid F R) :
    Function.Injective (fun k : Fin 2 => fun i : Fin 3 =>
      ({embed ((c.cells k).first i), embed ((c.cells k).last i)} : Finset R3)) := by
  classical
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · obtain ⟨s, hs⟩ := hc.2.2.2
    exact (hs (embed_endpoint_pair_injective (congrFun he s))).elim
  · obtain ⟨s, hs⟩ := hc.2.2.2
    exact (hs (embed_endpoint_pair_injective (congrFun he.symm s))).elim
  · rfl

/-- Endpoint segment determinants give genuine lower bounds for characteristic
mixed volume once their source endpoints belong to the support. -/
theorem image_endpoint_determinant_le_characteristicMV (B : Fin 3 → Mat3)
    (A : Finset Z3) (first last : Fin 3 → Z3)
    (hm : ∀ i, first i ∈ A ∧ last i ∈ A) :
    |(detRows (rowImage (B 0) (last 0 - first 0))
      (rowImage (B 1) (last 1 - first 1))
      (rowImage (B 2) (last 2 - first 2)) : ℝ)| ≤ characteristicMV B A := by
  let a : Fin 3 → Z3 := fun i => rowImage (B i) (first i)
  let b : Fin 3 → Z3 := fun i => rowImage (B i) (last i)
  have hmono : MV {a 0, b 0} {a 1, b 1} {a 2, b 2} ≤
      MV (A.image (rowImage (B 0))) (A.image (rowImage (B 1))) (A.image (rowImage (B 2))) :=
    MV_mono (hull_image_endpoint_pair_subset A (B 0) _ _ (hm 0).1 (hm 0).2)
      (hull_image_endpoint_pair_subset A (B 1) _ _ (hm 1).1 (hm 1).2)
      (hull_image_endpoint_pair_subset A (B 2) _ _ (hm 2).1 (hm 2).2)
  rw [MV_pairs a b] at hmono
  simpa only [a, b, characteristicMV, rowImage, Matrix.sub_vecMul] using hmono

namespace SegmentWitness.Valid

/-- Semantic soundness of an endpoint determinant exclusion certificate. -/
theorem characteristicMV_ge_two {F R : Fin 3 → Mat3} {c : SegmentWitness}
    (hc : c.Valid F R) : 2 ≤ characteristicMV (if c.reverse then R else F) c.support := by
  have hlo := image_endpoint_determinant_le_characteristicMV
    (if c.reverse then R else F) c.support c.first c.last hc.1
  have hd : (2 : ℝ) ≤ |(detRows
      (rowImage ((if c.reverse then R else F) 0) (c.last 0 - c.first 0))
      (rowImage ((if c.reverse then R else F) 1) (c.last 1 - c.first 1))
      (rowImage ((if c.reverse then R else F) 2) (c.last 2 - c.first 2)) : ℝ)| := by
    exact_mod_cast hc.2
  exact hd.trans hlo

end SegmentWitness.Valid

namespace SimplexWitness.Valid

/-- Vertex containment in a unimodular simplex bounds the semantic invariant
above by one; a certified unit endpoint determinant gives the matching lower bound. -/
theorem characteristicMV_eq_one {F R : Fin 3 → Mat3} {c : SimplexWitness}
    (hc : c.Valid F R) : characteristicMV (if c.reverse then R else F) c.support = 1 := by
  let B := if c.reverse then R else F
  let A : Fin 3 → Finset Z3 := fun i => {c.translations i} + c.support.image (rowImage (B i))
  let T : Finset Z3 := Finset.univ.image c.vertices
  have hup : MV (A 0) (A 1) (A 2) ≤ MV T T T :=
    MV_mono (hc.translated_image_hull_subset 0) (hc.translated_image_hull_subset 1)
      (hc.translated_image_hull_subset 2)
  have hT : MV T T T = 1 := MV_unimodular_vertex_family c.vertices hc.1
  have hu : characteristicMV B c.support ≤ 1 := by
    have hh := hup.trans_eq hT
    simpa only [A, characteristicMV, MV_translate] using hh
  have hl : 1 ≤ characteristicMV B c.support := by
    have hh := image_endpoint_determinant_le_characteristicMV B c.support c.first c.last hc.2.2.1
    have hd : |(detRows (rowImage (B 0) (c.last 0 - c.first 0))
        (rowImage (B 1) (c.last 1 - c.first 1))
        (rowImage (B 2) (c.last 2 - c.first 2)) : ℝ)| = 1 := by
      exact_mod_cast hc.2.2.2
    rw [hd] at hh
    exact hh
  exact le_antisymm hu hl

end SimplexWitness.Valid

namespace TwoCellWitness.Valid

/-- Two distinct strict unit mixed cells in one common height assignment
contribute two to the actual Lebesgue mixed-volume polarization. -/
theorem characteristicMV_ge_two {F R : Fin 3 → Mat3} {c : TwoCellWitness}
    (hc : c.Valid F R) : 2 ≤ characteristicMV (if c.reverse then R else F) c.support := by
  classical
  let B := if c.reverse then R else F
  let D : Fin 3 → Finset Z3 := fun i => c.support.image (rowImage (B i))
  let cells : Fin 2 → MixedCellGeometry := fun k => lowerCellGeometry (c.cells k) (hc.2.2.1 k)
  let H : RealHeights := fun i => listHeight (c.heights i)
  have hsupp : realSupportTriple (D 0) (D 1) (D 2) =
      (fun i => ((c.heights i).map Prod.fst).toFinset.image embed) := by
    funext i
    fin_cases i
    · exact (congrArg (fun A : Finset Z3 => A.image embed) (hc.1 0)).symm
    · exact (congrArg (fun A : Finset Z3 => A.image embed) (hc.1 1)).symm
    · exact (congrArg (fun A : Finset Z3 => A.image embed) (hc.1 2)).symm
  have hmem : ∀ k i, (cells k).first i ∈ realSupportTriple (D 0) (D 1) (D 2) i ∧
      (cells k).last i ∈ realSupportTriple (D 0) (D 1) (D 2) i := by
    intro k i
    rw [hsupp]
    exact lowerCellGeometry_mem (hc.2.2.1 k) i
  have hreg : ∀ k, H ∈ (cells k).preservationRegion (realSupportTriple (D 0) (D 1) (D 2)) := by
    intro k
    rw [hsupp]
    exact lowerCellGeometry_preserved hc.2.1 (hc.2.2.1 k)
  have hinj : Function.Injective (fun k => fun i => ({(cells k).first i, (cells k).last i} : Finset R3)) :=
    twoCellGeometry_pair_injective hc
  have hdet (k : Fin 2) : |(Matrix.of (fun i => (cells k).last i - (cells k).first i)).det| = 1 :=
    lowerCellGeometry_det_abs (hc.2.2.1 k)
  have hsum : (∑ k : Fin 2, |(Matrix.of (fun i => (cells k).last i - (cells k).first i)).det|) = 2 := by
    simp [hdet]
  have hb := MV_lower_bound_of_strict_mixed_cells (D 0) (D 1) (D 2) cells H hmem hreg hinj
  rw [hsum] at hb
  exact hb

end TwoCellWitness.Valid

end IntegrableSystems.Simplex.TetrahedronPolytopes
