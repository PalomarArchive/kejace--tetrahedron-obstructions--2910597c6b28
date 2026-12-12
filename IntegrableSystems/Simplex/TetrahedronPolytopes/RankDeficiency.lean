module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.CharacterMixedVolume
public import IntegrableSystems.Simplex.TetrahedronPolytopes.CertificateChecks
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Convex extrusion and the rank-deficient cases of semantic mixed volume. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

private def extrusion (K : Set R3) (u : R3) (a : ℝ) : Set R3 :=
  K + (fun t : ℝ => t • u) '' Set.Icc 0 a

private theorem extrusion_union (K : Set R3) (u : R3) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    extrusion K u (a + b) = extrusion K u a ∪
      (fun x => a • u + x) '' extrusion K u b := by
  ext x
  constructor
  · rintro ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩
    by_cases hta : t ≤ a
    · exact Or.inl ⟨k, hk, t • u, ⟨t, ⟨ht.1, hta⟩, rfl⟩, rfl⟩
    · apply Or.inr
      refine ⟨k + (t - a) • u, ⟨k, hk, _, ⟨t - a, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩, rfl⟩, ?_⟩
      ext i
      simp
      ring
  · rintro (⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨k, hk, _, ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩, rfl⟩
    · refine ⟨k, hk, _, ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩
      ext i
      simp
      ring

private theorem extrusion_inter (K : Set R3) (hK : Convex ℝ K) (u : R3) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    extrusion K u a ∩ (fun x => a • u + x) '' extrusion K u b =
      (fun x => a • u + x) '' K := by
  ext x
  constructor
  · rintro ⟨⟨k, hk, _, ⟨s, hs, rfl⟩, hkx⟩,
      ⟨_, ⟨l, hl, _, ⟨t, ht, rfl⟩, rfl⟩, hlx⟩⟩
    let z := x - a • u
    have hf : Convex ℝ ((AffineMap.lineMap z (z + u)) ⁻¹' K) := hK.affine_preimage _
    have hneg : -t ∈ (AffineMap.lineMap z (z + u)) ⁻¹' K := by
      change AffineMap.lineMap z (z + u) (-t) ∈ K
      have heq : AffineMap.lineMap z (z + u) (-t) = l := by
        dsimp [z]
        rw [← hlx]
        ext i
        simp [AffineMap.lineMap_apply_module']
      exact heq ▸ hl
    have hpos : a - s ∈ (AffineMap.lineMap z (z + u)) ⁻¹' K := by
      change AffineMap.lineMap z (z + u) (a - s) ∈ K
      have heq : AffineMap.lineMap z (z + u) (a - s) = k := by
        dsimp [z]
        rw [← hkx]
        ext i
        simp [AffineMap.lineMap_apply_module']
        ring
      exact heq ▸ hk
    have hz := hf.ordConnected.out hneg hpos (show (0 : ℝ) ∈ Set.Icc (-t) (a - s) by
      constructor <;> linarith [ht.1, hs.2])
    refine ⟨z, ?_, ?_⟩
    · simpa only [Set.mem_preimage, AffineMap.lineMap_apply_zero] using hz
    · dsimp [z]
      abel
  · rintro ⟨k, hk, rfl⟩
    constructor
    · refine ⟨k, hk, a • u, ⟨a, ⟨ha, le_rfl⟩, rfl⟩, ?_⟩
      exact add_comm _ _
    · exact ⟨k, ⟨k, hk, 0, ⟨0, ⟨le_rfl, hb⟩, by simp⟩, by simp⟩, rfl⟩

private theorem extrusion_isCompact {K : Set R3} (hK : IsCompact K) (u : R3) (a : ℝ) :
    IsCompact (extrusion K u a) :=
  hK.add (isCompact_Icc.image (continuous_id.smul continuous_const))

private theorem volume_extrusion_add {K : Set R3} (hK : IsCompact K)
    (hc : Convex ℝ K) (u : R3) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (volume (extrusion K u (a + b))).toReal + (volume K).toReal =
      (volume (extrusion K u a)).toReal + (volume (extrusion K u b)).toReal := by
  have ht : MeasurableSet ((fun x => a • u + x) '' extrusion K u b) :=
    ((extrusion_isCompact hK u b).image (continuous_const.add continuous_id)).measurableSet
  have hm := measure_union_add_inter (μ := volume) (extrusion K u a) ht
  rw [← extrusion_union K u a b ha hb, extrusion_inter K hc u a b ha hb] at hm
  simp only [Set.image_add_left, measure_preimage_add] at hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add (extrusion_isCompact hK u (a + b)).measure_lt_top.ne
      hK.measure_lt_top.ne,
    ENNReal.toReal_add (extrusion_isCompact hK u a).measure_lt_top.ne
      (extrusion_isCompact hK u b).measure_lt_top.ne] at hr
  exact hr

private def raySegment (u : R3) (a : ℝ) : Set R3 :=
  (fun t : ℝ => t • u) '' Set.Icc 0 a

private theorem raySegment_eq_segment (u : R3) (a : ℝ) (ha : 0 ≤ a) :
    raySegment u a = segment ℝ 0 (a • u) := by
  have hfun : ⇑(AffineMap.lineMap (0 : R3) u) = (fun t : ℝ => t • u) := by
    funext t
    simp [AffineMap.lineMap_apply_module']
  rw [raySegment, ← hfun, ← segment_eq_Icc ha, image_segment]
  simp [AffineMap.lineMap_apply_module']

private theorem raySegment_add (u : R3) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    raySegment u a + raySegment u b = raySegment u (a + b) := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩,
      add_smul s t u⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases hta : t ≤ a
    · exact ⟨t • u, ⟨t, ⟨ht.1, hta⟩, rfl⟩, 0, ⟨0, ⟨le_rfl, hb⟩, by simp⟩,
        by simp⟩
    · refine ⟨a • u, ⟨a, ⟨ha, le_rfl⟩, rfl⟩, (t - a) • u,
        ⟨t - a, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩, ?_⟩
      change a • u + (t - a) • u = t • u
      rw [← add_smul, add_sub_cancel]

private theorem volume_segment_zero (u : R3) :
    (volume (segment ℝ 0 u)).toReal = 0 := by
  simpa [parallelepiped_eq_sum_segment, Fin.sum_univ_succ, Matrix.det_fin_three] using
    parallelepiped_volume ![u, 0, 0]

private theorem segment_as_translate (a u : R3) (s : ℝ) (hs : 0 ≤ s) :
    segment ℝ a (a + s • u) = {a} + raySegment u s := by
  rw [raySegment_eq_segment u s hs, Set.singleton_add, segment_translate_image]
  simp

private theorem volume_singleton_add (a : R3) (K : Set R3) :
    (volume ({a} + K)).toReal = (volume K).toReal := by
  simp [Set.singleton_add, Set.image_add_left]

private theorem translated_ray_add (a u : R3) (s : ℝ) (K : Set R3) :
    ({a} + raySegment u s) + K = {a} + extrusion K u s := by
  rw [add_assoc, add_comm (raySegment u s) K]
  rfl

/-- Two parallel segment summands have zero genuine mixed volume with every
third lattice polytope. The third hull need not be planar. -/
theorem MV_eq_zero_of_parallel_segments (A B C : Finset Z3) (a b u : R3) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : hull A = segment ℝ a (a + s • u))
    (hB : hull B = segment ℝ b (b + t • u)) : MV A B C = 0 := by
  have hA' : hull A = {a} + raySegment u s := hA.trans (segment_as_translate a u s hs)
  have hB' : hull B = {b} + raySegment u t := hB.trans (segment_as_translate b u t ht)
  have hAB : hull (A + B) = {a + b} + raySegment u (s + t) := by
    rw [hull_add, hA', hB', add_add_add_comm, raySegment_add u s t hs ht]
    simp
  have hvA : supportVolume A = 0 := by
    rw [supportVolume, hA', volume_singleton_add, raySegment_eq_segment u s hs,
      volume_segment_zero]
  have hvB : supportVolume B = 0 := by
    rw [supportVolume, hB', volume_singleton_add, raySegment_eq_segment u t ht,
      volume_segment_zero]
  have hvAB : supportVolume (A + B) = 0 := by
    rw [supportVolume, hAB, volume_singleton_add,
      raySegment_eq_segment u (s + t) (add_nonneg hs ht), volume_segment_zero]
  have hvAC : supportVolume (A + C) = (volume (extrusion (hull C) u s)).toReal := by
    rw [supportVolume, hull_add, hA', translated_ray_add, volume_singleton_add]
  have hvBC : supportVolume (B + C) = (volume (extrusion (hull C) u t)).toReal := by
    rw [supportVolume, hull_add, hB', translated_ray_add, volume_singleton_add]
  have hvABC : supportVolume (A + B + C) =
      (volume (extrusion (hull C) u (s + t))).toReal := by
    rw [supportVolume, hull_add, hAB, translated_ray_add, volume_singleton_add]
  have hv := volume_extrusion_add (hull_isCompact C)
    (convex_convexHull ℝ (embed '' (C : Set Z3))) u s t hs ht
  unfold MV
  split_ifs
  · rfl
  · rw [hvA, hvB, hvAB, hvAC, hvBC, hvABC]
    change _ - 0 - _ - _ + 0 + 0 + (volume (hull C)).toReal = 0
    linarith

private theorem hull_eq_parallel_segment {A : Finset Z3} (hA : A.Nonempty)
    (a u : R3) (hline : ∀ p ∈ A, ∃ r : ℝ, embed p = a + r • u) :
    ∃ b : R3, ∃ s : ℝ, 0 ≤ s ∧ hull A = segment ℝ b (b + s • u) := by
  choose r hr using fun p : A => hline p p.property
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image (Finset.univ : Finset A) r (by simpa using hA)
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image (Finset.univ : Finset A) r (by simpa using hA)
  let f : ℝ →ᵃ[ℝ] R3 :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight u).toAffineMap + AffineMap.const ℝ ℝ a
  have hf (p : A) : f (r p) = embed p := by
    simpa [f, add_comm] using (hr p).symm
  have hend : embed q = embed p + (r q - r p) • u := by
    rw [hr q, hr p]
    ext i
    simp
    ring
  refine ⟨embed p, r q - r p, sub_nonneg.mpr (hp q (by simp)), ?_⟩
  rw [← hend]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_segment _ _)
    rintro _ ⟨z, hz, rfl⟩
    rw [← hf p, ← hf q, ← image_segment]
    exact ⟨r ⟨z, hz⟩, Icc_subset_segment ⟨hp _ (by simp), hq _ (by simp)⟩, hf ⟨z, hz⟩⟩
  · exact segment_subset_convexHull ⟨p, p.property, rfl⟩ ⟨q, q.property, rfl⟩

/-- Affine-line rank deficiency for the actual volume polarization: the two
supports may contain any finite number of points on parallel affine lines,
and the third support is arbitrary. -/
theorem MV_eq_zero_of_parallel_lines (A B C : Finset Z3) (a b u : R3)
    (hA : ∀ p ∈ A, ∃ r : ℝ, embed p = a + r • u)
    (hB : ∀ p ∈ B, ∃ r : ℝ, embed p = b + r • u) : MV A B C = 0 := by
  by_cases hAe : A = ∅
  · simp [MV, hAe]
  by_cases hBe : B = ∅
  · simp [MV, hBe]
  obtain ⟨a', s, hs, hAs⟩ := hull_eq_parallel_segment (Finset.nonempty_iff_ne_empty.mpr hAe) a u hA
  obtain ⟨b', t, ht, hBt⟩ := hull_eq_parallel_segment (Finset.nonempty_iff_ne_empty.mpr hBe) b u hB
  exact MV_eq_zero_of_parallel_segments A B C a' b' u s t hs ht hAs hBt

/-- Rank at most one for the combined direction spaces of the first two
supports forces vanishing, independently of the third support. -/
theorem MV_eq_zero_of_direction_rank_le_one (A B C : Finset Z3)
    (h : Module.rank ℝ ↥(vectorSpan ℝ (embed '' (A : Set Z3)) ⊔
      vectorSpan ℝ (embed '' (B : Set Z3))) ≤ 1) : MV A B C = 0 := by
  by_cases hAe : A = ∅
  · simp [MV, hAe]
  by_cases hBe : B = ∅
  · simp [MV, hBe]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
  obtain ⟨u, hu⟩ := (rank_submodule_le_one_iff' _).mp h
  apply MV_eq_zero_of_parallel_lines A B C (embed a) (embed b) u
  · intro p hp
    have hv := vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem embed hp)
      (Set.mem_image_of_mem embed ha)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hu (Submodule.mem_sup_left hv))
    refine ⟨r, ?_⟩
    change r • u = embed p - embed a at hr
    rw [hr]
    abel
  · intro p hp
    have hv := vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem embed hp)
      (Set.mem_image_of_mem embed hb)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hu (Submodule.mem_sup_right hv))
    refine ⟨r, ?_⟩
    change r • u = embed p - embed b at hr
    rw [hr]
    abel

private theorem common_annihilator_line (n₀ n₁ w : R3)
    (hdet : (Matrix.of ![n₀, n₁, w]).det ≠ 0) :
    ∃ u : R3, ∀ x : R3, dotProduct x n₀ = 0 → dotProduct x n₁ = 0 →
      ∃ r : ℝ, x = r • u := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![n₀, n₁, w]).transpose
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (by simpa only [M, Matrix.det_transpose] using hdet)
  refine ⟨Matrix.vecMul ![0, 0, 1] M⁻¹, ?_⟩
  intro x h₀ h₁
  have hxM : Matrix.vecMul x M = (dotProduct x w) • ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [M, Matrix.vecMul, h₀, h₁]
  refine ⟨dotProduct x w, ?_⟩
  calc
    x = Matrix.vecMul (Matrix.vecMul x M) M⁻¹ := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hM, Matrix.vecMul_one]
    _ = _ := by rw [hxM, Matrix.smul_vecMul]

theorem MV_comm_left (A B C : Finset Z3) : MV A B C = MV B A C := by
  have he : (A = ∅ ∨ B = ∅ ∨ C = ∅) = (B = ∅ ∨ A = ∅ ∨ C = ∅) := propext (by tauto)
  unfold MV
  simp only [he]
  split_ifs
  · rfl
  · rw [add_comm B A]
    ring

theorem MV_comm_right (A B C : Finset Z3) : MV A B C = MV A C B := by
  have he : (A = ∅ ∨ B = ∅ ∨ C = ∅) = (A = ∅ ∨ C = ∅ ∨ B = ∅) := propext (by tauto)
  have habc : A + B + C = A + C + B := by ac_rfl
  unfold MV
  simp only [he]
  split_ifs
  · rfl
  · rw [← habc, add_comm C B]
    ring

/-- The equivalent finite-dimension form of the rank-deficiency statement. -/
theorem MV_eq_zero_of_direction_finrank_le_one (A B C : Finset Z3)
    (h : Module.finrank ℝ ↥(vectorSpan ℝ (embed '' (A : Set Z3)) ⊔
      vectorSpan ℝ (embed '' (B : Set Z3))) ≤ 1) : MV A B C = 0 := by
  apply MV_eq_zero_of_direction_rank_le_one A B C
  rw [← Module.finrank_eq_rank]
  exact_mod_cast h

private theorem MV_eq_zero_of_parallel_slots (D : Fin 3 → Finset Z3) (i j : Fin 3)
    (hij : i ≠ j) (h : ∀ C, MV (D i) (D j) C = 0) : MV (D 0) (D 1) (D 2) = 0 := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h (D 2)
  · rw [MV_comm_right]
    exact h (D 1)
  · rw [MV_comm_left]
    exact h (D 2)
  · exact (hij rfl).elim
  · rw [MV_comm_left, MV_comm_right]
    exact h (D 0)
  · rw [MV_comm_right, MV_comm_left]
    exact h (D 1)
  · rw [MV_comm_left, MV_comm_right, MV_comm_left]
    exact h (D 0)
  · exact (hij rfl).elim

private theorem embed_dot3 (v n : Z3) :
    dotProduct (embed v) (embed n) = (dot3 v n : ℝ) := by
  simp [dotProduct, Fin.sum_univ_succ, embed, dot3, add_assoc]

namespace RankWitness.Valid

/-- Soundness of the two independent annihilators in a rank certificate for
semantic mixed volume. No arithmetic checker is used as a volume definition. -/
theorem characteristicMV_eq_zero {F R : Fin 3 → Mat3}
    {c : RankWitness} (hc : c.Valid F R) :
    characteristicMV (if c.reverse then R else F) c.support = 0 := by
  let B := if c.reverse then R else F
  have hdet : (Matrix.of ![embed (c.normals 0), embed (c.normals 1),
      embed c.testVector]).det ≠ 0 := by
    rw [detRows_embed]
    exact_mod_cast hc.2.2.1
  obtain ⟨u, hu⟩ := common_annihilator_line _ _ _ hdet
  have hline (s : Fin 2) : ∀ q ∈ c.support.image (rowImage (B (c.slots s))),
      ∃ r : ℝ, embed q = embed (rowImage (B (c.slots s)) c.base) + r • u := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hz (n : Fin 2) : dotProduct (embed (rowImage (B (c.slots s)) (p - c.base)))
        (embed (c.normals n)) = 0 := by
      rw [embed_dot3]
      exact_mod_cast hc.2.2.2 s p hp n
    obtain ⟨r, hr⟩ := hu _ (hz 0) (hz 1)
    refine ⟨r, ?_⟩
    have hd : embed (rowImage (B (c.slots s)) (p - c.base)) =
        embed (rowImage (B (c.slots s)) p) - embed (rowImage (B (c.slots s)) c.base) := by
      change embed (Matrix.vecMul (p - c.base) (B (c.slots s))) = _
      rw [Matrix.sub_vecMul, map_sub]
      rfl
    rw [hd] at hr
    rw [← hr]
    abel
  apply MV_eq_zero_of_parallel_slots (fun s => c.support.image (rowImage (B s)))
    (c.slots 0) (c.slots 1) hc.2.1
  intro C
  exact MV_eq_zero_of_parallel_lines _ _ C
    (embed (rowImage (B (c.slots 0)) c.base))
    (embed (rowImage (B (c.slots 1)) c.base)) u (hline 0) (hline 1)

end RankWitness.Valid

end IntegrableSystems.Simplex.TetrahedronPolytopes
