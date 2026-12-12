module

public import IntegrableSystems.Simplex.TrackT.C2HirotaLocal

/-!
# Exhaustion of the embedded Hirota raw-A correspondence

Primary source: Konstantinou-Rizos, arXiv:2303.13333, §4.1 equations (14)--(16)
and §4.2 equations (18)--(19). The input charts and embeddings are the existing
literal definitions. Output pair tori are explicit; no selected-A chart is used.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.C2HirotaCorrespondence

open LocalTetrahedron3x3 C2EmbeddingObstructions C2HirotaLocal

variable {K : Type*} [Field K]

/-- The exact seven remaining equations for the section-4.1 embedding, before cancellation. -/
theorem hirota_local_iff_equations (x y z t u v w r : Pair K) :
    HirotaLocal (x, y, z, t) (u, v, w, r) ↔
      u.1 / u.2 * (v.1 / v.2) = x.1 / x.2 * (y.1 / y.2) ∧
      w.1 / w.2 + u.1 / u.2 = y.1 / y.2 ∧
      v.1 / v.2 = z.1 / z.2 + x.1 / x.2 ∧
      r.1 / r.2 * u.2 = t.1 / t.2 * x.2 ∧
      u.2 = y.2 ∧ v.2 = x.2 ∧ r.2 * w.2 = t.2 * z.2 := by
  simp [HirotaLocal, localEquation_shapeA_iff, CorrA, hirotaEmbedding]

/-- The source's free scalar is forced nonzero by the last raw scalar equation. -/
theorem hirota_free_ne_zero (x y z t u v w r : Pair K)
    (hq : HirotaRegular (x, y, z, t)) (ho : HirotaLocal (x, y, z, t) (u, v, w, r)) :
    w.2 ≠ 0 :=
  (mul_ne_zero_iff.mp
    (((hirota_local_iff_equations x y z t u v w r).1 ho).2.2.2.2.2.2.trans_ne
      (mul_ne_zero hq.1.2.2.2.2.2.2.2 hq.1.2.2.2.2.2.1))).2

/-- Every embedded raw solution is the displayed family member recovered from `w₂`. -/
theorem hirota_reconstruct (x y z t u v w r : Pair K)
    (hq : HirotaRegular (x, y, z, t)) (ho : HirotaLocal (x, y, z, t) (u, v, w, r)) :
    (u, v, w, r) = hirotaLift w.2 (x, y, z, t) :=
  let hw₂ := hirota_free_ne_zero x y z t u v w r hq ho
  by
    obtain ⟨h0, h1, h2, h3, hu₂, hv₂, h4⟩ :=
      (hirota_local_iff_equations x y z t u v w r).1 ho
    rcases hq with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
    have hr₂ : r.2 ≠ 0 :=
      (mul_ne_zero_iff.mp (h4.trans_ne (mul_ne_zero ht₂ hz₂))).1
    simp only [hu₂, hv₂] at h0 h1 h2 h3
    field_simp [hx₂, hy₂, hz₂, hw₂, hr₂, ht₂] at h0 h1 h2 h3
    have huD : u.1 * (x.2 * z.1 + x.1 * z.2) = x.1 * y.1 * z.2 := by
      linear_combination z.2 * h0 - u.1 * h2
    have hwD : w.1 * (y.2 * (x.2 * z.1 + x.1 * z.2)) = w.2 * x.2 * y.1 * z.1 := by
      linear_combination (x.2 * z.1 + x.1 * z.2) * h1 - w.2 * huD
    have hrD : r.1 * (w.2 * y.2) * t.2 = t.1 * x.2 * z.2 * t.2 := by
      linear_combination w.2 * h3 + t.1 * x.2 * h4
    exact Prod.ext (Prod.ext ((eq_div_iff hD).2 huD) hu₂)
      (Prod.ext (Prod.ext ((eq_div_iff hz₂).2 h2) hv₂)
        (Prod.ext (Prod.ext ((eq_div_iff (mul_ne_zero hy₂ hD)).2 hwD) rfl)
          (Prod.ext ((eq_div_iff (mul_ne_zero hw₂ hy₂)).2 (mul_right_cancel₀ ht₂ hrD))
            ((eq_div_iff hw₂).2 h4))))

/-- The entire embedded raw correspondence is exactly the nonzero one-parameter family. -/
theorem hirota_local_iff_exists_unique (q o : Quadruple (Pair K)) (hq : HirotaRegular q) :
    HirotaLocal q o ↔ ∃! s : K, s ≠ 0 ∧ o = hirotaLift s q :=
  ⟨fun ho ↦ ⟨o.2.2.1.2,
    ⟨hirota_free_ne_zero _ _ _ _ _ _ _ _ hq ho,
      hirota_reconstruct _ _ _ _ _ _ _ _ hq ho⟩,
    fun _s hs ↦ (congrArg (fun out : Quadruple (Pair K) ↦ out.2.2.1.2) hs.2).symm⟩,
    fun ⟨s, ⟨hs, he⟩, _⟩ ↦ he.symm ▸ hirotaLift_local s hs q hq⟩

/-- The output pair torus follows from the local equation on the recorded input chart. -/
theorem hirota_output_torus_of_local (q o : Quadruple (Pair K))
    (hq : HirotaRegular q) (ho : HirotaLocal q o) : PairTorus o :=
  (congrArg PairTorus (hirota_reconstruct _ _ _ _ _ _ _ _ hq ho)).mpr
    (hirotaLift_output_torus _ (hirota_free_ne_zero _ _ _ _ _ _ _ _ hq ho) q hq)

/-- Exact family exhaustion with the input and output pair tori both explicit. -/
theorem hirota_torus_iff_exists_unique (q o : Quadruple (Pair K)) (hq : HirotaRegular q) :
    HirotaLocal q o ∧ PairTorus o ↔ ∃! s : K, s ≠ 0 ∧ o = hirotaLift s q :=
  ⟨fun h ↦ (hirota_local_iff_exists_unique q o hq).1 h.1,
    fun h ↦
      let ho := (hirota_local_iff_exists_unique q o hq).2 h
      ⟨ho, hirota_output_torus_of_local q o hq ho⟩⟩

/-- Fixing the free scalar to the fourth input's second coordinate selects exactly map (15). -/
theorem hirota15_selection_iff (q o : Quadruple (Pair K)) (hq : HirotaRegular q) :
    HirotaLocal q o ∧ o.2.2.1.2 = q.2.2.2.2 ↔ o = hirota15 q :=
  ⟨fun h ↦ (hirota_reconstruct _ _ _ _ _ _ _ _ hq h.1).trans
    ((congrArg (fun s ↦ hirotaLift s q) h.2).trans
      (hirota15_eq_lift q hq.1.2.2.2.2.2.2.2).symm),
    fun h ↦ h.symm ▸ ⟨hirota15_local q hq, rfl⟩⟩

/-- Fixing the free scalar to the third input's second coordinate selects exactly map (16). -/
theorem hirota16_selection_iff (q o : Quadruple (Pair K)) (hq : HirotaRegular q) :
    HirotaLocal q o ∧ o.2.2.1.2 = q.2.2.1.2 ↔ o = hirota16 q :=
  ⟨fun h ↦ (hirota_reconstruct _ _ _ _ _ _ _ _ hq h.1).trans
    ((congrArg (fun s ↦ hirotaLift s q) h.2).trans
      (hirota16_eq_lift q hq.1.2.2.2.2.2.1).symm),
    fun h ↦ h.symm ▸ ⟨hirota16_local q hq, rfl⟩⟩

/-- The exact nine remaining equations for the distinct section-4.2 embedding. -/
theorem hirota19_local_iff_equations (x y z t u v w r : Pair K) :
    Hirota19Local (x, y, z, t) (u, v, w, r) ↔
      u.1 * v.1 = x.1 * y.1 ∧ w.1 + u.1 / w.2 = y.1 ∧
      v.1 / u.2 = z.1 / x.2 + x.1 / y.2 ∧ 1 / (u.2 * w.2) = 1 / y.2 ∧
      r.1 * u.2 = t.1 * x.2 ∧ u.2 = y.2 ∧ 1 / v.2 = 1 / (x.2 * z.2) ∧
      v.2 / r.2 = x.2 / t.2 ∧ r.2 * w.2 = t.2 * z.2 := by
  simp [Hirota19Local, localEquation_shapeA_iff, CorrA, hirotaNoninvolutiveEmbedding,
    div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- The distinct section-4.2 embedding forces the complete output of map (19). -/
theorem hirota19_reconstruct (x y z t u v w r : Pair K)
    (hq : Hirota19Regular (x, y, z, t)) (ho : Hirota19Local (x, y, z, t) (u, v, w, r)) :
    (u, v, w, r) = hirota19 (x, y, z, t) := by
  obtain ⟨h0, h1, h2, h3, h4, hu₂, hv₂, h7, h8⟩ :=
    (hirota19_local_iff_equations x y z t u v w r).1 ho
  rcases hq with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp only [one_div, inv_inj, hu₂] at h3 hv₂
  have hw₂ : w.2 = 1 := mul_left_cancel₀ hy₂ (h3.trans (mul_one y.2).symm)
  simp only [hu₂, hw₂, div_one, mul_one] at h1 h2 h4 h8
  field_simp [hx₂, hy₂] at h2
  have huD : u.1 * (x.1 * x.2 + y.2 * z.1) = x.1 * x.2 * y.1 := by
    linear_combination x.2 * h0 - u.1 * h2
  have hwD : w.1 * (x.1 * x.2 + y.2 * z.1) = y.1 * y.2 * z.1 := by
    linear_combination (x.1 * x.2 + y.2 * z.1) * h1 - huD
  have hvD : v.1 * x.2 = x.1 * x.2 + y.2 * z.1 := by
    linear_combination h2
  exact Prod.ext (Prod.ext ((eq_div_iff hD).2 huD) hu₂)
    (Prod.ext (Prod.ext ((eq_div_iff hx₂).2 hvD) hv₂)
      (Prod.ext (Prod.ext ((eq_div_iff hD).2 hwD) hw₂)
        (Prod.ext ((eq_div_iff hy₂).2 h4) h8)))

/-- The raw embedded equation for the noninvolutive generator has exactly the map-(19) output. -/
theorem hirota19_local_iff (q o : Quadruple (Pair K)) (hq : Hirota19Regular q) :
    Hirota19Local q o ↔ o = hirota19 q :=
  ⟨fun ho ↦ hirota19_reconstruct _ _ _ _ _ _ _ _ hq ho,
    fun he ↦ he.symm ▸ hirota19_local q hq⟩

/-- For map (19), the output pair torus also follows from the raw local equation. -/
theorem hirota19_output_torus_of_local (q o : Quadruple (Pair K))
    (hq : Hirota19Regular q) (ho : Hirota19Local q o) : PairTorus o :=
  (congrArg PairTorus ((hirota19_local_iff q o hq).1 ho)).mpr (hirota19_output_torus q hq)

/-- Map-(19) uniqueness with both the input and output pair tori explicit. -/
theorem hirota19_torus_iff (q o : Quadruple (Pair K)) (hq : Hirota19Regular q) :
    Hirota19Local q o ∧ PairTorus o ↔ o = hirota19 q :=
  ⟨fun h ↦ (hirota19_local_iff q o hq).1 h.1,
    fun he ↦ ⟨(hirota19_local_iff q o hq).2 he, he.symm ▸ hirota19_output_torus q hq⟩⟩

end IntegrableSystems.Simplex.TrackT.C2HirotaCorrespondence
