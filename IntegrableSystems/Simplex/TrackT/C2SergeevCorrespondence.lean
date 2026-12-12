module

public import IntegrableSystems.Simplex.TrackT.C2SergeevLocal

/-!
# Exhausting the embedded Sergeev raw-A correspondence

Source: Konstantinou-Rizos, arXiv:2303.13333, §3.1, equation (9) and maps
(10)--(11). The family below is checked against the actual local matrix equation.
Its `w₁` numerator contains the free `w₂`; this is distinct from the intermediate
printed `w₁` equation already refuted in `C2SergeevLocal`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.C2SergeevCorrespondence

open LocalTetrahedron3x3 C2EmbeddingObstructions C2SergeevLocal

variable {K : Type*} [Field K]

/-- The one-parameter family to be verified against the actual equation (9), with `w₂ = s`. -/
def sergeevLift (k s : K) (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := sergeevDenom x y z
  ((x.1 * y.1 * z.2 / d, x.2), (x.1 * z.1 / k, y.2 * z.2 / s),
    (x.2 * s * d / (x.1 * y.2 * z.2), s),
    (t.1 * y.2 * z.2 / (x.2 * s), t.2 * z.2 / s))

/-- The exact nine residual equations for the literal Sergeev embedding, before cancellation. -/
theorem sergeev_local_iff_equations (k : K) (x y z t u v w r : Pair K) :
    SergeevLocal k (x, y, z, t) (u, v, w, r) ↔
      u.1 / u.2 + v.1 / v.2 * (k / w.1) = x.1 / x.2 ∧
      u.1 / u.2 * (w.1 / w.2) = y.1 / y.2 ∧
      k / u.1 = k / x.1 + k / y.1 * (z.1 / z.2) ∧
      k / u.1 * (v.1 / v.2) * (k / w.1) = x.1 / x.2 * (k / y.1) * (z.1 / z.2) ∧
      u.2 = x.2 ∧ r.1 / r.2 * u.2 = t.1 / t.2 * y.2 ∧
      k / v.1 = k / x.1 * (k / z.1) ∧ k / r.1 * v.2 = k / t.1 * x.2 ∧
      r.2 * w.2 = t.2 * z.2 := by
  simp [SergeevLocal, localEquation_shapeA_iff, CorrA, sergeevEmbedding]

private theorem denominator_injective (k : K) (hk : k ≠ 0) :
    Function.Injective (fun a : K ↦ k / a) :=
  fun _ _ h ↦ inv_injective (mul_left_cancel₀ hk (by simpa only [div_eq_mul_inv] using h))

private theorem numerator_injective (d : K) (hd : d ≠ 0) :
    Function.Injective (fun a : K ↦ a / d) :=
  fun _ _ h ↦ mul_right_cancel₀ (inv_ne_zero hd) (by simpa only [div_eq_mul_inv] using h)

/-- Every nonzero choice of the free scalar solves the actual embedded local equation. -/
theorem sergeevLift_local (k s : K) (q : Quadruple (Pair K))
    (hq : SergeevRegular k q) (hs : s ≠ 0) : SergeevLocal k q (sergeevLift k s q) := by
  rcases q with ⟨x, y, z, t⟩
  rcases hq with ⟨hk, ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp only [SergeevLocal, localEquation_shapeA_iff, CorrA, sergeevLift,
    sergeevEmbedding, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hk, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD, hs]
  simp [sergeevDenom, add_comm]

/-- Every family member has nonzero pair coordinates, including every embedding denominator. -/
theorem sergeevLift_output_torus (k s : K) (q : Quadruple (Pair K))
    (hq : SergeevRegular k q) (hs : s ≠ 0) : PairTorus (sergeevLift k s q) := by
  rcases hq with ⟨hk, ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp [PairTorus, sergeevLift, hk, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD, hs]

/-- The final scalar equation forces the free coordinate to be nonzero. -/
theorem sergeev_free_ne_zero (k : K) (q o : Quadruple (Pair K))
    (hq : SergeevRegular k q) (ho : SergeevLocal k q o) : o.2.2.1.2 ≠ 0 :=
  let he := (sergeev_local_iff_equations k q.1 q.2.1 q.2.2.1 q.2.2.2
    o.1 o.2.1 o.2.2.1 o.2.2.2).1 ho
  (mul_ne_zero_iff.mp (he.2.2.2.2.2.2.2.2.trans_ne
    (mul_ne_zero hq.2.1.2.2.2.2.2.2.2 hq.2.1.2.2.2.2.2.1))).2

/-- Fixing the free scalar determines a raw solution when a comparison output lies in the torus. -/
theorem sergeev_unique_at_free (k : K) (q o o' : Quadruple (Pair K)) (hk : k ≠ 0)
    (ho : SergeevLocal k q o) (ho' : SergeevLocal k q o') (ht : PairTorus o')
    (hs : o.2.2.1.2 = o'.2.2.1.2) : o = o' := by
  rcases o with ⟨u, v, w, r⟩
  rcases o' with ⟨u', v', w', r'⟩
  obtain ⟨a0, a1, a2, a3, au₂, a5, a6, a7, a8⟩ :=
    (sergeev_local_iff_equations k q.1 q.2.1 q.2.2.1 q.2.2.2 u v w r).1 ho
  obtain ⟨b0, b1, b2, b3, bu₂, b5, b6, b7, b8⟩ :=
    (sergeev_local_iff_equations k q.1 q.2.1 q.2.2.1 q.2.2.2 u' v' w' r').1 ho'
  rcases ht with ⟨hu'₁, hu'₂, hv'₁, hv'₂, hw'₁, hw'₂, hr'₁, hr'₂⟩
  have hu₁ : u.1 = u'.1 := denominator_injective k hk (a2.trans b2.symm)
  have hv₁ : v.1 = v'.1 := denominator_injective k hk (a6.trans b6.symm)
  have hu₂ : u.2 = u'.2 := au₂.trans bu₂.symm
  have hr₂ : r.2 = r'.2 := mul_right_cancel₀ hw'₂
    (by simpa only [show w.2 = w'.2 from hs] using a8.trans b8.symm)
  have hr₁ : r.1 = r'.1 := numerator_injective r'.2 hr'₂
    (mul_right_cancel₀ hu'₂ (by simpa only [hr₂, hu₂] using a5.trans b5.symm))
  have hv₂ : v.2 = v'.2 := mul_left_cancel₀ (div_ne_zero hk hr'₁)
    (by simpa only [hr₁] using a7.trans b7.symm)
  have hw₁ : w.1 = w'.1 := numerator_injective w'.2 hw'₂
    (mul_left_cancel₀ (div_ne_zero hu'₁ hu'₂)
      (by simpa only [hu₁, hu₂, show w.2 = w'.2 from hs] using a1.trans b1.symm))
  exact Prod.ext (Prod.ext hu₁ hu₂)
    (Prod.ext (Prod.ext hv₁ hv₂) (Prod.ext (Prod.ext hw₁ hs) (Prod.ext hr₁ hr₂)))

/-- Every raw solution is recovered from its nonzero free coordinate `w₂`. -/
theorem sergeev_reconstruct (k : K) (q o : Quadruple (Pair K))
    (hq : SergeevRegular k q) (ho : SergeevLocal k q o) :
    o = sergeevLift k o.2.2.1.2 q :=
  sergeev_unique_at_free k q o _ hq.1 ho
    (sergeevLift_local k _ q hq (sergeev_free_ne_zero k q o hq ho))
    (sergeevLift_output_torus k _ q hq (sergeev_free_ne_zero k q o hq ho)) rfl

/-- The entire embedded raw correspondence is exactly the nonzero one-parameter family. -/
theorem sergeev_local_iff_exists_unique (k : K) (q o : Quadruple (Pair K))
    (hq : SergeevRegular k q) :
    SergeevLocal k q o ↔ ∃! s : K, s ≠ 0 ∧ o = sergeevLift k s q :=
  ⟨fun ho ↦ ⟨o.2.2.1.2,
    ⟨sergeev_free_ne_zero k q o hq ho, sergeev_reconstruct k q o hq ho⟩,
    fun _s hs ↦ (congrArg (fun out : Quadruple (Pair K) ↦ out.2.2.1.2) hs.2).symm⟩,
    fun ⟨s, ⟨hs, he⟩, _⟩ ↦ he.symm ▸ sergeevLift_local k s q hq hs⟩

/-- The output pair torus follows from the local equation on the recorded input chart. -/
theorem sergeev_output_torus_of_local (k : K) (q o : Quadruple (Pair K))
    (hq : SergeevRegular k q) (ho : SergeevLocal k q o) : PairTorus o :=
  (congrArg PairTorus (sergeev_reconstruct k q o hq ho)).mpr
    (sergeevLift_output_torus k _ q hq (sergeev_free_ne_zero k q o hq ho))

/-- Exact exhaustion with the input and output pair tori both explicit. -/
theorem sergeev_torus_iff_exists_unique (k : K) (q o : Quadruple (Pair K))
    (hq : SergeevRegular k q) :
    SergeevLocal k q o ∧ PairTorus o ↔ ∃! s : K, s ≠ 0 ∧ o = sergeevLift k s q :=
  ⟨fun h ↦ (sergeev_local_iff_exists_unique k q o hq).1 h.1,
    fun h ↦
      let ho := (sergeev_local_iff_exists_unique k q o hq).2 h
      ⟨ho, sergeev_output_torus_of_local k q o hq ho⟩⟩

/-- The literal map (10) is the family member with free coordinate `t₂`. -/
theorem sergeev10_eq_lift (k : K) (q : Quadruple (Pair K)) (ht₂ : q.2.2.2.2 ≠ 0) :
    sergeev10 k q = sergeevLift k q.2.2.2.2 q := by
  simp [sergeev10, sergeevLift, ht₂]

/-- The literal map (11) is the family member with free coordinate `y₂`. -/
theorem sergeev11_eq_lift (k : K) (q : Quadruple (Pair K)) (hy₂ : q.2.1.2 ≠ 0) :
    sergeev11 k q = sergeevLift k q.2.1.2 q := by
  simp [sergeev11, sergeevLift, hy₂, mul_comm, mul_left_comm, mul_assoc]
  exact ⟨by simpa only [mul_comm, mul_left_comm, mul_assoc] using
    (mul_div_mul_left (q.1.2 * sergeevDenom q.1 q.2.1 q.2.2.1)
      (q.1.1 * q.2.2.1.2) hy₂).symm,
    by simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (mul_div_mul_left (q.2.2.2.1 * q.2.2.1.2) q.1.2 hy₂).symm⟩

/-- The supplement `w₂ = t₂` selects exactly the literal source map (10). -/
theorem sergeev10_selection_iff (k : K) (q o : Quadruple (Pair K))
    (hq : SergeevRegular k q) :
    SergeevLocal k q o ∧ o.2.2.1.2 = q.2.2.2.2 ↔ o = sergeev10 k q :=
  ⟨fun h ↦ (sergeev_reconstruct k q o hq h.1).trans
    ((congrArg (fun s ↦ sergeevLift k s q) h.2).trans
      (sergeev10_eq_lift k q hq.2.1.2.2.2.2.2.2.2).symm),
    fun h ↦ h.symm ▸ ⟨sergeev10_local k q hq, rfl⟩⟩

/-- The supplement `w₂ = y₂` selects exactly the literal source map (11). -/
theorem sergeev11_selection_iff (k : K) (q o : Quadruple (Pair K))
    (hq : SergeevRegular k q) :
    SergeevLocal k q o ∧ o.2.2.1.2 = q.2.1.2 ↔ o = sergeev11 k q :=
  ⟨fun h ↦ (sergeev_reconstruct k q o hq h.1).trans
    ((congrArg (fun s ↦ sergeevLift k s q) h.2).trans
      (sergeev11_eq_lift k q hq.2.1.2.2.2.1).symm),
    fun h ↦ h.symm ▸ ⟨sergeev11_local k q hq, rfl⟩⟩

end IntegrableSystems.Simplex.TrackT.C2SergeevCorrespondence
