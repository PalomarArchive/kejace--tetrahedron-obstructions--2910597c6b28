module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.MixedVolume3
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Supporting faces and coherent interior coverage

The face cut out by a supporting affine functional is the convex hull of
the support points where equality holds. A compact lifted Minkowski sum,
separation, and normalization of the vertical coefficient prove interior
coverage by coherent lower faces after independent nonnegative scaling.
No subdivision volume formula or mixed-volume monotonicity is asserted here.
-/

@[expose] public section

noncomputable section
open scoped Pointwise

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

section SupportingFace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine functionals preserve barycentric sums of total weight one. -/
theorem affineFunctional_sum (A : Finset E) (L : E →ᵃ[ℝ] ℝ) (w : E → ℝ)
    (hw : ∑ a ∈ A, w a = 1) :
    L (∑ a ∈ A, w a • a) = ∑ a ∈ A, w a * L a := by
  calc
    L (∑ a ∈ A, w a • a) = L.linear (∑ a ∈ A, w a • a) + L 0 :=
      congrFun L.decomp _
    _ = ∑ a ∈ A, w a * L a := by
      simp only [map_sum, map_smul, smul_eq_mul]
      have h := congrArg (fun r : ℝ => r * L 0) hw
      rw [Finset.sum_mul, one_mul] at h
      rw [← h, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_add]
      exact congrArg (fun r : ℝ => w a * r) (congrFun L.decomp a).symm

/-- A supporting hyperplane cuts a finite hull in exactly the hull of the
support points on that hyperplane. The supporting bound is checked only on
the finite support, not assumed on its convex hull. -/
theorem finiteHull_supportingFace (A : Finset E) (L : E →ᵃ[ℝ] ℝ) (m : ℝ)
    (hbound : ∀ a ∈ A, m ≤ L a) :
    convexHull ℝ (A : Set E) ∩ {x | L x = m} =
      convexHull ℝ (↑(A.filter fun a => L a = m) : Set E) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hLx⟩
    obtain ⟨w, hw, hsum, hxw⟩ := Finset.mem_convexHull'.mp hx
    have hslack : ∑ a ∈ A, w a * (L a - m) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      rw [← affineFunctional_sum A L w hsum, hxw, hLx, sub_self]
    have hzero : ∀ a ∈ A, L a ≠ m → w a = 0 := by
      intro a ha hne
      have heq := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b hb => mul_nonneg (hw b hb) (sub_nonneg.mpr (hbound b hb)))).mp hslack a ha
      have hpos : 0 < L a - m := sub_pos.mpr (lt_of_le_of_ne (hbound a ha) hne.symm)
      exact (mul_eq_zero.mp heq).resolve_right (ne_of_gt hpos)
    refine Finset.mem_convexHull'.mpr ⟨w, ?_, ?_, ?_⟩
    · intro a ha
      exact hw a (Finset.mem_filter.mp ha).1
    · calc
        ∑ a ∈ A.filter (fun a => L a = m), w a = ∑ a ∈ A, w a := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro a ha hna
          exact hzero a ha (by simpa only [Finset.mem_filter, ha, true_and] using hna)
        _ = 1 := hsum
    · calc
        ∑ a ∈ A.filter (fun a => L a = m), w a • a = ∑ a ∈ A, w a • a := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro a ha hna
          rw [hzero a ha (by simpa only [Finset.mem_filter, ha, true_and] using hna), zero_smul]
        _ = x := hxw
  · apply convexHull_min
    · intro a ha
      obtain ⟨ha, hLa⟩ := Finset.mem_filter.mp ha
      exact ⟨subset_convexHull ℝ (A : Set E) ha, hLa⟩
    · exact (convex_convexHull ℝ (A : Set E)).inter
        (Convex.affine_preimage L (convex_singleton m))

/-- A lower bound on the vertices holds on the whole finite convex hull. -/
theorem finiteHull_affine_bound (A : Finset E) (L : E →ᵃ[ℝ] ℝ) (m : ℝ)
    (hbound : ∀ a ∈ A, m ≤ L a) :
    ∀ x ∈ convexHull ℝ (A : Set E), m ≤ L x :=
  convexHull_min (t := {x | m ≤ L x}) hbound
    (Convex.affine_preimage L (convex_Ici m))

/-- A common supporting functional cuts a Minkowski sum in the sum of the
corresponding supporting faces. -/
theorem supportingFace_add (S T : Set E) (L : E →ₗ[ℝ] ℝ) (s t : ℝ)
    (hS : ∀ x ∈ S, s ≤ L x) (hT : ∀ x ∈ T, t ≤ L x) :
    (S + T) ∩ {x | L x = s + t} =
      (S ∩ {x | L x = s}) + (T ∩ {x | L x = t}) := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, heq⟩
    have heq' : L a + L b = s + t := by simpa using heq
    have ha' := hS a ha
    have hb' := hT b hb
    exact ⟨a, ⟨ha, by dsimp; linarith⟩, b, ⟨hb, by dsimp; linarith⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hLa⟩, b, ⟨hb, hLb⟩, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
    change L (a + b) = s + t
    rw [map_add]
    exact congrArg₂ (· + ·) hLa hLb

/-- Scaling a supporting face and its height by the same nonzero factor
commutes with taking that face. Positive independent scales are included. -/
theorem supportingFace_smul (S : Set E) (L : E →ₗ[ℝ] ℝ) (m r : ℝ) (hr : r ≠ 0) :
    (r • S) ∩ {x | L x = r * m} = r • (S ∩ {x | L x = m}) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, heq⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    exact (mul_left_cancel₀ hr) (by simpa using heq)
  · rintro ⟨y, ⟨hy, heq⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    change L (r • y) = r * m
    simpa only [map_smul, smul_eq_mul] using congrArg (fun z : ℝ => r * z) heq

/-- If the face is nonempty, its scaling identity also holds at scale zero. -/
theorem supportingFace_smul_of_nonempty (S : Set E) (L : E →ₗ[ℝ] ℝ) (m r : ℝ)
    (hface : (S ∩ {x | L x = m}).Nonempty) :
    (r • S) ∩ {x | L x = r * m} = r • (S ∩ {x | L x = m}) := by
  by_cases hr : r = 0
  · subst r
    rw [Set.zero_smul_set (hface.mono Set.inter_subset_left), Set.zero_smul_set hface]
    ext x
    simp
  · exact supportingFace_smul S L m r hr

/-- A common supporting normal persists under independent nonnegative
scaling of the summands, including zero scales for nonempty faces. -/
theorem supportingFace_scaled_add (S T : Set E) (L : E →ₗ[ℝ] ℝ)
    (s t r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hS : ∀ x ∈ S, s ≤ L x) (hT : ∀ x ∈ T, t ≤ L x)
    (hSF : (S ∩ {x | L x = s}).Nonempty)
    (hTF : (T ∩ {x | L x = t}).Nonempty) :
    (r • S + u • T) ∩ {x | L x = r * s + u * t} =
      r • (S ∩ {x | L x = s}) + u • (T ∩ {x | L x = t}) := by
  have hSr : ∀ x ∈ r • S, r * s ≤ L x := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hS y hy) hr
  have hTu : ∀ x ∈ u • T, u * t ≤ L x := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hT y hy) hu
  rw [supportingFace_add (r • S) (u • T) L (r * s) (u * t) hSr hTu,
    supportingFace_smul_of_nonempty S L s r hSF,
    supportingFace_smul_of_nonempty T L t u hTF]

end SupportingFace

section Lifting

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The common lower supporting functional on the space with one extra
height coordinate. Its height coefficient is one. -/
def liftedFunctional (n : E →ₗ[ℝ] ℝ) : E × ℝ →ₗ[ℝ] ℝ :=
  n.comp (LinearMap.fst ℝ E ℝ) + LinearMap.snd ℝ E ℝ

@[simp] theorem liftedFunctional_apply (n : E →ₗ[ℝ] ℝ) (z : E × ℝ) :
    liftedFunctional n z = n z.1 + z.2 := rfl

/-- A lower face of a lifted finite support projects to exactly the convex
hull of the points minimizing height plus the common linear functional. -/
theorem liftedHull_supportingFace (A : Finset E) (h : E → ℝ) (n : E →ₗ[ℝ] ℝ)
    (m : ℝ) (hbound : ∀ a ∈ A, m ≤ n a + h a) :
    Prod.fst '' (convexHull ℝ ((fun a => (a, h a)) '' (A : Set E)) ∩
      {z | n z.1 + z.2 = m}) =
    convexHull ℝ (↑(A.filter fun a => n a + h a = m) : Set E) := by
  classical
  let F := A.image fun a => (a, h a)
  have hF : convexHull ℝ (F : Set (E × ℝ)) ∩ {z | liftedFunctional n z = m} =
      convexHull ℝ (↑(F.filter fun z => liftedFunctional n z = m) : Set (E × ℝ)) := by
    apply finiteHull_supportingFace F (liftedFunctional n).toAffineMap m
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hbound a ha
  have hFcoe : (F : Set (E × ℝ)) = (fun a => (a, h a)) '' (A : Set E) :=
    Finset.coe_image
  rw [← hFcoe]
  change (LinearMap.fst ℝ E ℝ) ''
    (convexHull ℝ (F : Set (E × ℝ)) ∩ {z | liftedFunctional n z = m}) = _
  rw [hF, (LinearMap.fst ℝ E ℝ).image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hzF, hzL⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzF
    exact Finset.mem_filter.mpr ⟨ha, hzL⟩
  · intro hx
    obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hx
    exact ⟨(x, h x), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hxA, rfl⟩, hxL⟩, rfl⟩

end Lifting

/-- Every nonempty vertical fiber of a compact lifted set has a least-height
point. This supplies the minimizing point used in lower-hull coverage. -/
theorem compact_fiberMinimum {E : Type*} [TopologicalSpace E] [T1Space E]
    (K : Set (E × ℝ)) (hK : IsCompact K) {x : E} (hx : x ∈ Prod.fst '' K) :
    ∃ z ∈ K, z.1 = x ∧ ∀ y ∈ K, y.1 = x → z.2 ≤ y.2 := by
  have hclosed : IsClosed {z : E × ℝ | z.1 = x} :=
    isClosed_singleton.preimage continuous_fst
  obtain ⟨z, hz, hmin⟩ := (hK.inter_right hclosed).exists_isMinOn
    (by obtain ⟨y, hy, hyx⟩ := hx; exact ⟨y, hy, hyx⟩)
    continuous_snd.continuousOn
  exact ⟨z, hz.1, hz.2, fun y hy hyx => hmin ⟨hy, hyx⟩⟩

/-- Every point of a finite real three-dimensional hull admits a
least-height lift in the lifted hull, for an arbitrary height assignment. -/
theorem liftedHull_fiberMinimum (A : Finset R3) (h : R3 → ℝ) {x : R3}
    (hx : x ∈ convexHull ℝ (A : Set R3)) :
    ∃ t : ℝ, (x, t) ∈ convexHull ℝ ((fun a => (a, h a)) '' (A : Set R3)) ∧
      ∀ u : ℝ, (x, u) ∈ convexHull ℝ ((fun a => (a, h a)) '' (A : Set R3)) → t ≤ u := by
  let K := convexHull ℝ ((fun a => (a, h a)) '' (A : Set R3))
  have hK : IsCompact K := (A.finite_toSet.image (fun a => (a, h a))).isCompact_convexHull ℝ
  have hproj : Prod.fst '' K = convexHull ℝ (A : Set R3) := by
    change (LinearMap.fst ℝ R3 ℝ) '' K = _
    rw [(LinearMap.fst ℝ R3 ℝ).image_convexHull]
    simp [Set.image_image]
  obtain ⟨z, hz, hzx, hmin⟩ := compact_fiberMinimum K hK (hproj.symm ▸ hx)
  have hzpair : (x, z.2) = z := Prod.ext hzx.symm rfl
  refine ⟨z.2, ?_, fun u hu => hmin (x, u) hu rfl⟩
  rw [hzpair]
  exact hz

/-- Add the upward vertical ray to a lifted set. -/
def upperLift (K : Set (R3 × ℝ)) : Set (R3 × ℝ) :=
  {z | ∃ y ∈ K, y.1 = z.1 ∧ y.2 ≤ z.2}

theorem upperLift_convex (K : Set (R3 × ℝ)) (hK : Convex ℝ K) :
    Convex ℝ (upperLift K) := by
  rintro z ⟨y, hy, hyfst, hyht⟩ w ⟨v, hv, hvfst, hvht⟩ a b ha hb hab
  refine ⟨a • y + b • v, hK hy hv ha hb hab, ?_, ?_⟩
  · change a • y.1 + b • v.1 = a • z.1 + b • w.1
    rw [hyfst, hvfst]
  · change a * y.2 + b * v.2 ≤ a * z.2 + b * w.2
    exact add_le_add (mul_le_mul_of_nonneg_left hyht ha)
      (mul_le_mul_of_nonneg_left hvht hb)

theorem upperLift_interior_nonempty (K : Set (R3 × ℝ)) (hK : IsCompact K)
    (hbase : (interior (Prod.fst '' K)).Nonempty) :
    (interior (upperLift K)).Nonempty := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_snd.continuousOn
  have hsubset : interior (Prod.fst '' K) ×ˢ Set.Ioi M ⊆ upperLift K := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨z, hz, hzx⟩ := interior_subset hx
    exact ⟨z, hz, hzx, (hM (Set.mem_image_of_mem Prod.snd hz)).trans (le_of_lt ht)⟩
  obtain ⟨x, hx⟩ := hbase
  refine ⟨(x, M + 1), interior_maximal hsubset (isOpen_interior.prod isOpen_Ioi) ?_⟩
  exact ⟨hx, by change M < M + 1; linarith⟩

theorem fiberMinimum_notMem_interior_upperLift (K : Set (R3 × ℝ))
    {x : R3} {t : ℝ} (hmin : ∀ z ∈ K, z.1 = x → t ≤ z.2) :
    (x, t) ∉ interior (upperLift K) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hbelow : (x, t - ε / 2) ∈ upperLift K := by
    apply hball
    simp only [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq]
    exact ⟨hε, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨z, hz, hzx, hzt⟩ := hbelow
  have := hmin z hz hzx
  linarith

/-- At an interior base point, a nonzero upper supporting functional of the
upward closure has strictly negative vertical coefficient. -/
theorem upperLift_support_vertical_negative (K : Set (R3 × ℝ))
    {x : R3} {t : ℝ} (hx : x ∈ interior (Prod.fst '' K)) (hxt : (x, t) ∈ K)
    (f : (R3 × ℝ) →L[ℝ] ℝ) (hf : f ≠ 0)
    (hsupport : ∀ z ∈ upperLift K, f z ≤ f (x, t)) : f (0, 1) < 0 := by
  have hnonpos : f (0, 1) ≤ 0 := by
    have h := hsupport (x, t + 1) ⟨(x, t), hxt, rfl, by dsimp; linarith⟩
    have hadd : (x, t + 1) = (x, t) + (0, 1) := by ext <;> simp
    rw [hadd, map_add] at h
    linarith
  refine lt_of_le_of_ne hnonpos ?_
  intro hzero
  let g : R3 →L[ℝ] ℝ := f.comp ((ContinuousLinearMap.id ℝ R3).prod 0)
  have hdecomp (z : R3 × ℝ) : f z = g z.1 + z.2 * f (0, 1) := by
    calc
      f z = f ((z.1, 0) + z.2 • ((0 : R3), (1 : ℝ))) := by congr 1; ext <;> simp
      _ = g z.1 + z.2 * f (0, 1) := by rw [map_add, map_smul]; rfl
  have hmax : IsMaxOn g (Prod.fst '' K) x := by
    rintro y ⟨z, hz, rfl⟩
    change g z.1 ≤ g x
    have h := hsupport z ⟨z, hz, rfl, le_rfl⟩
    rw [hdecomp z, hdecomp (x, t)] at h
    simpa only [hzero, mul_zero, add_zero] using h
  have hg : g = 0 := (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hx)).hasFDerivAt_eq_zero
    g.hasFDerivAt
  apply hf
  apply ContinuousLinearMap.ext
  intro z
  change f z = 0
  rw [hdecomp, hg]
  simp [hzero]

/-- Every interior point of the projection of a compact convex lifted set
lies beneath a lower supporting face with height coefficient normalized to
one. The functional is produced by separation, not supplied as a hypothesis. -/
theorem compactLift_interior_support (K : Set (R3 × ℝ))
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) {x : R3}
    (hx : x ∈ interior (Prod.fst '' K)) :
    ∃ (n : R3 →ₗ[ℝ] ℝ) (t : ℝ), (x, t) ∈ K ∧
      ∀ z ∈ K, n x + t ≤ n z.1 + z.2 := by
  obtain ⟨z, hz, hzx, hmin⟩ := compact_fiberMinimum K hcompact (interior_subset hx)
  have hxt : (x, z.2) ∈ K := by
    convert hz using 1
    exact Prod.ext hzx.symm rfl
  have hboundary := fiberMinimum_notMem_interior_upperLift K hmin
  obtain ⟨f, hf, hsupport⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (upperLift_convex K hconvex) hboundary
    (upperLift_interior_nonempty K hcompact ⟨x, hx⟩)
  have hc := upperLift_support_vertical_negative K hx hxt f hf hsupport
  let c := f (0, 1)
  let g : R3 →L[ℝ] ℝ := f.comp ((ContinuousLinearMap.id ℝ R3).prod 0)
  let n : R3 →ₗ[ℝ] ℝ := c⁻¹ • g.toLinearMap
  have hdecomp (q : R3 × ℝ) : f q = g q.1 + q.2 * c := by
    calc
      f q = f ((q.1, 0) + q.2 • ((0 : R3), (1 : ℝ))) := by congr 1; ext <;> simp
      _ = g q.1 + q.2 * c := by rw [map_add, map_smul]; rfl
  have hnormalized (q : R3 × ℝ) : c * (n q.1 + q.2) = f q := by
    rw [hdecomp q]
    change c * (c⁻¹ * g q.1 + q.2) = g q.1 + q.2 * c
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (ne_of_lt hc), one_mul, mul_comm c q.2]
  refine ⟨n, z.2, hxt, ?_⟩
  intro y hy
  apply (mul_le_mul_left_of_neg hc).mp
  change c * (n y.1 + y.2) ≤ c * (n (x, z.2).1 + (x, z.2).2)
  rw [hnormalized y, hnormalized (x, z.2)]
  exact hsupport y ⟨y, hy, rfl, le_rfl⟩

section FiniteSums

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

theorem linearFunctional_sum_bound (s : Finset ι) (S : ι → Set E)
    (L : E →ₗ[ℝ] ℝ) (m : ι → ℝ) (hbound : ∀ i ∈ s, ∀ x ∈ S i, m i ≤ L x) :
    ∀ x ∈ ∑ i ∈ s, S i, ∑ i ∈ s, m i ≤ L x := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum s S x).mp hx
  rw [map_sum]
  exact Finset.sum_le_sum fun i hi => hbound i hi (g i) (hg hi)

theorem supportingFace_finset_sum (s : Finset ι) (S : ι → Set E)
    (L : E →ₗ[ℝ] ℝ) (m : ι → ℝ) (hbound : ∀ i ∈ s, ∀ x ∈ S i, m i ≤ L x) :
    (∑ i ∈ s, S i) ∩ {x | L x = ∑ i ∈ s, m i} =
      ∑ i ∈ s, (S i ∩ {x | L x = m i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext x
    simp
  | @insert i s hi ih =>
    have htail : ∀ j ∈ s, ∀ x ∈ S j, m j ≤ L x :=
      fun j hj => hbound j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      supportingFace_add (S i) (∑ j ∈ s, S j) L (m i) (∑ j ∈ s, m j)
        (hbound i (Finset.mem_insert_self i s)) (linearFunctional_sum_bound s S L m htail),
      ih htail]

end FiniteSums

/-- Points minimizing the lifted height for a fixed common normal. -/
def lowerSupport (A : Finset R3) (h : R3 → ℝ) (n : R3 →ₗ[ℝ] ℝ) : Finset R3 := by
  classical
  exact A.filter fun a => ∀ b ∈ A, n a + h a ≤ n b + h b

theorem lowerSupport_eq_filter (A : Finset R3) (h : R3 → ℝ) (n : R3 →ₗ[ℝ] ℝ)
    {p : R3} (hp : p ∈ A) (hmin : ∀ a ∈ A, n p + h p ≤ n a + h a) :
    lowerSupport A h n = A.filter (fun a => n a + h a = n p + h p) := by
  classical
  ext a
  simp only [lowerSupport, Finset.mem_filter]
  constructor
  · rintro ⟨ha, hm⟩
    exact ⟨ha, le_antisymm (hm p hp) (hmin a ha)⟩
  · rintro ⟨ha, heq⟩
    exact ⟨ha, fun b hb => heq.symm ▸ hmin b hb⟩

/-- Projected coherent lower faces cover the interior of every independently
nonnegatively scaled Minkowski sum. The finite supports and heights are
arbitrary, with no genericity requirement. -/
theorem coherent_interior_coverage {ι : Type*} [Fintype ι]
    (A : ι → Finset R3) (h : ι → R3 → ℝ) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    interior (∑ i, r i • convexHull ℝ (A i : Set R3)) ⊆
      ⋃ n : R3 →ₗ[ℝ] ℝ, ∑ i, r i • convexHull ℝ (lowerSupport (A i) (h i) n : Set R3) := by
  classical
  intro x hx
  have hA : ∀ i, (A i).Nonempty := by
    obtain ⟨g, hg, _⟩ := (Set.mem_finsetSum Finset.univ
      (fun i => r i • convexHull ℝ (A i : Set R3)) x).mp (interior_subset hx)
    intro i
    by_contra hAi
    have hAi' : A i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAi
    have hgi := hg (Finset.mem_univ i)
    simp [hAi'] at hgi
  let P (i : ι) := convexHull ℝ ((fun a => (a, h i a)) '' (A i : Set R3))
  let K := ∑ i, r i • P i
  have hP (i : ι) : IsCompact (P i) :=
    ((A i).finite_toSet.image (fun a => (a, h i a))).isCompact_convexHull ℝ
  have hcompact (s : Finset ι) : IsCompact (∑ i ∈ s, r i • P i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact isCompact_singleton
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (IsCompact.smul (r i) (hP i)).add ih
  have hconvex : Convex ℝ K := convex_sum (fun i => r i • P i)
    (fun i _ => (convex_convexHull ℝ _).smul (r i))
  have hproj : Prod.fst '' K = ∑ i, r i • convexHull ℝ (A i : Set R3) := by
    change (LinearMap.fst ℝ R3 ℝ) '' (∑ i, r i • P i) = _
    rw [Set.image_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.image_smul_comm (LinearMap.fst ℝ R3 ℝ) (r i) (P i) (fun _ => rfl)]
    rw [(LinearMap.fst ℝ R3 ℝ).image_convexHull]
    simp [Set.image_image]
  have hxK : x ∈ interior (Prod.fst '' K) := by rwa [hproj]
  obtain ⟨n, t, hxt, hsupport⟩ := compactLift_interior_support K (hcompact Finset.univ) hconvex hxK
  choose p hp hmin using fun i => (A i).exists_min_image (fun a => n a + h i a) (hA i)
  let m (i : ι) := n (p i) + h i (p i)
  let L := liftedFunctional n
  have hbound (i : ι) : ∀ z ∈ P i, m i ≤ L z := by
    change P i ⊆ {z | m i ≤ L z}
    apply convexHull_min
    · rintro z ⟨a, ha, rfl⟩
      exact hmin i a ha
    · exact Convex.affine_preimage L.toAffineMap (convex_Ici (m i))
  have hscaled : ∀ i ∈ (Finset.univ : Finset ι), ∀ z ∈ r i • P i, r i * m i ≤ L z := by
    rintro i _ z ⟨y, hy, rfl⟩
    simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hbound i y hy) (hr i)
  have hsumLower := linearFunctional_sum_bound Finset.univ (fun i => r i • P i) L
    (fun i => r i * m i) hscaled
  have hpP (i : ι) : (p i, h i (p i)) ∈ P i :=
    subset_convexHull ℝ _ ⟨p i, hp i, rfl⟩
  have hfaceP (i : ι) : (P i ∩ {z | L z = m i}).Nonempty :=
    ⟨(p i, h i (p i)), hpP i, rfl⟩
  let w := ∑ i, r i • (p i, h i (p i))
  have hwK : w ∈ K := by
    apply (Set.mem_finsetSum Finset.univ (fun i => r i • P i) w).mpr
    exact ⟨fun i => r i • (p i, h i (p i)), fun {i} _ => Set.smul_mem_smul_set (hpP i), rfl⟩
  have hwL : L w = ∑ i, r i * m i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  have hvalue : L (x, t) = ∑ i, r i * m i := by
    apply le_antisymm
    · calc
        L (x, t) = n x + t := rfl
        _ ≤ n w.1 + w.2 := hsupport w hwK
        _ = L w := rfl
        _ = ∑ i, r i * m i := hwL
    · exact hsumLower (x, t) hxt
  have hfaces : K ∩ {z | L z = ∑ i, r i * m i} =
      ∑ i, r i • (P i ∩ {z | L z = m i}) := by
    rw [supportingFace_finset_sum Finset.univ (fun i => r i • P i) L (fun i => r i * m i) hscaled]
    exact Finset.sum_congr rfl fun i _ => supportingFace_smul_of_nonempty (P i) L (m i) (r i) (hfaceP i)
  have hfaceK : (x, t) ∈ ∑ i, r i • (P i ∩ {z | L z = m i}) :=
    hfaces ▸ ⟨hxt, hvalue⟩
  have hxface : x ∈ Prod.fst '' (∑ i, r i • (P i ∩ {z | L z = m i})) :=
    ⟨(x, t), hfaceK, rfl⟩
  have hfaceProj : Prod.fst '' (∑ i, r i • (P i ∩ {z | L z = m i})) =
      ∑ i, r i • convexHull ℝ (lowerSupport (A i) (h i) n : Set R3) := by
    change (LinearMap.fst ℝ R3 ℝ) '' (∑ i, r i • (P i ∩ {z | L z = m i})) = _
    rw [Set.image_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.image_smul_comm (LinearMap.fst ℝ R3 ℝ) (r i) (P i ∩ {z | L z = m i}) (fun _ => rfl)]
    change r i • (Prod.fst '' (convexHull ℝ ((fun a => (a, h i a)) '' (A i : Set R3)) ∩
      {z | n z.1 + z.2 = m i})) = _
    rw [liftedHull_supportingFace (A i) (h i) n (m i) (hmin i)]
    rw [lowerSupport_eq_filter (A i) (h i) n (hp i) (hmin i)]
  exact Set.mem_iUnion.mpr ⟨n, hfaceProj ▸ hxface⟩

end IntegrableSystems.Simplex.TetrahedronPolytopes
