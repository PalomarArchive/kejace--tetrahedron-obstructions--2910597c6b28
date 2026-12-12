module

public import IntegrableSystems.Simplex.SelectedDGenericShapeA

/-!
# The selected D map and the 3×3 shapes B, C and D

Follow-up to `SelectedDGenericShapeA.lean`, which excludes a birational shared rational shape-A
generator for the selected D four-simplex map (`SelectedDSlaving.map`). Here the same generic
rational question is answered for the other three 3×3 shapes of `LocalTetrahedron3x3`. The
entries are rational functions of one label `p = (p₁, p₂, p₃)`, the local equation is imposed
at a generic input (`SelectedDGenericShapeA.Generic`), and `k` is any field.

* Shape B (`coordFree_of_realizesBAt`, `adjoin_ne_top_of_realizesBAt`,
  `trdeg_le_two_of_realizesBAt`, `not_exists_birational_shapeB`): either all five entries lie
  in `k(p₁, p₃)` or all five lie in `k(p₂, p₃)`. So the family is not birational, and its
  entries have transcendence degree at most two. `realizesBAt_controlB` is a nonconstant
  family satisfying the equation. Whether the bound two is attained is not decided here.
* Shape C (`coordFree_of_realizesCAt`, `adjoin_ne_top_of_realizesCAt`,
  `trdeg_le_two_of_realizesCAt`, `not_exists_birational_shapeC`): all four entries lie in
  `k(p₁, p₂)`. The bound two is attained by `(0, p₁, 0, p₂)` (`realizesCAt_sharpC`,
  `trdeg_sharpC`).
* Shape D (`realizesDAt_coord`, `exists_birational_shapeD`): the tautological family
  `(p₁, p₂, p₃)` satisfies the equation and is birational. This is the published origin of the
  map. Hence an arbitrary 3×3 generator of the selected D map can be birational.

Scope. One shared generator of the stated shape with rational dependence on the label, and the
prescribed embeddings. The pointwise bridges are in `GenericOtherShapesPointwise.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GenericOtherShapes.SelectedD

open IntegrableSystems.Simplex.TrackT
open LocalTetrahedron3x3
open MvPolynomial
open SelectedDGenericShapeA

section Core

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- Membership of a monomial in the input coordinates in an `Omit` subfield. -/
local macro "label_mem" : tactic =>
  `(tactic| repeat' first
    | apply div_mem
    | apply mul_mem
    | exact mem_omit _ _ _ _ (by decide))

/-- Membership in an `Omit` subfield of an expression in substituted rational functions. -/
local macro "omit_mem" : tactic =>
  `(tactic| repeat' first
    | assumption
    | apply add_mem
    | apply sub_mem
    | apply div_mem
    | apply mul_mem
    | exact mem_omit _ _ _ _ (by decide)
    | refine IsSubst.mem (by assumption) ?_ ?_ ?_ _)

theorem forall_ne2 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) : ∀ l, l ≠ 2 → P l := by
  intro l hl
  fin_cases l
  exacts [h0, h1, absurd rfl hl]

theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- **Shape B, core elimination.** At a generic input, with the seven substitutions of
`SelectedDGenericShapeA.coordFree_of_corrA`: if five rational functions satisfy the fourteen
shape-B equations of the selected D map, then either none of them involves the second label
coordinate, or none of them involves the first.

If the entry `e` is zero, the first six and the ninth to eleventh shape-B equations are the
shape-A equations of the family `(a, b, c, d, 0)`, and the shape-A elimination applies. If
`e ≠ 0`, the last three and the seventh and eighth equations express all five entries at the
output label `r` through labels free of the first coordinate of `t`. -/
theorem coordFree_of_corrB {ξ : Fin 4 → Fin 3 → Ω}
    (hξ : AlgebraicIndependent k fun j : Fin 4 × Fin 3 ↦ ξ j.1 j.2)
    {ψx ψy ψz ψt ψv ψw ψr : LabelField k →ₐ[k] Ω}
    (hx : IsSubst ψx (ξ 0 0) (ξ 0 1) (ξ 0 2)) (hy : IsSubst ψy (ξ 1 0) (ξ 1 1) (ξ 1 2))
    (hz : IsSubst ψz (ξ 2 0) (ξ 2 1) (ξ 2 2)) (ht : IsSubst ψt (ξ 3 0) (ξ 3 1) (ξ 3 2))
    (hv : IsSubst ψv (ξ 0 0 * ξ 2 0) (ξ 1 1) (ξ 1 2))
    (hw : IsSubst ψw (ξ 3 0 * ξ 0 1 / ξ 1 1) (ξ 3 1 * ξ 1 1) (ξ 2 2))
    (hr : IsSubst ψr (ξ 3 0 * ξ 0 2 / ξ 1 2) (ξ 3 1 * ξ 1 2 / ξ 2 2) (ξ 3 2))
    (f : Fin 5 → LabelField k)
    (h : CorrB (fun i ↦ ψx (f i)) (fun i ↦ ψy (f i)) (fun i ↦ ψz (f i)) (fun i ↦ ψt (f i))
      (fun i ↦ ψx (f i)) (fun i ↦ ψv (f i)) (fun i ↦ ψw (f i)) (fun i ↦ ψr (f i))) :
    (∀ i, f i ∈ CoordFree k 1) ∨ (∀ i, f i ∈ CoordFree k 0) := by
  simp only [CorrB] at h
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14⟩ := h
  by_cases he : f 4 = 0
  · -- `e = 0`: the family `(a, b, c, d, 0)` satisfies the shape-A equations.
    refine coordFree_of_corrA hξ hx hy hz ht hv hw hr f ?_
    simp only [CorrA]
    refine ⟨B1, B2, B3, B4, B5, B6, ?_, ?_, B9, B10, B11, ?_, ?_, ?_⟩ <;> simp [he]
  · -- `e ≠ 0`: every entry is free of the first coordinate.
    right
    have tr := fun j ↦ transcendental_adjoin_compl hξ j
    have ne : ∀ a b, ξ a b ≠ 0 := fun a b ↦ hξ.ne_zero (a, b)
    have chart_r : ∀ {g}, ψr g ∈ Omit k ξ (3, 0) → g ∈ CoordFree k 0 := fun hg ↦
      hr.free0 (by label_mem) (by label_mem)
        (transcendental_div (transcendental_mul (tr (3, 0)) (by label_mem) (ne 0 2))
          (by label_mem) (ne 1 2)) hg
    have hex : ψx (f 4) ≠ 0 := (map_ne_zero ψx).mpr he
    have hev : ψv (f 4) ≠ 0 := (map_ne_zero ψv).mpr he
    have a0 : f 0 ∈ CoordFree k 0 := chart_r (by rw [eq_div_of_mul_eq hex B7]; omit_mem)
    have b0 : f 1 ∈ CoordFree k 0 := chart_r (by rw [eq_div_of_mul_eq hex B8]; omit_mem)
    have c0 : f 2 ∈ CoordFree k 0 := chart_r (by rw [eq_div_of_mul_eq hev B12]; omit_mem)
    have d0 : f 3 ∈ CoordFree k 0 := chart_r (by rw [eq_div_of_mul_eq hev B13]; omit_mem)
    have e0 : f 4 ∈ CoordFree k 0 := chart_r (by rw [eq_div_of_mul_eq hev B14]; omit_mem)
    exact forall_fin5 a0 b0 c0 d0 e0

/-- **Shape C, core elimination.** At a generic input, if four rational functions satisfy the
ten shape-C equations of the selected D map, none of them involves the third label coordinate.
Four of the ten equations suffice: `u₁ w₁ = y₁`, `v₂ = x₂ z₂`, `r₃ v₃ = z₃`, `w₄ = t₄ y₄`. -/
theorem coordFree_of_corrC {ξ : Fin 4 → Fin 3 → Ω}
    (hξ : AlgebraicIndependent k fun j : Fin 4 × Fin 3 ↦ ξ j.1 j.2)
    {ψx ψy ψz ψt ψv ψw ψr : LabelField k →ₐ[k] Ω}
    (hx : IsSubst ψx (ξ 0 0) (ξ 0 1) (ξ 0 2)) (hy : IsSubst ψy (ξ 1 0) (ξ 1 1) (ξ 1 2))
    (hz : IsSubst ψz (ξ 2 0) (ξ 2 1) (ξ 2 2)) (ht : IsSubst ψt (ξ 3 0) (ξ 3 1) (ξ 3 2))
    (hv : IsSubst ψv (ξ 0 0 * ξ 2 0) (ξ 1 1) (ξ 1 2))
    (hw : IsSubst ψw (ξ 3 0 * ξ 0 1 / ξ 1 1) (ξ 3 1 * ξ 1 1) (ξ 2 2))
    (hr : IsSubst ψr (ξ 3 0 * ξ 0 2 / ξ 1 2) (ξ 3 1 * ξ 1 2 / ξ 2 2) (ξ 3 2))
    (f : Fin 4 → LabelField k)
    (h : CorrC (fun i ↦ ψx (f i)) (fun i ↦ ψy (f i)) (fun i ↦ ψz (f i)) (fun i ↦ ψt (f i))
      (fun i ↦ ψx (f i)) (fun i ↦ ψv (f i)) (fun i ↦ ψw (f i)) (fun i ↦ ψr (f i))) :
    ∀ i, f i ∈ CoordFree k 2 := by
  simp only [CorrC] at h
  obtain ⟨C1, -, -, -, C5, -, C7, -, -, C10⟩ := h
  have tr := fun j ↦ transcendental_adjoin_compl hξ j
  have chart_v : ∀ {g}, ψv g ∈ Omit k ξ (1, 2) → g ∈ CoordFree k 2 := fun hg ↦
    mem_coordFree_of_map_mem ψv 2
      (forall_ne2 (by rw [hv.1]; label_mem) (by rw [hv.2.1]; label_mem))
      (by rw [hv.2.2]; exact tr (1, 2)) hg
  have chart_w : ∀ {g}, ψw g ∈ Omit k ξ (2, 2) → g ∈ CoordFree k 2 := fun hg ↦
    mem_coordFree_of_map_mem ψw 2
      (forall_ne2 (by rw [hw.1]; label_mem) (by rw [hw.2.1]; label_mem))
      (by rw [hw.2.2]; exact tr (2, 2)) hg
  have chart_r : ∀ {g}, ψr g ∈ Omit k ξ (3, 2) → g ∈ CoordFree k 2 := fun hg ↦
    mem_coordFree_of_map_mem ψr 2
      (forall_ne2 (by rw [hr.1]; label_mem) (by rw [hr.2.1]; label_mem))
      (by rw [hr.2.2]; exact tr (3, 2)) hg
  have f0 : f 0 ∈ CoordFree k 2 := by
    by_cases h0 : f 0 = 0
    · rw [h0]
      exact zero_mem _
    have hx0 : ψx (f 0) ≠ 0 := (map_ne_zero ψx).mpr h0
    exact chart_w (by rw [eq_div_of_mul_eq hx0 ((mul_comm _ _).trans C1)]; omit_mem)
  have f1 : f 1 ∈ CoordFree k 2 := chart_v (by rw [C5]; omit_mem)
  have f2 : f 2 ∈ CoordFree k 2 := by
    by_cases h2 : f 2 = 0
    · rw [h2]
      exact zero_mem _
    have hv2 : ψv (f 2) ≠ 0 := (map_ne_zero ψv).mpr h2
    exact chart_r (by rw [eq_div_of_mul_eq hv2 C7]; omit_mem)
  have f3 : f 3 ∈ CoordFree k 2 := chart_w (by rw [C10]; omit_mem)
  exact forall_fin4 f0 f1 f2 f3

end Core

section Realization

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- The shared shape-B generator with rational entries `f`, at a label. -/
noncomputable def generatorB (f : Fin 5 → LabelField k) (g : Fin 3 → Ω) :
    Matrix (Fin 3) (Fin 3) Ω :=
  shapeB fun i ↦ ev k g (f i)

/-- The shared shape-C generator with rational entries `f`, at a label. -/
noncomputable def generatorC (f : Fin 4 → LabelField k) (g : Fin 3 → Ω) :
    Matrix (Fin 3) (Fin 3) Ω :=
  shapeC fun i ↦ ev k g (f i)

/-- The shared shape-D generator with rational entries `f`, at a label. -/
noncomputable def generatorD (f : Fin 3 → LabelField k) (g : Fin 3 → Ω) :
    Matrix (Fin 3) (Fin 3) Ω :=
  shapeD fun i ↦ ev k g (f i)

/-- The local equation of the selected D map for the shape-B generator with entries `f`. -/
def RealizesBAt (f : Fin 5 → LabelField k) (q : Quadruple (Fin 3 → Ω)) : Prop :=
  LocalEquation (generatorB f) q.1 q.2.1 q.2.2.1 q.2.2.2
    (SelectedDSlaving.map q).1 (SelectedDSlaving.map q).2.1
    (SelectedDSlaving.map q).2.2.1 (SelectedDSlaving.map q).2.2.2

/-- The local equation of the selected D map for the shape-C generator with entries `f`. -/
def RealizesCAt (f : Fin 4 → LabelField k) (q : Quadruple (Fin 3 → Ω)) : Prop :=
  LocalEquation (generatorC f) q.1 q.2.1 q.2.2.1 q.2.2.2
    (SelectedDSlaving.map q).1 (SelectedDSlaving.map q).2.1
    (SelectedDSlaving.map q).2.2.1 (SelectedDSlaving.map q).2.2.2

/-- The local equation of the selected D map for the shape-D generator with entries `f`. -/
def RealizesDAt (f : Fin 3 → LabelField k) (q : Quadruple (Fin 3 → Ω)) : Prop :=
  LocalEquation (generatorD f) q.1 q.2.1 q.2.2.1 q.2.2.2
    (SelectedDSlaving.map q).1 (SelectedDSlaving.map q).2.1
    (SelectedDSlaving.map q).2.2.1 (SelectedDSlaving.map q).2.2.2

/-- At a generic input the shape-B matrix equation is the fourteen scalar equations between
the substituted entries. -/
theorem realizesBAt_iff {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    (f : Fin 5 → LabelField k) :
    RealizesBAt f q ↔
      CorrB (fun i ↦ subst q.1 hq.labels.1 (f i)) (fun i ↦ subst q.2.1 hq.labels.2.1 (f i))
        (fun i ↦ subst q.2.2.1 hq.labels.2.2.1 (f i))
        (fun i ↦ subst q.2.2.2 hq.labels.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).1 hq.labels.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.1 hq.labels.2.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.2.1 hq.labels.2.2.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.2.2 hq.labels.2.2.2.2.2.2.2 (f i)) := by
  have e : ∀ (g : Fin 3 → Ω) (hg : AlgebraicIndependent k g),
      (fun i ↦ subst g hg (f i)) = fun i ↦ ev k g (f i) :=
    fun g hg ↦ funext fun i ↦ (ev_of_indep hg _).symm
  rw [← localEquation_shapeB_iff]
  simp only [e]
  exact Iff.rfl

/-- At a generic input the shape-C matrix equation is the ten scalar equations between the
substituted entries. -/
theorem realizesCAt_iff {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    (f : Fin 4 → LabelField k) :
    RealizesCAt f q ↔
      CorrC (fun i ↦ subst q.1 hq.labels.1 (f i)) (fun i ↦ subst q.2.1 hq.labels.2.1 (f i))
        (fun i ↦ subst q.2.2.1 hq.labels.2.2.1 (f i))
        (fun i ↦ subst q.2.2.2 hq.labels.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).1 hq.labels.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.1 hq.labels.2.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.2.1 hq.labels.2.2.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.2.2 hq.labels.2.2.2.2.2.2.2 (f i)) := by
  have e : ∀ (g : Fin 3 → Ω) (hg : AlgebraicIndependent k g),
      (fun i ↦ subst g hg (f i)) = fun i ↦ ev k g (f i) :=
    fun g hg ↦ funext fun i ↦ (ev_of_indep hg _).symm
  rw [← localEquation_shapeC_iff]
  simp only [e]
  exact Iff.rfl

/-- **Shape B: no coordinate-complete generator.** If five rational functions of a label
satisfy the shape-B local equation of the selected D map at a generic input, then either none
of them involves the second label coordinate, or none of them involves the first. -/
theorem coordFree_of_realizesBAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 5 → LabelField k} (h : RealizesBAt f q) :
    (∀ i, f i ∈ CoordFree k 1) ∨ (∀ i, f i ∈ CoordFree k 0) :=
  coordFree_of_corrB (ξ := ![q.1, q.2.1, q.2.2.1, q.2.2.2]) hq
    (isSubst_subst q.1 hq.labels.1) (isSubst_subst q.2.1 hq.labels.2.1)
    (isSubst_subst q.2.2.1 hq.labels.2.2.1) (isSubst_subst q.2.2.2 hq.labels.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.1 hq.labels.2.2.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.2.1 hq.labels.2.2.2.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.2.2 hq.labels.2.2.2.2.2.2.2) f
    ((realizesBAt_iff hq f).mp h)

/-- **Shape C: no generator involving the third coordinate.** If four rational functions of a
label satisfy the shape-C local equation of the selected D map at a generic input, none of
them involves the third label coordinate. -/
theorem coordFree_of_realizesCAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 4 → LabelField k} (h : RealizesCAt f q) : ∀ i, f i ∈ CoordFree k 2 :=
  coordFree_of_corrC (ξ := ![q.1, q.2.1, q.2.2.1, q.2.2.2]) hq
    (isSubst_subst q.1 hq.labels.1) (isSubst_subst q.2.1 hq.labels.2.1)
    (isSubst_subst q.2.2.1 hq.labels.2.2.1) (isSubst_subst q.2.2.2 hq.labels.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.1 hq.labels.2.2.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.2.1 hq.labels.2.2.2.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.2.2 hq.labels.2.2.2.2.2.2.2) f
    ((realizesCAt_iff hq f).mp h)

/-- A family all of whose members avoid one label coordinate does not generate the field of
rational functions of the label. -/
theorem adjoin_ne_top_of_coordFree {ι : Type*} {f : ι → LabelField k} (l : Fin 3)
    (hf : ∀ i, f i ∈ CoordFree k l) : IntermediateField.adjoin k (Set.range f) ≠ ⊤ := by
  intro htop
  refine coordFree_ne_top k l (top_le_iff.mp (htop ▸ ?_))
  exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)

open Algebra in
/-- Such a family generates a field of transcendence degree at most two. -/
theorem trdeg_le_two_of_coordFree {ι : Type*} {f : ι → LabelField k} (l : Fin 3)
    (hf : ∀ i, f i ∈ CoordFree k l) :
    trdeg k (IntermediateField.adjoin k (Set.range f)) ≤ 2 := by
  have hle : IntermediateField.adjoin k (Set.range f) ≤ CoordFree k l :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact hf j)
  rw [← trdeg_coordFree k l]
  exact trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)

/-- **Shape B: not birational.** -/
theorem adjoin_ne_top_of_realizesBAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 5 → LabelField k} (h : RealizesBAt f q) :
    IntermediateField.adjoin k (Set.range f) ≠ ⊤ := by
  rcases coordFree_of_realizesBAt hq h with hf | hf
  exacts [adjoin_ne_top_of_coordFree 1 hf, adjoin_ne_top_of_coordFree 0 hf]

open Algebra in
/-- **Shape B: transcendence degree at most two.** -/
theorem trdeg_le_two_of_realizesBAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 5 → LabelField k} (h : RealizesBAt f q) :
    trdeg k (IntermediateField.adjoin k (Set.range f)) ≤ 2 := by
  rcases coordFree_of_realizesBAt hq h with hf | hf
  exacts [trdeg_le_two_of_coordFree 1 hf, trdeg_le_two_of_coordFree 0 hf]

/-- **Shape C: not birational.** -/
theorem adjoin_ne_top_of_realizesCAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 4 → LabelField k} (h : RealizesCAt f q) :
    IntermediateField.adjoin k (Set.range f) ≠ ⊤ :=
  adjoin_ne_top_of_coordFree 2 (coordFree_of_realizesCAt hq h)

open Algebra in
/-- **Shape C: transcendence degree at most two.** -/
theorem trdeg_le_two_of_realizesCAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 4 → LabelField k} (h : RealizesCAt f q) :
    trdeg k (IntermediateField.adjoin k (Set.range f)) ≤ 2 :=
  trdeg_le_two_of_coordFree 2 (coordFree_of_realizesCAt hq h)

/-- A shape-B family satisfying the equation: `a = 1`, `c = p₁`, the other entries zero. -/
noncomputable def controlB (k : Type*) [Field k] : Fin 5 → LabelField k :=
  ![1, 0, coord k 0, 0, 0]

/-- **Shape B: local-existence control.** -/
theorem realizesBAt_controlB {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q) :
    RealizesBAt (controlB k) q := by
  rw [realizesBAt_iff hq]
  simp [CorrB, controlB, subst_coord, SelectedDSlaving.map]

/-- A shape-C family whose entries have transcendence degree exactly two: `(0, p₁, 0, p₂)`. -/
noncomputable def sharpC (k : Type*) [Field k] : Fin 4 → LabelField k :=
  ![0, coord k 0, 0, coord k 1]

/-- **Shape C: the bound two is attained.** The family `sharpC` satisfies the shape-C local
equation of the selected D map at every generic input. -/
theorem realizesCAt_sharpC {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q) :
    RealizesCAt (sharpC k) q := by
  have hy1 : q.2.1 1 ≠ 0 := hq.ne_zero (1, 1)
  rw [realizesCAt_iff hq]
  simp [CorrC, sharpC, subst_coord, SelectedDSlaving.map]
  field_simp

theorem adjoin_sharpC (k : Type*) [Field k] :
    IntermediateField.adjoin k (Set.range (sharpC k)) = CoordFree k 2 := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨0, by decide, rfl⟩
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨1, by decide, rfl⟩
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    fin_cases l
    · exact IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
    · exact absurd rfl hl

open Algebra in
theorem trdeg_sharpC (k : Type*) [Field k] :
    trdeg k (IntermediateField.adjoin k (Set.range (sharpC k))) = 2 := by
  rw [adjoin_sharpC, trdeg_coordFree]

theorem generatorD_coord {g : Fin 3 → Ω} (hg : AlgebraicIndependent k g) :
    generatorD (coord k) g = shapeD g := by
  unfold generatorD
  congr 1
  funext i
  rw [ev_of_indep hg, subst_coord]

/-- **Shape D: the tautological family realizes the selected D map.** The shape-D family whose
entries are the three coordinate functions of the label satisfies the local equation at every
generic input. This is the published shape-D origin of the map
(`SelectedDSlaving.localEquation`), read as an identity of rational functions. -/
theorem realizesDAt_coord {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q) :
    RealizesDAt (coord k) q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq.labels
  have h := SelectedDSlaving.localEquation q hq.regular
  unfold RealizesDAt
  unfold LocalEquation at h ⊢
  rw [generatorD_coord h1, generatorD_coord h2, generatorD_coord h3, generatorD_coord h4,
    generatorD_coord h5, generatorD_coord h6, generatorD_coord h7, generatorD_coord h8]
  exact h

end Realization

section Canonical

variable (k : Type*) [Field k]

/-- **Selected D has no birational shape-B generator.** Over any field there are no five
rational functions of a label which satisfy the shape-B local equation of the selected D map
as an identity of rational functions in the twelve input coordinates and generate
`k(p₁, p₂, p₃)`. -/
theorem not_exists_birational_shapeB : ¬ ∃ f : Fin 5 → LabelField k,
    RealizesBAt f (genericInput k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤ := by
  rintro ⟨f, h, htop⟩
  exact adjoin_ne_top_of_realizesBAt (generic_genericInput k) h htop

/-- **Selected D has no birational shape-C generator.** -/
theorem not_exists_birational_shapeC : ¬ ∃ f : Fin 4 → LabelField k,
    RealizesCAt f (genericInput k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤ := by
  rintro ⟨f, h, htop⟩
  exact adjoin_ne_top_of_realizesCAt (generic_genericInput k) h htop

/-- **Selected D has a birational shape-D generator.** The tautological shape-D family
satisfies the local equation as an identity of rational functions in the twelve input
coordinates, and its entries generate `k(p₁, p₂, p₃)`. So the answer to the birational question
for an arbitrary 3×3 generator of the selected D map is positive. -/
theorem exists_birational_shapeD : ∃ f : Fin 3 → LabelField k,
    RealizesDAt f (genericInput k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤ :=
  ⟨coord k, realizesDAt_coord (generic_genericInput k), adjoin_coord k⟩

end Canonical

end IntegrableSystems.Simplex.GenericOtherShapes.SelectedD
