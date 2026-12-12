module

public import IntegrableSystems.Simplex.TrackT.SelectedDSlaving
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The selected D map has no generically faithful rational shape-A generator

Question: `docs/conjectures/forigin-generic-shape-a-handoff.md`. The map is the selected D
four-simplex map of Chirkov–Konstantinou-Rizos, arXiv:2403.17070, Proposition 4.6
(`SelectedDSlaving.map`), and the equations are the fourteen shape-A equations
`LocalTetrahedron3x3.CorrA`.

Let `k` be any field and let `a, b, c, d, e` be rational functions of one label
`p = (p₁, p₂, p₃)`, that is, elements of `LabelField k = k(p₁, p₂, p₃)`. Poles are allowed.
The local equation is imposed as an identity of rational functions of the twelve input
coordinates: it is evaluated at a *generic input* `q = (x, y, z, t)`, a point with twelve
coordinates algebraically independent over `k` in some extension field (`Generic`), for example
the tautological point of `k(x, y, z, t)` (`genericInput`). At such an input all eight labels
`x, y, z, t, u, v, w, r` are algebraically independent triples (`Generic.labels`), so each entry
can be substituted at each label, and `RealizesAt` is the matrix equation between the
substituted blocks.

Main results, for every field `k`, with no invertibility or uniqueness assumption and with
every identically-zero branch included:

* `coordFree_of_realizesAt`: either all five entries lie in `k(p₁, p₃)`, or all five lie in
  `k(p₂, p₃)`.
* `adjoin_ne_top_of_realizesAt`, `not_exists_birational_shapeA`: hence
  `k(a, b, c, d, e) ≠ k(p₁, p₂, p₃)`.
* `trdeg_le_two_of_realizesAt`: the entries generate a field of transcendence degree at most 2.
* `realizesAt_sharpFamily`, `trdeg_sharpFamily`: the family `(1, 0, p₁, 0, p₃)` satisfies the
  equation generically, so the bound 2 is attained.
* `realizesAt_secondFamily`: so does `(p₂, 0, 0, 0, 0)`, so both alternatives of the first
  result occur.

Scope. This concerns literal shape A, the prescribed embeddings of `LocalTetrahedron3x3`, one
shared generator, and rational dependence on the label. The step from an identity on a
nonempty Zariski-open set of points of `k¹²` to the identity of rational functions used here
is in `SelectedDGenericShapeAPointwise.lean`. Other matrix shapes, other embeddings and
non-rational families are not covered, and F-ORIGIN is not settled.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SelectedDGenericShapeA

open IntegrableSystems.Simplex.TrackT
open LocalTetrahedron3x3
open MvPolynomial

section FieldLemmas

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- If `h ∈ G(γ) ∩ N` with `G ≤ N` and `γ` transcendental over `N`, then `h ∈ G`. -/
theorem mem_of_mem_adjoin_simple {G N : IntermediateField k Ω} (hGN : G ≤ N) {γ : Ω}
    (hγ : Transcendental N γ) {h : Ω} (hN : h ∈ N)
    (hG : h ∈ IntermediateField.adjoin G {γ}) : h ∈ G := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff G h).mp hG
  by_cases hQ : Polynomial.aeval γ Q = 0
  · simp [hQ]
  let ι : G →+* N := (IntermediateField.inclusion hGN).toRingHom
  have hev : ∀ R : Polynomial G, Polynomial.aeval γ (R.map ι) = Polynomial.aeval γ R := by
    intro R
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
    rfl
  have key : Polynomial.aeval γ (P.map ι - Polynomial.C ⟨_, hN⟩ * Q.map ι) = 0 := by
    rw [map_sub, map_mul, hev, hev, Polynomial.aeval_C]
    change _ - (Polynomial.aeval γ P / Polynomial.aeval γ Q) * _ = 0
    field_simp
    ring
  have hzero := transcendental_iff.mp hγ _ key
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ (by simp [h0])
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ0 (Polynomial.ext (by simpa using hcon))
  have hc := congrArg (fun R ↦ ((R.coeff n : N) : Ω)) hzero
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Polynomial.coeff_zero] at hc
  have hn' : ((Q.coeff n : G) : Ω) ≠ 0 := by simpa using hn
  have hc' : ((P.coeff n : G) : Ω) -
      Polynomial.aeval γ P / Polynomial.aeval γ Q * ((Q.coeff n : G) : Ω) = 0 := hc
  have : Polynomial.aeval γ P / Polynomial.aeval γ Q =
      ((P.coeff n / Q.coeff n : G) : Ω) := by
    push_cast
    rw [eq_div_iff hn']
    linear_combination -hc'
  rw [this]
  exact (P.coeff n / Q.coeff n).2

/-- Two algebra maps that agree on a generating set agree on the generated subfield. -/
theorem eq_of_mem_adjoin {F : Type*} [Field F] [Algebra k F] (ψ₁ ψ₂ : F →ₐ[k] Ω) {S : Set F}
    (hS : ∀ s ∈ S, ψ₁ s = ψ₂ s) {f : F} (hf : f ∈ IntermediateField.adjoin k S) :
    ψ₁ f = ψ₂ f := by
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => rw [ψ₁.commutes, ψ₂.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- An algebra map sends a generated subfield into any subfield containing the images
of the generators. -/
theorem map_mem_of_mem_adjoin {F : Type*} [Field F] [Algebra k F] (ψ : F →ₐ[k] Ω) {S : Set F}
    {N : IntermediateField k Ω} (hS : ∀ s ∈ S, ψ s ∈ N) {f : F}
    (hf : f ∈ IntermediateField.adjoin k S) : ψ f ∈ N := by
  have hle : (IntermediateField.adjoin k S).map ψ ≤ N := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    exact hS s hs
  exact hle ⟨f, hf, rfl⟩

/-- A transcendental element stays transcendental after multiplication by a nonzero
element of the base field. -/
theorem transcendental_mul {N : IntermediateField k Ω} {γ c : Ω} (hγ : Transcendental N γ)
    (hc : c ∈ N) (hc0 : c ≠ 0) : Transcendental N (γ * c) := by
  intro halg
  apply hγ
  have h := halg.mul (isAlgebraic_algebraMap (⟨c⁻¹, inv_mem hc⟩ : N))
  have he : γ * c * algebraMap N Ω ⟨c⁻¹, inv_mem hc⟩ = γ := by
    change γ * c * c⁻¹ = γ
    field_simp
  rwa [he] at h

/-- Division by a nonzero element of the base field preserves transcendence. -/
theorem transcendental_div {N : IntermediateField k Ω} {γ c : Ω} (hγ : Transcendental N γ)
    (hc : c ∈ N) (hc0 : c ≠ 0) : Transcendental N (γ / c) := by
  rw [div_eq_mul_inv]
  exact transcendental_mul hγ (inv_mem hc) (inv_ne_zero hc0)

/-- A nonzero element of the base field divided by a transcendental element is
transcendental. -/
theorem transcendental_div' {N : IntermediateField k Ω} {γ c : Ω} (hγ : Transcendental N γ)
    (hc : c ∈ N) (hc0 : c ≠ 0) : Transcendental N (c / γ) := by
  have h : Transcendental N γ⁻¹ := fun halg ↦ hγ (IsAlgebraic.inv_iff.mp halg)
  rw [div_eq_mul_inv, mul_comm]
  exact transcendental_mul h hc hc0

/-- A transcendental element does not lie in the base field. -/
theorem notMem_of_transcendental {N : IntermediateField k Ω} {γ : Ω}
    (hγ : Transcendental N γ) : γ ∉ N :=
  fun h ↦ hγ (isAlgebraic_algebraMap (⟨γ, h⟩ : N))

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- In an algebraically independent family, each member is transcendental over the subfield
generated by the others. -/
theorem transcendental_adjoin_compl {ι : Type*} {ξ : ι → Ω} (hξ : AlgebraicIndependent k ξ)
    (j : ι) : Transcendental (IntermediateField.adjoin k (ξ '' {j}ᶜ)) (ξ j) := by
  have h := hξ.transcendental_adjoin (s := {j}ᶜ) (i := j) (by simp)
  intro halg
  exact h ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k (ξ '' {j}ᶜ))
    (IntermediateField.adjoin k (ξ '' {j}ᶜ)) Ω).mpr halg)

/-- Transcendence over a subfield passes to every subalgebra generated inside it. -/
theorem transcendental_algebraAdjoin {N : IntermediateField k Ω} {S : Set Ω} (hS : S ⊆ N)
    {γ : Ω} (hγ : Transcendental N γ) : Transcendental (Algebra.adjoin k S) γ :=
  Transcendental.of_tower_top_of_subalgebra_le (B := N.toSubalgebra) (Algebra.adjoin_le hS) hγ

/-- Three elements forming a transcendence tower are algebraically independent. -/
theorem algebraicIndependent_fin3 {g : Fin 3 → Ω} {N₀ N₁ N₂ : IntermediateField k Ω}
    (h2 : Transcendental N₂ (g 2)) (h1 : Transcendental N₁ (g 1)) (h21 : g 2 ∈ N₁)
    (h0 : Transcendental N₀ (g 0)) (h10 : g 1 ∈ N₀) (h20 : g 2 ∈ N₀) :
    AlgebraicIndependent k g := by
  have e0 : AlgebraicIndepOn k g (∅ : Set (Fin 3)) := algebraicIndependent_empty_type
  have e1 : AlgebraicIndepOn k g {2} := by
    have := e0.insert (i := 2) (transcendental_algebraAdjoin (N := N₂) (by simp) h2)
    simpa using this
  have e2 : AlgebraicIndepOn k g {1, 2} :=
    e1.insert (transcendental_algebraAdjoin (N := N₁) (by simpa using h21) h1)
  have e3 : AlgebraicIndepOn k g {0, 1, 2} :=
    e2.insert (transcendental_algebraAdjoin (N := N₀) (by
      rintro _ ⟨i, hi, rfl⟩
      rcases hi with rfl | rfl
      exacts [h10, h20]) h0)
  have hu : ({0, 1, 2} : Set (Fin 3)) = Set.univ := by
    ext i
    fin_cases i <;> simp
  rw [hu] at e3
  exact AlgebraicIndepOn.univ.mp e3

theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  fin_cases i
  exacts [h0, h1, h2]

theorem forall_ne0 {P : Fin 3 → Prop} (h1 : P 1) (h2 : P 2) : ∀ l, l ≠ 0 → P l := by
  intro l hl
  fin_cases l
  exacts [absurd rfl hl, h1, h2]

theorem forall_ne1 {P : Fin 3 → Prop} (h0 : P 0) (h2 : P 2) : ∀ l, l ≠ 1 → P l := by
  intro l hl
  fin_cases l
  exacts [h0, absurd rfl hl, h2]

theorem forall_fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

end FieldLemmas

section LabelField

variable (k : Type*) [Field k]

/-- The field `k(p₁, p₂, p₃)` of rational functions in the three coordinates of one label. -/
abbrev LabelField : Type _ := FractionRing (MvPolynomial (Fin 3) k)

/-- The coordinate function `pᵢ₊₁` of a label, as a rational function. -/
noncomputable def coord (i : Fin 3) : LabelField k :=
  algebraMap (MvPolynomial (Fin 3) k) (LabelField k) (X i)

/-- The rational functions that do not involve coordinate `i`: the subfield generated by the
other two coordinate functions. -/
noncomputable def CoordFree (i : Fin 3) : IntermediateField k (LabelField k) :=
  IntermediateField.adjoin k (coord k '' {i}ᶜ)

theorem aeval_coord (p : MvPolynomial (Fin 3) k) :
    aeval (coord k) p = algebraMap (MvPolynomial (Fin 3) k) (LabelField k) p := by
  have h := MvPolynomial.aeval_unique
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin 3) k) (LabelField k))
  exact (DFunLike.congr_fun h p).symm

/-- The three coordinate functions generate the whole field of rational functions. -/
theorem adjoin_coord : IntermediateField.adjoin k (Set.range (coord k)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨n, d, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 3) k) z
  exact (IntermediateField.mem_adjoin_range_iff k (coord k) _).mpr
    ⟨n, d, by rw [aeval_coord, aeval_coord]⟩

theorem algebraicIndependent_coord : AlgebraicIndependent k (coord k) :=
  (MvPolynomial.algebraicIndependent_X (Fin 3) k).map'
    (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin 3) k) (LabelField k))
    (IsFractionRing.injective _ _)

/-- Coordinate `i` is not a rational function of the other two coordinates. -/
theorem coord_notMem_coordFree (i : Fin 3) : coord k i ∉ CoordFree k i :=
  notMem_of_transcendental (transcendental_adjoin_compl (algebraicIndependent_coord k) i)

theorem coordFree_ne_top (i : Fin 3) : CoordFree k i ≠ ⊤ :=
  fun h ↦ coord_notMem_coordFree k i (h ▸ IntermediateField.mem_top)

open Algebra in
/-- The rational functions of two of the three coordinates have transcendence degree two. -/
theorem trdeg_coordFree (i : Fin 3) : trdeg k (CoordFree k i) = 2 := by
  have hx : AlgebraicIndependent k (fun l : ({i}ᶜ : Set (Fin 3)) ↦ coord k l) :=
    (algebraicIndependent_coord k).comp _ Subtype.val_injective
  have h1 : trdeg k (CoordFree k i) =
      trdeg k (FractionRing (MvPolynomial ({i}ᶜ : Set (Fin 3)) k)) := by
    rw [CoordFree, Set.image_eq_range]
    exact hx.aevalEquivField.trdeg_eq.symm
  have : Algebra.IsAlgebraic (MvPolynomial ({i}ᶜ : Set (Fin 3)) k)
      (FractionRing (MvPolynomial ({i}ᶜ : Set (Fin 3)) k)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial ({i}ᶜ : Set (Fin 3)) k))
  have h2 := trdeg_add_eq k (MvPolynomial ({i}ᶜ : Set (Fin 3)) k)
    (A := FractionRing (MvPolynomial ({i}ᶜ : Set (Fin 3)) k))
  rw [trdeg_eq_zero (R := MvPolynomial ({i}ᶜ : Set (Fin 3)) k), add_zero,
    MvPolynomial.trdeg_of_isDomain] at h2
  rw [h1, ← h2, Cardinal.mk_fintype]
  have hc : Fintype.card ({i}ᶜ : Set (Fin 3)) = 2 := by
    fin_cases i <;> rfl
  simp [hc]

variable {k} {Ω : Type*} [Field Ω] [Algebra k Ω]

theorem map_mem (ψ : LabelField k →ₐ[k] Ω) {N : IntermediateField k Ω}
    (hN : ∀ l, ψ (coord k l) ∈ N) (f : LabelField k) : ψ f ∈ N :=
  map_mem_of_mem_adjoin ψ (S := Set.range (coord k)) (by rintro _ ⟨l, rfl⟩; exact hN l)
    (by rw [adjoin_coord]; trivial)

theorem map_mem_of_coordFree (ψ : LabelField k →ₐ[k] Ω) (i : Fin 3)
    {N : IntermediateField k Ω} (hN : ∀ l, l ≠ i → ψ (coord k l) ∈ N) {f : LabelField k}
    (hf : f ∈ CoordFree k i) : ψ f ∈ N :=
  map_mem_of_mem_adjoin ψ (by rintro _ ⟨l, hl, rfl⟩; exact hN l hl) hf

theorem eq_on_coordFree (ψ₁ ψ₂ : LabelField k →ₐ[k] Ω) (i : Fin 3)
    (h : ∀ l, l ≠ i → ψ₁ (coord k l) = ψ₂ (coord k l)) {f : LabelField k}
    (hf : f ∈ CoordFree k i) : ψ₁ f = ψ₂ f :=
  eq_of_mem_adjoin ψ₁ ψ₂ (by rintro _ ⟨l, hl, rfl⟩; exact h l hl) hf

/-- The elimination step. Let `ψ` substitute a label whose coordinates other than the `i`-th
lie in a subfield `N`, while the `i`-th is transcendental over `N`. A rational function whose
substituted value lies in `N` does not involve coordinate `i`. -/
theorem mem_coordFree_of_map_mem (ψ : LabelField k →ₐ[k] Ω) (i : Fin 3)
    {N : IntermediateField k Ω} (hN : ∀ l, l ≠ i → ψ (coord k l) ∈ N)
    (hi : Transcendental N (ψ (coord k i))) {f : LabelField k} (hf : ψ f ∈ N) :
    f ∈ CoordFree k i := by
  set G : IntermediateField k Ω := IntermediateField.adjoin k (ψ '' (coord k '' {i}ᶜ)) with hG
  have hGN : G ≤ N := by
    rw [hG, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact hN l hl
  have hmem : ψ f ∈ IntermediateField.adjoin G {ψ (coord k i)} := by
    have h1 : ψ f ∈ (IntermediateField.adjoin k (Set.range (coord k))).map ψ :=
      ⟨f, by rw [adjoin_coord]; trivial, rfl⟩
    have h2 : ψ '' Set.range (coord k) = ψ '' (coord k '' {i}ᶜ) ∪ {ψ (coord k i)} := by
      ext w
      constructor
      · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
        by_cases hl : l = i
        · exact Or.inr (by rw [hl]; rfl)
        · exact Or.inl ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨l, -, rfl⟩, rfl⟩ | rfl)
        · exact ⟨_, ⟨l, rfl⟩, rfl⟩
        · exact ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [IntermediateField.adjoin_map, h2, ← IntermediateField.adjoin_adjoin_left] at h1
    exact (IntermediateField.mem_restrictScalars k).mp h1
  have hfG : ψ f ∈ (CoordFree k i).map ψ := by
    rw [CoordFree, IntermediateField.adjoin_map]
    exact mem_of_mem_adjoin_simple hGN hi hf hmem
  obtain ⟨f', hf', he⟩ := hfG
  exact ψ.toRingHom.injective he ▸ hf'

/-- `ψ` is the substitution of the label `(g₀, g₁, g₂)` into rational functions. -/
def IsSubst (ψ : LabelField k →ₐ[k] Ω) (g₀ g₁ g₂ : Ω) : Prop :=
  ψ (coord k 0) = g₀ ∧ ψ (coord k 1) = g₁ ∧ ψ (coord k 2) = g₂

namespace IsSubst

variable {ψ ψ' : LabelField k →ₐ[k] Ω} {g₀ g₀' g₁ g₂ : Ω} {N : IntermediateField k Ω}
  {f : LabelField k}

theorem mem (h : IsSubst ψ g₀ g₁ g₂) (h0 : g₀ ∈ N) (h1 : g₁ ∈ N) (h2 : g₂ ∈ N)
    (f : LabelField k) : ψ f ∈ N :=
  map_mem ψ (forall_fin3 (by rw [h.1]; exact h0) (by rw [h.2.1]; exact h1)
    (by rw [h.2.2]; exact h2)) f

theorem mem_of_free0 (h : IsSubst ψ g₀ g₁ g₂) (h1 : g₁ ∈ N) (h2 : g₂ ∈ N)
    (hf : f ∈ CoordFree k 0) : ψ f ∈ N :=
  map_mem_of_coordFree ψ 0 (forall_ne0 (by rw [h.2.1]; exact h1) (by rw [h.2.2]; exact h2)) hf

theorem free0 (h : IsSubst ψ g₀ g₁ g₂) (h1 : g₁ ∈ N) (h2 : g₂ ∈ N)
    (htr : Transcendental N g₀) (hf : ψ f ∈ N) : f ∈ CoordFree k 0 :=
  mem_coordFree_of_map_mem ψ 0
    (forall_ne0 (by rw [h.2.1]; exact h1) (by rw [h.2.2]; exact h2))
    (by rw [h.1]; exact htr) hf

theorem free1 (h : IsSubst ψ g₀ g₁ g₂) (h0 : g₀ ∈ N) (h2 : g₂ ∈ N)
    (htr : Transcendental N g₁) (hf : ψ f ∈ N) : f ∈ CoordFree k 1 :=
  mem_coordFree_of_map_mem ψ 1
    (forall_ne1 (by rw [h.1]; exact h0) (by rw [h.2.2]; exact h2))
    (by rw [h.2.1]; exact htr) hf

theorem eq_of_free0 (h : IsSubst ψ g₀ g₁ g₂) (h' : IsSubst ψ' g₀' g₁ g₂)
    (hf : f ∈ CoordFree k 0) : ψ f = ψ' f :=
  eq_on_coordFree ψ ψ' 0
    (forall_ne0 (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)) hf

end IsSubst

end LabelField

section Core

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- The subfield generated by all twelve input coordinates except coordinate `j`. -/
noncomputable def Omit (k : Type*) [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]
    (ξ : Fin 4 → Fin 3 → Ω) (j : Fin 4 × Fin 3) : IntermediateField k Ω :=
  IntermediateField.adjoin k ((fun j : Fin 4 × Fin 3 ↦ ξ j.1 j.2) '' {j}ᶜ)

theorem mem_omit (ξ : Fin 4 → Fin 3 → Ω) (j : Fin 4 × Fin 3) (a : Fin 4) (b : Fin 3)
    (h : (a, b) ≠ j) : ξ a b ∈ Omit k ξ j :=
  IntermediateField.subset_adjoin _ _ ⟨(a, b), h, rfl⟩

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

/-- **Core elimination.** At a generic input `(x, y, z, t) = (ξ 0, ξ 1, ξ 2, ξ 3)`, let the
seven maps substitute the input labels and the selected D output labels
`v = (x₁z₁, y₂, y₃)`, `w = (t₁x₂/y₂, t₂y₂, z₃)`, `r = (t₁x₃/y₃, t₂y₃/z₃, t₃)`; the output `u`
is `x`. If five rational functions satisfy the fourteen shape-A equations there, then either
none of them involves the second label coordinate, or none of them involves the first.
Zero entries and singular generators are allowed.

The branches are: `e ≠ 0`; `e = 0` and `a = 0`; `e = 0`, `a ≠ 0` and (`c = 0` or `b ≠ 0`);
`e = 0`, `a ≠ 0`, `b = 0` and `c ≠ 0`. The third gives independence of the first coordinate,
the others of the second. -/
theorem coordFree_of_corrA {ξ : Fin 4 → Fin 3 → Ω}
    (hξ : AlgebraicIndependent k fun j : Fin 4 × Fin 3 ↦ ξ j.1 j.2)
    {ψx ψy ψz ψt ψv ψw ψr : LabelField k →ₐ[k] Ω}
    (hx : IsSubst ψx (ξ 0 0) (ξ 0 1) (ξ 0 2)) (hy : IsSubst ψy (ξ 1 0) (ξ 1 1) (ξ 1 2))
    (hz : IsSubst ψz (ξ 2 0) (ξ 2 1) (ξ 2 2)) (ht : IsSubst ψt (ξ 3 0) (ξ 3 1) (ξ 3 2))
    (hv : IsSubst ψv (ξ 0 0 * ξ 2 0) (ξ 1 1) (ξ 1 2))
    (hw : IsSubst ψw (ξ 3 0 * ξ 0 1 / ξ 1 1) (ξ 3 1 * ξ 1 1) (ξ 2 2))
    (hr : IsSubst ψr (ξ 3 0 * ξ 0 2 / ξ 1 2) (ξ 3 1 * ξ 1 2 / ξ 2 2) (ξ 3 2))
    (f : Fin 5 → LabelField k)
    (h : CorrA (fun i ↦ ψx (f i)) (fun i ↦ ψy (f i)) (fun i ↦ ψz (f i)) (fun i ↦ ψt (f i))
      (fun i ↦ ψx (f i)) (fun i ↦ ψv (f i)) (fun i ↦ ψw (f i)) (fun i ↦ ψr (f i))) :
    (∀ i, f i ∈ CoordFree k 1) ∨ (∀ i, f i ∈ CoordFree k 0) := by
  simp only [CorrA] at h
  obtain ⟨E1, E2, E3, E4, -, -, E7, E8, E9, E10, E11, E12, E13, E14⟩ := h
  have tr := fun j ↦ transcendental_adjoin_compl hξ j
  have ne : ∀ a b, ξ a b ≠ 0 := fun a b ↦ hξ.ne_zero (a, b)
  -- The six elimination charts.
  have chart_r : ∀ {g}, ψr g ∈ Omit k ξ (2, 2) → g ∈ CoordFree k 1 := fun hg ↦
    hr.free1 (by label_mem) (by label_mem)
      (transcendental_div' (tr (2, 2)) (by label_mem) (mul_ne_zero (ne 3 1) (ne 1 2))) hg
  have chart_z : ∀ {g}, ψz g ∈ Omit k ξ (2, 1) → g ∈ CoordFree k 1 := fun hg ↦
    hz.free1 (by label_mem) (by label_mem) (tr (2, 1)) hg
  have chart_w1 : ∀ {g}, ψw g ∈ Omit k ξ (3, 1) → g ∈ CoordFree k 1 := fun hg ↦
    hw.free1 (by label_mem) (by label_mem)
      (transcendental_mul (tr (3, 1)) (by label_mem) (ne 1 1)) hg
  have chart_v : ∀ {g}, ψv g ∈ Omit k ξ (1, 1) → g ∈ CoordFree k 1 := fun hg ↦
    hv.free1 (by label_mem) (by label_mem) (tr (1, 1)) hg
  have chart_y : ∀ {g}, ψy g ∈ Omit k ξ (1, 0) → g ∈ CoordFree k 0 := fun hg ↦
    hy.free0 (by label_mem) (by label_mem) (tr (1, 0)) hg
  have chart_w0 : ∀ {g}, ψw g ∈ Omit k ξ (3, 0) → g ∈ CoordFree k 0 := fun hg ↦
    hw.free0 (by label_mem) (by label_mem)
      (transcendental_div (transcendental_mul (tr (3, 0)) (by label_mem) (ne 0 1))
        (by label_mem) (ne 1 1)) hg
  -- The lower-right entry `d`, from the eleventh equation alone.
  have d_free0 : f 3 ≠ 0 → f 3 ∈ CoordFree k 0 := fun hd ↦ chart_y (by
    have hzd : ψz (f 3) ≠ 0 := (map_ne_zero ψz).mpr hd
    rw [eq_div_of_mul_eq hzd E11.symm]
    omit_mem)
  have d_free1 : f 3 ∈ CoordFree k 1 := by
    by_cases hd : f 3 = 0
    · rw [hd]
      exact zero_mem _
    have hyd : ψy (f 3) ≠ 0 := (map_ne_zero ψy).mpr hd
    have hvy : ψv (f 3) = ψy (f 3) := hv.eq_of_free0 hy (d_free0 hd)
    have hwz : ψz (f 3) = ψw (f 3) := by
      rw [hvy] at E11
      exact (mul_left_cancel₀ hyd E11).symm
    exact chart_z (by rw [hwz]; omit_mem)
  by_cases he : f 4 = 0
  swap
  · -- `e ≠ 0`: every entry is free of the second coordinate.
    left
    have hex : ψx (f 4) ≠ 0 := (map_ne_zero ψx).mpr he
    have hev : ψv (f 4) ≠ 0 := (map_ne_zero ψv).mpr he
    have het : ψt (f 4) ≠ 0 := (map_ne_zero ψt).mpr he
    have a1 : f 0 ∈ CoordFree k 1 := chart_r (by rw [mul_right_cancel₀ hex E7]; omit_mem)
    have b1 : f 1 ∈ CoordFree k 1 := chart_r (by rw [eq_div_of_mul_eq hex E8]; omit_mem)
    have c1 : f 2 ∈ CoordFree k 1 := chart_r (by rw [eq_div_of_mul_eq hev E12]; omit_mem)
    have d1 : f 3 ∈ CoordFree k 1 := chart_r (by rw [eq_div_of_mul_eq hev E13]; omit_mem)
    have e1 : f 4 ∈ CoordFree k 1 := chart_z (by
      rw [eq_div_of_mul_eq het (show ψz (f 4) * ψt (f 4) = ψr (f 4) * ψw (f 4) by
        rw [E14, mul_comm])]
      omit_mem)
    exact forall_fin5 a1 b1 c1 d1 e1
  have e0 : f 4 ∈ CoordFree k 0 := by rw [he]; exact zero_mem _
  have e1 : f 4 ∈ CoordFree k 1 := by rw [he]; exact zero_mem _
  by_cases ha : f 0 = 0
  · -- `e = 0` and `a = 0`: free of the second coordinate.
    left
    have hxa : ψx (f 0) = 0 := by rw [ha, map_zero]
    have b1 : f 1 ∈ CoordFree k 1 := by
      by_cases hb : f 1 = 0
      · rw [hb]
        exact zero_mem _
      have hxb : ψx (f 1) ≠ 0 := (map_ne_zero ψx).mpr hb
      have E3' : ψw (f 1) * ψx (f 1) = ψy (f 1) := by rw [← E3, hxa]; ring
      exact chart_w1 (by rw [eq_div_of_mul_eq hxb E3']; omit_mem)
    have c1 : f 2 ∈ CoordFree k 1 := chart_v (by
      rw [E9, hxa, zero_mul, zero_mul, add_zero]
      omit_mem)
    exact forall_fin5 (by rw [ha]; exact zero_mem _) b1 c1 d_free1 e1
  · have hxa : ψx (f 0) ≠ 0 := (map_ne_zero ψx).mpr ha
    have hvya : ψv (f 0) = ψy (f 0) := mul_left_cancel₀ hxa E1
    have a0 : f 0 ∈ CoordFree k 0 := chart_y (by rw [← hvya]; omit_mem)
    have b0 : f 1 ∈ CoordFree k 0 := chart_y (by rw [← E3]; omit_mem)
    have d0 : f 3 ∈ CoordFree k 0 := by
      by_cases hd : f 3 = 0
      · rw [hd]
        exact zero_mem _
      · exact d_free0 hd
    by_cases hc : f 2 = 0
    · -- `e = 0`, `a ≠ 0`, `c = 0`: free of the first coordinate.
      right
      exact forall_fin5 a0 b0 (by rw [hc]; exact zero_mem _) d0 e0
    by_cases hb : f 1 = 0
    · -- `e = 0`, `a ≠ 0`, `b = 0`, `c ≠ 0`: free of the second coordinate.
      left
      have hxc : ψx (f 2) ≠ 0 := (map_ne_zero ψx).mpr hc
      have hzb : ψz (f 1) = 0 := by rw [hb, map_zero]
      have hxb : ψx (f 1) = 0 := by rw [hb, map_zero]
      have hvza : ψz (f 0) = ψv (f 0) := by
        rw [hzb, mul_zero, add_zero] at E4
        exact (mul_left_cancel₀ hxc E4).symm
      have a1 : f 0 ∈ CoordFree k 1 := chart_z (by rw [hvza]; omit_mem)
      have c1 : f 2 ∈ CoordFree k 1 := by
        by_cases hd : f 3 = 0
        · have hzd : ψz (f 3) = 0 := by rw [hd, map_zero]
          exact chart_v (by rw [E9, hzd, mul_zero, add_zero]; omit_mem)
        · have hvd : ψv (f 3) ≠ 0 := (map_ne_zero ψv).mpr hd
          have E10' : ψw (f 2) * ψv (f 3) = ψx (f 3) * ψz (f 2) := by
            rw [mul_comm, E10, hxb, zero_mul, zero_mul, add_zero]
          exact chart_w1 (by rw [eq_div_of_mul_eq hvd E10']; omit_mem)
      exact forall_fin5 a1 (by rw [hb]; exact zero_mem _) c1 d_free1 e1
    · -- `e = 0`, `a ≠ 0`, `b ≠ 0`, `c ≠ 0`: free of the first coordinate.
      right
      have hxb : ψx (f 1) ≠ 0 := (map_ne_zero ψx).mpr hb
      have hvb : ψv (f 1) ≠ 0 := (map_ne_zero ψv).mpr hb
      have E2' : ψw (f 2) * (ψx (f 0) * ψv (f 1)) =
          ψx (f 1) * ψy (f 0) - ψx (f 1) * ψw (f 0) := by
        linear_combination E2
      have hwa : ψw (f 0) ∈ Omit k ξ (3, 0) :=
        hw.mem_of_free0 (by label_mem) (by label_mem) a0
      have c0 : f 2 ∈ CoordFree k 0 := chart_w0 (by
        rw [eq_div_of_mul_eq (mul_ne_zero hxa hvb) E2']
        omit_mem)
      exact forall_fin5 a0 b0 c0 d0 e0

/-- At a generic input, the four input labels and the three nontrivial output labels of the
selected D map are algebraically independent triples: every label map is dominant, so every
rational function can be substituted at every label. -/
theorem algebraicIndependent_labels {ξ : Fin 4 → Fin 3 → Ω}
    (hξ : AlgebraicIndependent k fun j : Fin 4 × Fin 3 ↦ ξ j.1 j.2) :
    (∀ a, AlgebraicIndependent k (ξ a)) ∧
    AlgebraicIndependent k ![ξ 0 0 * ξ 2 0, ξ 1 1, ξ 1 2] ∧
    AlgebraicIndependent k ![ξ 3 0 * ξ 0 1 / ξ 1 1, ξ 3 1 * ξ 1 1, ξ 2 2] ∧
    AlgebraicIndependent k ![ξ 3 0 * ξ 0 2 / ξ 1 2, ξ 3 1 * ξ 1 2 / ξ 2 2, ξ 3 2] := by
  have tr := fun j ↦ transcendental_adjoin_compl hξ j
  have ne : ∀ a b, ξ a b ≠ 0 := fun a b ↦ hξ.ne_zero (a, b)
  refine ⟨fun a ↦ hξ.comp (fun i ↦ (a, i)) (Prod.mk_right_injective a), ?_, ?_, ?_⟩
  · exact algebraicIndependent_fin3 (N₂ := Omit k ξ (1, 2)) (N₁ := Omit k ξ (1, 1))
      (N₀ := Omit k ξ (0, 0)) (tr (1, 2)) (tr (1, 1)) (by label_mem)
      (transcendental_mul (tr (0, 0)) (by label_mem) (ne 2 0)) (by label_mem) (by label_mem)
  · exact algebraicIndependent_fin3 (N₂ := Omit k ξ (2, 2)) (N₁ := Omit k ξ (3, 1))
      (N₀ := Omit k ξ (3, 0)) (tr (2, 2))
      (transcendental_mul (tr (3, 1)) (by label_mem) (ne 1 1)) (by label_mem)
      (transcendental_div (transcendental_mul (tr (3, 0)) (by label_mem) (ne 0 1))
        (by label_mem) (ne 1 1)) (by label_mem) (by label_mem)
  · exact algebraicIndependent_fin3 (N₂ := Omit k ξ (3, 2)) (N₁ := Omit k ξ (3, 1))
      (N₀ := Omit k ξ (3, 0)) (tr (3, 2))
      (transcendental_div (transcendental_mul (tr (3, 1)) (by label_mem) (ne 1 2))
        (by label_mem) (ne 2 2)) (by label_mem)
      (transcendental_div (transcendental_mul (tr (3, 0)) (by label_mem) (ne 0 2))
        (by label_mem) (ne 1 2)) (by label_mem) (by label_mem)

end Core

section Realization

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- Substitution of an algebraically independent label into rational functions. -/
noncomputable def subst (g : Fin 3 → Ω) (hg : AlgebraicIndependent k g) :
    LabelField k →ₐ[k] Ω :=
  IsFractionRing.liftAlgHom (g := aeval g) hg

theorem subst_algebraMap (g : Fin 3 → Ω) (hg : AlgebraicIndependent k g)
    (p : MvPolynomial (Fin 3) k) :
    subst g hg (algebraMap (MvPolynomial (Fin 3) k) (LabelField k) p) = aeval g p :=
  IsFractionRing.lift_algebraMap (K := LabelField k)
    (g := (aeval g : MvPolynomial (Fin 3) k →ₐ[k] Ω).toRingHom) hg p

theorem subst_coord (g : Fin 3 → Ω) (hg : AlgebraicIndependent k g) (i : Fin 3) :
    subst g hg (coord k i) = g i :=
  (subst_algebraMap g hg (X i)).trans (aeval_X g i)

theorem isSubst_subst (g : Fin 3 → Ω) (hg : AlgebraicIndependent k g) :
    IsSubst (subst g hg) (g 0) (g 1) (g 2) :=
  ⟨subst_coord g hg 0, subst_coord g hg 1, subst_coord g hg 2⟩

open Classical in
/-- The value of a rational function at a label with coordinates in an extension field.
Every rational function can be substituted exactly when the label is algebraically independent
over `k`; the value is zero by convention at any other label. -/
noncomputable def ev (k : Type*) [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]
    (g : Fin 3 → Ω) (f : LabelField k) : Ω :=
  if hg : AlgebraicIndependent k g then subst g hg f else 0

theorem ev_of_indep {g : Fin 3 → Ω} (hg : AlgebraicIndependent k g) (f : LabelField k) :
    ev k g f = subst g hg f := by
  simp [ev, hg]

/-- The shared shape-A generator with rational entries `f = (a, b, c, d, e)`, at a label. -/
noncomputable def generator (f : Fin 5 → LabelField k) (g : Fin 3 → Ω) :
    Matrix (Fin 3) (Fin 3) Ω :=
  shapeA fun i ↦ ev k g (f i)

/-- A generic input of the selected D map: twelve coordinates algebraically independent
over `k`. -/
def Generic (k : Type*) [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]
    (q : Quadruple (Fin 3 → Ω)) : Prop :=
  AlgebraicIndependent k fun j : Fin 4 × Fin 3 ↦ ![q.1, q.2.1, q.2.2.1, q.2.2.2] j.1 j.2

/-- The local tetrahedron equation for the generator with entries `f`, at the input `q` and its
selected D output. At a generic input this is the identity of rational functions in the twelve
input coordinates. -/
def RealizesAt (f : Fin 5 → LabelField k) (q : Quadruple (Fin 3 → Ω)) : Prop :=
  LocalEquation (generator f) q.1 q.2.1 q.2.2.1 q.2.2.2
    (SelectedDSlaving.map q).1 (SelectedDSlaving.map q).2.1
    (SelectedDSlaving.map q).2.2.1 (SelectedDSlaving.map q).2.2.2

/-- All eight labels at a generic input are algebraically independent, so no evaluation in
`RealizesAt` uses the zero convention. -/
theorem Generic.labels {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q) :
    AlgebraicIndependent k q.1 ∧ AlgebraicIndependent k q.2.1 ∧
    AlgebraicIndependent k q.2.2.1 ∧ AlgebraicIndependent k q.2.2.2 ∧
    AlgebraicIndependent k (SelectedDSlaving.map q).1 ∧
    AlgebraicIndependent k (SelectedDSlaving.map q).2.1 ∧
    AlgebraicIndependent k (SelectedDSlaving.map q).2.2.1 ∧
    AlgebraicIndependent k (SelectedDSlaving.map q).2.2.2 := by
  obtain ⟨hrow, hv, hw, hr⟩ := algebraicIndependent_labels hq
  exact ⟨hrow 0, hrow 1, hrow 2, hrow 3, hrow 0, hv, hw, hr⟩

/-- A generic input lies in the original chart `y₂ y₃ z₃ ≠ 0` of the selected D map. -/
theorem Generic.regular {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q) :
    SelectedDSlaving.Regular q :=
  ⟨hq.ne_zero (1, 1), hq.ne_zero (1, 2), hq.ne_zero (2, 2)⟩

/-- At a generic input the matrix equation is the fourteen scalar equations between the
substituted entries. -/
theorem realizesAt_iff {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    (f : Fin 5 → LabelField k) :
    RealizesAt f q ↔
      CorrA (fun i ↦ subst q.1 hq.labels.1 (f i)) (fun i ↦ subst q.2.1 hq.labels.2.1 (f i))
        (fun i ↦ subst q.2.2.1 hq.labels.2.2.1 (f i))
        (fun i ↦ subst q.2.2.2 hq.labels.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).1 hq.labels.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.1 hq.labels.2.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.2.1 hq.labels.2.2.2.2.2.2.1 (f i))
        (fun i ↦ subst (SelectedDSlaving.map q).2.2.2 hq.labels.2.2.2.2.2.2.2 (f i)) := by
  have e : ∀ (g : Fin 3 → Ω) (hg : AlgebraicIndependent k g),
      (fun i ↦ subst g hg (f i)) = fun i ↦ ev k g (f i) :=
    fun g hg ↦ funext fun i ↦ (ev_of_indep hg _).symm
  rw [← localEquation_shapeA_iff]
  simp only [e]
  exact Iff.rfl

/-- **No coordinate-complete shape-A generator.** If five rational functions of a label satisfy
the shape-A local equation of the selected D map at a generic input, then either none of them
involves the second label coordinate, or none of them involves the first. -/
theorem coordFree_of_realizesAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 5 → LabelField k} (h : RealizesAt f q) :
    (∀ i, f i ∈ CoordFree k 1) ∨ (∀ i, f i ∈ CoordFree k 0) :=
  coordFree_of_corrA (ξ := ![q.1, q.2.1, q.2.2.1, q.2.2.2]) hq
    (isSubst_subst q.1 hq.labels.1) (isSubst_subst q.2.1 hq.labels.2.1)
    (isSubst_subst q.2.2.1 hq.labels.2.2.1) (isSubst_subst q.2.2.2 hq.labels.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.1 hq.labels.2.2.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.2.1 hq.labels.2.2.2.2.2.2.1)
    (isSubst_subst (SelectedDSlaving.map q).2.2.2 hq.labels.2.2.2.2.2.2.2) f
    ((realizesAt_iff hq f).mp h)

/-- **Not birational.** The entries of a shape-A generator realizing the selected D map
generically do not generate the field of rational functions of the label:
`k(a, b, c, d, e) ≠ k(p₁, p₂, p₃)`. -/
theorem adjoin_ne_top_of_realizesAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 5 → LabelField k} (h : RealizesAt f q) :
    IntermediateField.adjoin k (Set.range f) ≠ ⊤ := by
  intro htop
  rcases coordFree_of_realizesAt hq h with hf | hf
  · refine coordFree_ne_top k 1 (top_le_iff.mp (htop ▸ ?_))
    exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)
  · refine coordFree_ne_top k 0 (top_le_iff.mp (htop ▸ ?_))
    exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)

open Algebra in
/-- **Transcendence degree at most two.** The entries of a shape-A generator realizing the
selected D map generically generate a field of transcendence degree at most two over `k`, so
the family is not even generically finite onto its image. -/
theorem trdeg_le_two_of_realizesAt {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q)
    {f : Fin 5 → LabelField k} (h : RealizesAt f q) :
    trdeg k (IntermediateField.adjoin k (Set.range f)) ≤ 2 := by
  have key : ∀ i, (∀ j, f j ∈ CoordFree k i) →
      trdeg k (IntermediateField.adjoin k (Set.range f)) ≤ 2 := by
    intro i hf
    have hle : IntermediateField.adjoin k (Set.range f) ≤ CoordFree k i :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact hf j)
    rw [← trdeg_coordFree k i]
    exact trdeg_le_of_injective (IntermediateField.inclusion hle)
      (IntermediateField.inclusion_injective hle)
  rcases coordFree_of_realizesAt hq h with hf | hf
  exacts [key 1 hf, key 0 hf]

/-- A shape-A family whose entries have transcendence degree exactly two:
`a = 1`, `b = 0`, `c = p₁`, `d = 0`, `e = p₃`. -/
noncomputable def sharpFamily (k : Type*) [Field k] : Fin 5 → LabelField k :=
  ![1, 0, coord k 0, 0, coord k 2]

/-- The family `sharpFamily` satisfies the local equation at every generic input, so the
hypotheses of the obstruction are satisfiable and the bound two is attained. -/
theorem realizesAt_sharpFamily {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q) :
    RealizesAt (sharpFamily k) q := by
  have hy2 : q.2.1 2 ≠ 0 := hq.ne_zero (1, 2)
  rw [realizesAt_iff hq]
  simp [CorrA, sharpFamily, subst_coord, SelectedDSlaving.map]
  field_simp

theorem adjoin_sharpFamily (k : Type*) [Field k] :
    IntermediateField.adjoin k (Set.range (sharpFamily k)) = CoordFree k 1 := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact one_mem _
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨0, by decide, rfl⟩
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨2, by decide, rfl⟩
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    fin_cases l
    · exact IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩
    · exact absurd rfl hl
    · exact IntermediateField.subset_adjoin _ _ ⟨4, rfl⟩

open Algebra in
/-- The bound of `trdeg_le_two_of_realizesAt` is attained by `sharpFamily`. -/
theorem trdeg_sharpFamily (k : Type*) [Field k] :
    trdeg k (IntermediateField.adjoin k (Set.range (sharpFamily k))) = 2 := by
  rw [adjoin_sharpFamily, trdeg_coordFree]

/-- `sharpFamily` involves the first label coordinate. -/
theorem not_coordFree_zero_sharpFamily (k : Type*) [Field k] :
    ¬ ∀ i, sharpFamily k i ∈ CoordFree k 0 :=
  fun h ↦ coord_notMem_coordFree k 0 (h 2)

/-- A shape-A family involving the second label coordinate: `a = p₂`, all other entries
zero. -/
noncomputable def secondFamily (k : Type*) [Field k] : Fin 5 → LabelField k :=
  ![coord k 1, 0, 0, 0, 0]

/-- The family `secondFamily` satisfies the local equation at every generic input. With
`sharpFamily` this shows that neither alternative of `coordFree_of_realizesAt` can be
dropped. -/
theorem realizesAt_secondFamily {q : Quadruple (Fin 3 → Ω)} (hq : Generic k q) :
    RealizesAt (secondFamily k) q := by
  rw [realizesAt_iff hq]
  simp [CorrA, secondFamily, subst_coord, SelectedDSlaving.map]

/-- `secondFamily` involves the second label coordinate. -/
theorem not_coordFree_one_secondFamily (k : Type*) [Field k] :
    ¬ ∀ i, secondFamily k i ∈ CoordFree k 1 :=
  fun h ↦ coord_notMem_coordFree k 1 (h 0)

end Realization

section Canonical

variable (k : Type*) [Field k]

/-- The field `k(x, y, z, t)` of rational functions in the twelve input coordinates. -/
abbrev InputField : Type _ := FractionRing (MvPolynomial (Fin 4 × Fin 3) k)

/-- The tautological input, whose coordinates are the twelve coordinate functions. -/
noncomputable def genericInput : Quadruple (Fin 3 → InputField k) :=
  (fun i ↦ algebraMap (MvPolynomial (Fin 4 × Fin 3) k) (InputField k) (X (0, i)),
    fun i ↦ algebraMap (MvPolynomial (Fin 4 × Fin 3) k) (InputField k) (X (1, i)),
    fun i ↦ algebraMap (MvPolynomial (Fin 4 × Fin 3) k) (InputField k) (X (2, i)),
    fun i ↦ algebraMap (MvPolynomial (Fin 4 × Fin 3) k) (InputField k) (X (3, i)))

theorem generic_genericInput : Generic k (genericInput k) := by
  have h : AlgebraicIndependent k fun j : Fin 4 × Fin 3 ↦
      algebraMap (MvPolynomial (Fin 4 × Fin 3) k) (InputField k) (X j) :=
    (MvPolynomial.algebraicIndependent_X (Fin 4 × Fin 3) k).map'
      (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin 4 × Fin 3) k) (InputField k))
      (IsFractionRing.injective _ _)
  have he : (fun j : Fin 4 × Fin 3 ↦ ![(genericInput k).1, (genericInput k).2.1,
      (genericInput k).2.2.1, (genericInput k).2.2.2] j.1 j.2) = fun j ↦
      algebraMap (MvPolynomial (Fin 4 × Fin 3) k) (InputField k) (X j) := by
    funext ⟨a, b⟩
    fin_cases a <;> rfl
  rw [Generic, he]
  exact h

/-- **Selected D has no birational shape-A generator.** Over any field `k` there are no five
rational functions `a, b, c, d, e` of a label `p = (p₁, p₂, p₃)` which satisfy the shape-A
local equation of the selected D map as an identity of rational functions in the twelve input
coordinates, and which generate the field `k(p₁, p₂, p₃)`. -/
theorem not_exists_birational_shapeA : ¬ ∃ f : Fin 5 → LabelField k,
    RealizesAt f (genericInput k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤ := by
  rintro ⟨f, h, htop⟩
  exact adjoin_ne_top_of_realizesAt (generic_genericInput k) h htop

end Canonical

end IntegrableSystems.Simplex.SelectedDGenericShapeA
