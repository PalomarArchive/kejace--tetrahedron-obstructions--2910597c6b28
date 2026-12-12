module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.MixedVolume3
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-! Generic finite height assignments and independence of their supporting subsets. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

section GenericHeights
variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Dependent subsets of a finite indexed vector configuration. -/
abbrev DependentSubsets (v : I → E) :=
  {s : Finset I // ¬ LinearIndependent ℝ (fun i : s => v i)}

def relationCoefficients (v : I → E) (s : DependentSubsets v) : s.1 → ℝ :=
  Classical.choose (Fintype.not_linearIndependent_iff.mp s.2)

private theorem relation_sum_zero (v : I → E) (s : DependentSubsets v) :
    ∑ i : s.1, relationCoefficients v s i • v i = 0 :=
  (Classical.choose_spec (Fintype.not_linearIndependent_iff.mp s.2)).1

private theorem relation_nonzero (v : I → E) (s : DependentSubsets v) :
    ∃ i : s.1, relationCoefficients v s i ≠ 0 :=
  (Classical.choose_spec (Fintype.not_linearIndependent_iff.mp s.2)).2

def relationHeightForm (v : I → E) (s : DependentSubsets v) : (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : s.1, relationCoefficients v s i • (LinearMap.proj (i : I) : (I → ℝ) →ₗ[ℝ] ℝ)

private theorem relationHeightForm_ne_zero (v : I → E) (s : DependentSubsets v) :
    relationHeightForm v s ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := relation_nonzero v s
  intro h
  have he := congrArg (fun f : (I → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (i : I) 1)) h
  simp [relationHeightForm, Pi.single_apply] at he
  exact hi he

variable [Fintype I]

/-- Height assignments avoiding one fixed nonzero relation on every dependent subset. -/
def genericHeights (v : I → E) : Set (I → ℝ) :=
  ⋂ s : DependentSubsets v, {h | relationHeightForm v s h ≠ 0}

private theorem relationHeight_open (v : I → E) (s : DependentSubsets v) :
    IsOpen {h | relationHeightForm v s h ≠ 0} :=
  isOpen_ne_fun (relationHeightForm v s).continuous_of_finiteDimensional continuous_const

omit [Fintype I] in
private theorem relationHeight_dense (v : I → E) (s : DependentSubsets v) :
    Dense {h | relationHeightForm v s h ≠ 0} := by
  have hk : (relationHeightForm v s).ker ≠ ⊤ :=
    fun h => relationHeightForm_ne_zero v s (LinearMap.ker_eq_top.mp h)
  have he : interior ((relationHeightForm v s).ker : Set (I → ℝ)) = ∅ := by
    by_contra h
    exact hk ((relationHeightForm v s).ker.eq_top_of_nonempty_interior'
      (Set.nonempty_iff_ne_empty.mpr h))
  convert interior_eq_empty_iff_dense_compl.mp he using 1
  ext h
  simp [LinearMap.mem_ker]

/-- Generic heights form an open subset of the finite-dimensional height space. -/
theorem genericHeights_isOpen (v : I → E) : IsOpen (genericHeights v) := by
  exact isOpen_iInter_of_finite (relationHeight_open v)

/-- Generic heights are dense: finitely many proper relation hyperplanes are avoided. -/
theorem genericHeights_dense (v : I → E) : Dense (genericHeights v) := by
  exact dense_iInter_of_isOpen (relationHeight_open v) (relationHeight_dense v)

/-- Every nonempty open perturbation region contains a generic height assignment. -/
theorem exists_genericHeights_mem_open (v : I → E) {U : Set (I → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ h ∈ U, h ∈ genericHeights v :=
  (genericHeights_dense v).inter_open_nonempty U hU hne

omit [Fintype I] in
/-- A generic height assignment agrees with a linear form only on independent subsets. -/
theorem genericHeights_supporting_independent {v : I → E} {h : I → ℝ}
    (hg : h ∈ genericHeights v) (s : Finset I) (f : E →ₗ[ℝ] ℝ)
    (heq : ∀ i ∈ s, h i = f (v i)) :
    LinearIndependent ℝ (fun i : s => v i) := by
  by_contra hs
  let d : DependentSubsets v := ⟨s, hs⟩
  have hn : relationHeightForm v d h ≠ 0 := Set.mem_iInter.mp hg d
  apply hn
  simp only [relationHeightForm, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  calc
    ∑ i : s, relationCoefficients v d i * h i =
        ∑ i : s, relationCoefficients v d i * f (v i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [heq i i.property]
    _ = f (∑ i : s, relationCoefficients v d i • v i) := by simp [smul_eq_mul]
    _ = 0 := by rw [relation_sum_zero v d, map_zero]

end GenericHeights
/-- The Cayley vector of a point with one of three colours. -/
def cayleyVector {I : Type*} (p : I → R3) (colour : I → Fin 3) (i : I) : R3 × R3 :=
  (p i, Pi.single (colour i) 1)

private def coordinateForm (a : R3) : R3 →ₗ[ℝ] ℝ :=
  ∑ j : Fin 3, a j • (LinearMap.proj j : R3 →ₗ[ℝ] ℝ)

private def cayleySupportForm (n levels : R3) : (R3 × R3) →ₗ[ℝ] ℝ :=
  -(coordinateForm n).comp (LinearMap.fst ℝ R3 R3) +
    (coordinateForm levels).comp (LinearMap.snd ℝ R3 R3)

private theorem cayleySupportForm_apply {I : Type*} (p : I → R3)
    (colour : I → Fin 3) (n levels : R3) (i : I) :
    cayleySupportForm n levels (cayleyVector p colour i) =
      -(∑ j : Fin 3, n j * p i j) + levels (colour i) := by
  simp [cayleySupportForm, coordinateForm, cayleyVector, Pi.single_apply]

/-- Points of a common coloured supporting plane are Cayley-independent at generic heights. -/
theorem genericCayley_supporting_independent {I : Type*} {p : I → R3}
    {colour : I → Fin 3} {h : I → ℝ}
    (hg : h ∈ genericHeights (cayleyVector p colour)) (s : Finset I) (n levels : R3)
    (heq : ∀ i ∈ s, h i + ∑ j : Fin 3, n j * p i j = levels (colour i)) :
    LinearIndependent ℝ (fun i : s => cayleyVector p colour i) := by
  apply genericHeights_supporting_independent hg s (cayleySupportForm n levels)
  intro i hi
  rw [cayleySupportForm_apply]
  linarith [heq i hi]

/-- At most six coloured points can share a supporting plane at generic heights. -/
theorem genericCayley_support_card_le_six {I : Type*} {p : I → R3}
    {colour : I → Fin 3} {h : I → ℝ}
    (hg : h ∈ genericHeights (cayleyVector p colour)) (s : Finset I) (n levels : R3)
    (heq : ∀ i ∈ s, h i + ∑ j : Fin 3, n j * p i j = levels (colour i)) :
    s.card ≤ 6 := by
  have hc := (genericCayley_supporting_independent hg s n levels heq).fintype_card_le_finrank
  simpa [R3] using hc

private theorem independent_sub_anchors {J D E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : J → E) (hv : LinearIndependent ℝ v) (d : D → J) (hd : Function.Injective d)
    (a : D → J) (hdis : Disjoint (Set.range d) (Set.range a)) :
    LinearIndependent ℝ (fun j => v (d j) - v (a j)) := by
  let S := Submodule.span ℝ (v '' Set.range a)
  have hsp : Disjoint (Submodule.span ℝ (Set.range (v ∘ d))) S := by
    simpa only [Set.range_comp, S] using hv.disjoint_span_image hdis
  have hq : LinearIndependent ℝ (S.mkQ ∘ (v ∘ d)) :=
    (S.mkQ.linearIndependent_iff_of_disjoint (by simpa using hsp)).mpr (hv.comp d hd)
  have hqa : ∀ j, S.mkQ (v (a j)) = 0 := by
    intro j
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    exact Submodule.subset_span ⟨a j, Set.mem_range_self j, rfl⟩
  have hdiff : LinearIndependent ℝ (S.mkQ ∘ (fun j => v (d j) - v (a j))) := by
    simpa only [Function.comp_def, map_sub, hqa, sub_zero] using hq
  exact hdiff.of_comp S.mkQ

/-- Removing each chosen slot base gives a linearly independent family of real edges. -/
theorem cayley_slot_edges_linearIndependent {J : Fin 3 → Type*}
    (p : ∀ i, J i → R3) (base : ∀ i, J i)
    (hv : LinearIndependent ℝ
      (fun q : Σ i, J i => (p q.1 q.2, (Pi.single q.1 (1 : ℝ) : R3)))) :
    LinearIndependent ℝ (fun e : Σ i, {j : J i // j ≠ base i} =>
      p e.1 e.2 - p e.1 (base e.1)) := by
  let inc : (Σ i, {j : J i // j ≠ base i}) → (Σ i, J i) :=
    Sigma.map id (fun _ => Subtype.val)
  let anc : (Σ i, {j : J i // j ≠ base i}) → (Σ i, J i) :=
    fun e => ⟨e.1, base e.1⟩
  have hinj : Function.Injective inc :=
    Function.injective_id.sigma_map (fun _ => Subtype.val_injective)
  have hdis : Disjoint (Set.range inc) (Set.range anc) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨i, x⟩, rfl⟩ ⟨⟨j, y⟩, h⟩
    have hij : j = i := congrArg Sigma.fst h
    subst j
    exact x.property (sigma_mk_injective h).symm
  have hdiff := independent_sub_anchors
    (fun q : Σ i, J i => (p q.1 q.2, (Pi.single q.1 (1 : ℝ) : R3))) hv inc hinj anc hdis
  apply LinearIndependent.of_comp (LinearMap.inl ℝ R3 R3)
  convert hdiff using 1
  funext e
  rcases e with ⟨i, j⟩
  ext k <;> simp [inc, anc, Sigma.map_mk]

/-- Fine three-colour cells have at most three within-slot edge directions in total. -/
theorem cayley_slot_edge_card_le_three {J : Fin 3 → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (p : ∀ i, J i → R3) (base : ∀ i, J i)
    (hv : LinearIndependent ℝ
      (fun q : Σ i, J i => (p q.1 q.2, (Pi.single q.1 (1 : ℝ) : R3)))) :
    Fintype.card (Σ i, {j : J i // j ≠ base i}) ≤ 3 := by
  have hc := (cayley_slot_edges_linearIndependent p base hv).fintype_card_le_finrank
  simpa [R3] using hc

end IntegrableSystems.Simplex.TetrahedronPolytopes
