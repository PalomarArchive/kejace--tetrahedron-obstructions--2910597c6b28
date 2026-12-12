module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.GenericLifting
public import IntegrableSystems.Simplex.TetrahedronPolytopes.SubdivisionVolume

/-! Generic finite heights give actual fine coherent subdivisions. -/

@[expose] public section

noncomputable section
open scoped Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

abbrev HeightIndex (A : Fin 3 → Finset R3) := Σ i, ↥(A i)

def supportCayley (A : Fin 3 → Finset R3) : HeightIndex A → R3 × R3 :=
  cayleyVector (fun q => (q.2 : R3)) Sigma.fst

/-- Replace exactly the finitely many support heights, preserving arbitrary
background values at every other real point. -/
def patchSupportHeights (A : Fin 3 → Finset R3) (base : Fin 3 → R3 → ℝ)
    (H : HeightIndex A → ℝ) (i : Fin 3) (x : R3) : ℝ := by
  classical
  exact if hx : x ∈ A i then H ⟨i, ⟨x, hx⟩⟩ else base i x

theorem patchSupportHeights_mem (A : Fin 3 → Finset R3) (base : Fin 3 → R3 → ℝ)
    (H : HeightIndex A → ℝ) (i : Fin 3) (x : R3) (hx : x ∈ A i) :
    patchSupportHeights A base H i x = H ⟨i, ⟨x, hx⟩⟩ := by
  simp [patchSupportHeights, hx]

theorem patchSupportHeights_continuous (A : Fin 3 → Finset R3) (base : Fin 3 → R3 → ℝ) :
    Continuous (patchSupportHeights A base) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro x
  by_cases hx : x ∈ A i
  · simpa only [patchSupportHeights, dite_eq_left hx] using
      (continuous_apply (⟨i, ⟨x, hx⟩⟩ : HeightIndex A))
  · simpa only [patchSupportHeights, dite_eq_right hx] using
      (continuous_const : Continuous (fun _ : HeightIndex A → ℝ => base i x))

theorem patchSupportHeights_restrict (A : Fin 3 → Finset R3) (base : Fin 3 → R3 → ℝ) :
    patchSupportHeights A base (fun q => base q.1 q.2) = base := by
  classical
  funext i x
  by_cases hx : x ∈ A i <;> simp [patchSupportHeights, hx]

private theorem tuple_level_eq {A : Fin 3 → Finset R3} {h : Fin 3 → R3 → ℝ}
    (C : CoherentTuple A h) (b : ∀ i, ↥((C.val i).val))
    (i : Fin 3) (a : ↥((C.val i).val)) :
    tupleNormal C a + h i a = tupleNormal C (b i) + h i (b i) := by
  have ha : (a : R3) ∈ lowerSupport (A i) (h i) (tupleNormal C) := by
    rw [← coherentTuple_support_spec C i]
    exact a.property
  have hb : (b i : R3) ∈ lowerSupport (A i) (h i) (tupleNormal C) := by
    rw [← coherentTuple_support_spec C i]
    exact (b i).property
  have hma := Finset.mem_filter.mp ha
  have hmb := Finset.mem_filter.mp hb
  exact le_antisymm (hma.2 (b i) hmb.1) (hmb.2 a hma.1)

/-- Finite genericity implies the actual independent-edge condition on every
coherent support tuple, for every choice of slot bases. -/
theorem genericHeights_fine (A : Fin 3 → Finset R3) (base : Fin 3 → R3 → ℝ)
    (H : HeightIndex A → ℝ) (hg : H ∈ genericHeights (supportCayley A)) :
    FineHeights A (patchSupportHeights A base H) := by
  classical
  intro C b
  let J := Σ i, ↥((C.val i).val)
  let inc : J → HeightIndex A := Sigma.map id (fun i a =>
    ⟨a.val, (Finset.mem_powerset.mp (C.val i).property) a.property⟩)
  have hinj : Function.Injective inc := Function.injective_id.sigma_map
    (fun i => fun _ _ heq => Subtype.ext (congrArg (fun a : ↥(A i) => a.val) heq))
  let s := Finset.univ.image inc
  let levels (i : Fin 3) := tupleNormal C (b i) + patchSupportHeights A base H i (b i)
  let levelForm : R3 →ₗ[ℝ] ℝ := ∑ i : Fin 3, levels i • LinearMap.proj i
  let f : (R3 × R3) →ₗ[ℝ] ℝ :=
    -(tupleNormal C).comp (LinearMap.fst ℝ R3 R3) + levelForm.comp (LinearMap.snd ℝ R3 R3)
  have heval (q : HeightIndex A) : f (supportCayley A q) = -tupleNormal C q.2 + levels q.1 := by
    simp [f, supportCayley, cayleyVector, levelForm, Pi.single_apply]
  have heq : ∀ q ∈ s, H q = f (supportCayley A q) := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    rcases j with ⟨i, a⟩
    rw [heval]
    have hm := tuple_level_eq C b i a
    have ha : (a : R3) ∈ A i := (Finset.mem_powerset.mp (C.val i).property) a.property
    rw [patchSupportHeights_mem A base H i a ha] at hm
    change H (inc ⟨i, a⟩) = -tupleNormal C a + levels i
    change tupleNormal C a + H (inc ⟨i, a⟩) = levels i at hm
    linarith
  have hv := genericHeights_supporting_independent hg s f heq
  let e : J → ↥s := fun j => ⟨inc j, Finset.mem_image_of_mem inc (Finset.mem_univ j)⟩
  have heinj : Function.Injective e := fun _ _ he => hinj (congrArg Subtype.val he)
  have hvall : LinearIndependent ℝ
      (fun q : Σ i, ↥((C.val i).val) => ((q.2 : R3), (Pi.single q.1 (1 : ℝ) : R3))) := by
    exact hv.comp e heinj
  exact cayley_slot_edges_linearIndependent
    (fun i (a : ↥((C.val i).val)) => (a : R3)) b hvall

/-- Every nonempty open region in the full product space of height
assignments contains actual fine heights for the finite supports. -/
theorem exists_fineHeights_mem_open (A : Fin 3 → Finset R3)
    {U : Set (Fin 3 → R3 → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ h ∈ U, FineHeights A h := by
  obtain ⟨base, hbase⟩ := hne
  let V := (patchSupportHeights A base) ⁻¹' U
  have hV : IsOpen V := hU.preimage (patchSupportHeights_continuous A base)
  have hVne : V.Nonempty := by
    refine ⟨fun q => base q.1 q.2, ?_⟩
    change patchSupportHeights A base (fun q => base q.1 q.2) ∈ U
    rw [patchSupportHeights_restrict]
    exact hbase
  obtain ⟨H, hH, hg⟩ := exists_genericHeights_mem_open (supportCayley A) hV hVne
  exact ⟨patchSupportHeights A base H, hH, genericHeights_fine A base H hg⟩

theorem exists_fineHeights (A : Fin 3 → Finset R3) : ∃ h, FineHeights A h := by
  obtain ⟨h, _, hfine⟩ := exists_fineHeights_mem_open A isOpen_univ Set.univ_nonempty
  exact ⟨h, hfine⟩

end IntegrableSystems.Simplex.TetrahedronPolytopes
