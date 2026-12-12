module

public import IntegrableSystems.Simplex.QuickOpen.HyperplaneCurvesA
public import IntegrableSystems.Simplex.QuickOpen.HyperplaneCurvesC4
public import IntegrableSystems.Simplex.QuickOpen.HyperplaneCurvesC6a
public import IntegrableSystems.Simplex.QuickOpen.HyperplaneCurvesC6b
public import IntegrableSystems.Simplex.QuickOpen.HyperplaneCurvesC8

/-!
# The hyperplanes `a = β b + γ c` fail the tetrahedron equation for every `βγ ≠ 0`

`HyperplaneWitness.lean` proves the failure of the tetrahedron equation for the block
`[[β b + γ c, b], [c, d]]` off nine curves in the `(β, γ)`-plane, with one witness state. Here
the exceptional curves are removed, over every field of characteristic zero:

* `HyperplaneCurvesA`: a witness family with a free parameter `t` that is regular, for some `t`,
  at every `(β, γ)` with `βγ ≠ 0` off the three curves `β + γ + 1 = 0`, `βγ - β - γ = 0`,
  `β²γ + β + γ = 0` (six of the nine curves of `HyperplaneWitness` are already gone);
* `HyperplaneCurvesC4`, `C6a`, `C6b`, `C8`: witness families on these three curves,
  parametrized by `β`, again with a free parameter `t`. On `βγ = β + γ` the family `C6a` is
  regular for some `t` unless `β = -1`, and `C6b` unless `β² + β - 1 = 0`; together they cover
  the curve.

Main results, over every field `K` of characteristic zero and for all `β ≠ 0`, `γ ≠ 0`:

* `generically_discrepancy_all`: at a generic state all eight local steps lie in the domain of
  local uniqueness and the two tetrahedron paths end at different states;
* `counterexample_all`: the polynomial family `polyBlock β γ` on `𝔸³` has nonzero determinant,
  generic unique output, generic unique input and a generic tetrahedron discrepancy;
* `not_generically_poly_tetrahedron_all`, `not_birationalClaim_three_all`.

No exceptional parameters remain.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.Hyperplane

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf
  paths_conjMap_iff tripleEquiv)
open IntegrableSystems.Simplex.TGL2Birational (Label coordTriple coordState BirationalClaim
  not_birationalClaim_of)

variable {K : Type*} [Field K]

/-- **Generic tetrahedron discrepancy for every `βγ ≠ 0`.** Over every field of characteristic
zero, for `β ≠ 0` and `γ ≠ 0`, at a generic state of the family `[[β b + γ c, b], [c, d]]` all
eight local steps lie in the domain of local uniqueness and the two tetrahedron paths end at
different states. -/
theorem generically_discrepancy_all [CharZero K] (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Generically fun x : Fin 6 × Fin 3 → K ↦
      PathsDomain (localMap β γ) (Domain β γ) (coordState x) ∧
        leftPath (localMap β γ) (coordState x) ≠ rightPath (localMap β γ) (coordState x) := by
  by_cases h4 : β + γ + 1 = 0
  · have hu : β + 1 ≠ 0 := fun h ↦ hγ (by linear_combination h4 - h)
    obtain ⟨t, ht⟩ := CurvesC4.exists_good hβ hu hu
    have e : -(CurvesC4.g1 β t) = γ := by
      simp only [CurvesC4.g1]
      linear_combination -h4
    simpa only [e] using CurvesC4.generically_discrepancy ht
  by_cases h6 : β * γ - β - γ = 0
  · have h1 : β - 1 ≠ 0 := by
      intro h
      have hb : β = 1 := by linear_combination h
      rw [hb] at h6
      exact one_ne_zero (by linear_combination -h6 : (1 : K) = 0)
    by_cases hb : β + 1 = 0
    · have hq : β ^ 2 + β - 1 ≠ 0 := by
        have hb' : β = -1 := by linear_combination hb
        rw [hb']
        norm_num
      obtain ⟨t, ht⟩ := CurvesC6b.exists_good hβ h1 h1 hq
      have e : β / CurvesC6b.g2 β t = γ := by
        simp only [CurvesC6b.g2]
        rw [div_eq_iff h1]
        linear_combination -h6
      simpa only [e] using CurvesC6b.generically_discrepancy ht
    · obtain ⟨t, ht⟩ := CurvesC6a.exists_good hβ h1 hb h1
      have e : β / CurvesC6a.g3 β t = γ := by
        simp only [CurvesC6a.g3]
        rw [div_eq_iff h1]
        linear_combination -h6
      simpa only [e] using CurvesC6a.generically_discrepancy ht
  by_cases h8 : β ^ 2 * γ + β + γ = 0
  · have hq : β ^ 2 + 1 ≠ 0 := by
      intro h
      exact hβ (by linear_combination h8 - γ * h)
    obtain ⟨t, ht⟩ := CurvesC8.exists_good hβ hq hq
    have e : -β / CurvesC8.g2 β t = γ := by
      simp only [CurvesC8.g2]
      rw [div_eq_iff hq]
      linear_combination -h8
    simpa only [e] using CurvesC8.generically_discrepancy ht
  obtain ⟨t, ht⟩ := CurvesA.exists_good hβ hγ h4 h6 h8
  exact CurvesA.generically_discrepancy ht

/-- For every `βγ ≠ 0` over a field of characteristic zero, the tetrahedron equation is not a
generic identity for the local map of `[[β b + γ c, b], [c, d]]`. -/
theorem not_generically_tetrahedron_all [CharZero K] (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (localMap β γ) (coordState x) = rightPath (localMap β γ) (coordState x) :=
  Generically.not_of_not ((generically_discrepancy_all β γ hβ hγ).mono fun _ hx ↦ hx.2)

/-- **The hyperplanes `a = β b + γ c` are birational and fail the tetrahedron equation, for all
`βγ ≠ 0`.** Over every field of characteristic zero and for all `β ≠ 0`, `γ ≠ 0`, the polynomial
family `[[β b + γ c, b], [c, d]]` on `𝔸³` has nonzero determinant, generically one output for
each input (`polyMap β γ`), generically one input for each output (`polyInvMap β γ`), and its two
tetrahedron paths differ at a generic state. -/
theorem counterexample_all [CharZero K] (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    (polyBlock β γ).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) (tripleOf x) q' ↔
          q' = polyMap β γ (tripleOf x)) ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) q (tripleOf x) ↔
          q = polyInvMap β γ (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (polyMap β γ) (stateOf x) ≠ rightPath (polyMap β γ) (stateOf x)) := by
  have hS : ∀ x : Fin 6 × Fin 3 → K, stateOf x = (tripleEquiv K).symm ∘ coordState x := by
    intro x
    funext k i
    fin_cases i <;> rfl
  refine ⟨polyBlock_det_ne_zero β γ, generically_poly_local_iff β γ hβ hγ,
    generically_poly_inverse_local_iff β γ hβ hγ, ?_⟩
  refine (generically_discrepancy_all β γ hβ hγ).mono fun x hx he ↦ hx.2 ?_
  rw [hS x] at he
  exact (paths_conjMap_iff (tripleEquiv K) _ (coordState x)).mp he

/-- Over a field of characteristic zero, the tetrahedron equation of `polyMap β γ` is not a
generic identity, for all `βγ ≠ 0`. -/
theorem not_generically_poly_tetrahedron_all [CharZero K] (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (polyMap β γ) (stateOf x) = rightPath (polyMap β γ) (stateOf x) :=
  Generically.not_of_not (counterexample_all β γ hβ hγ).2.2.2

/-- Over a field of characteristic zero, every pair `βγ ≠ 0` refutes T-GL2-BIR on affine
3-space. -/
theorem not_birationalClaim_three_all [CharZero K] (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    ¬ BirationalClaim K 3 :=
  not_birationalClaim_of (tripleEquiv K) (polyBlock β γ) (polyBlock_det_ne_zero β γ)
    (block β γ) (evalBlock_polyBlock β γ) (localMap β γ) (invMap β γ) coordTriple coordState
    (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    ((generically_local_iff β γ hβ hγ).mono fun _ hx ↦ hx.2.1)
    ((generically_inverse_local_iff β γ hβ hγ).mono fun _ hx ↦ hx.2.1)
    (not_generically_tetrahedron_all β γ hβ hγ)

end IntegrableSystems.Simplex.QuickOpen.Hyperplane

#print axioms IntegrableSystems.Simplex.QuickOpen.Hyperplane.generically_discrepancy_all
#print axioms IntegrableSystems.Simplex.QuickOpen.Hyperplane.counterexample_all
#print axioms IntegrableSystems.Simplex.QuickOpen.Hyperplane.not_birationalClaim_three_all
