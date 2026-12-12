module

public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The local maps of the T-GL2-ALG counterexamples are not birational

`TriangularSlice.lean` and `HypersurfaceSlice.lean` prove generic uniqueness of the *output* of the
original local equation `A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)` for given input `(x, y, z)`.
They do not assert uniqueness of the input for given output, nor that the local map is birational.
Both fail, as this file shows.

* `firstRow_relation`: for any family whose blocks have first row `(a, γ (1 - a))`, the first row
  of the input-side product `A₂₃ A₁₃ A₁₂` equals the first row of `A₁₃(y) A₁₂(x)`, and so satisfies
  `m₁₃ + m₁₂ + γ m₁₁ = γ`. Hence every solution of the local equation has an output whose
  product `A₁₂ A₁₃ A₂₃` satisfies the same linear relation. The image of the local map lies in
  this hypersurface.
* `not_reached`, `Hypersurface.not_reached`: for `γ ≠ 0, 1` an explicit output, all of whose blocks
  are invertible when `2 ≠ 0`, solves the local equation for no input at all. So the local map
  is not dominant.
* `same_solutions`, `Hypersurface.same_solutions` and `localMap_eq`, `Hypersurface.localMap_eq`:
  for `γ = -1`, two different inputs in the uniqueness domain have the same set of solutions and
  the same unique output. So the local map is not injective.

Not formalized here (exact Jacobian computation, evidence only): the generic fibres of the local
map are curves, and its image is exactly a hypersurface (dimension 8 in `X³ = K⁹`, and 5 in
`X³ = K⁶` for the triangular family).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

section General

variable {K X : Type*} [Field K]

/-- Every solution of the original local equation, for a family with first row `(a, γ (1 - a))`,
has an output-side product whose first row satisfies `m₁₃ + m₁₂ + γ m₁₁ = γ`. -/
theorem firstRow_relation (A : X → Matrix (Fin 2) (Fin 2) K) (γ : K)
    (hA : ∀ p, A p 0 1 = γ * (1 - A p 0 0)) {q q' : Triple X} (h : LocalEquation A q q') :
    (emb12 (A q'.1) * emb13 (A q'.2.1) * emb23 (A q'.2.2)) 0 2 +
        (emb12 (A q'.1) * emb13 (A q'.2.1) * emb23 (A q'.2.2)) 0 1 +
        γ * (emb12 (A q'.1) * emb13 (A q'.2.1) * emb23 (A q'.2.2)) 0 0 = γ := by
  rw [LocalEquation] at h
  rw [h]
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, hA]
  ring

end General

variable {K : Type*} [Field K]

/-! ### The triangular family on the plane -/

/-- An output that no input reaches: all three labels equal to `(2, 1)`. -/
def unreachedOutput : Triple (Label K) := ((2, 1), (2, 1), (2, 1))

theorem unreachedOutput_det (h2 : (2 : K) ≠ 0) (γ : K) :
    (block γ (unreachedOutput : Triple (Label K)).1).det ≠ 0 ∧
      (block γ (unreachedOutput : Triple (Label K)).2.1).det ≠ 0 ∧
      (block γ (unreachedOutput : Triple (Label K)).2.2).det ≠ 0 := by
  simp [unreachedOutput, block_det, h2]

/-- For `γ ≠ 0, 1` the output `unreachedOutput` solves the local equation for no input. -/
theorem not_reached {γ : K} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (q : Triple (Label K)) :
    ¬ LocalEquation (block γ) q unreachedOutput := by
  intro h
  have := firstRow_relation (block γ) γ (fun p ↦ by simp [block]) h
  simp [unreachedOutput, block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this
  have h' : γ * (γ - 1) = 0 := by linear_combination this
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact hγ0 h0
  · exact hγ1 (sub_eq_zero.mp h1)

/-- First of two inputs with the same solutions. -/
def sameInput₀ : Triple (Label K) := ((2, 3), (-1, 1), (3, 5))

/-- Second of two inputs with the same solutions. -/
def sameInput₁ : Triple (Label K) := ((2, 9 / 2), (-1, 2), (2, 5 / 2))

variable [CharZero K]

theorem sameInput_ne : (sameInput₀ : Triple (Label K)) ≠ sameInput₁ := by
  simp [sameInput₀, sameInput₁]

/-- The two inputs have the same input-side product, hence the same solutions. -/
theorem same_solutions (q' : Triple (Label K)) :
    LocalEquation (block (-1)) sameInput₀ q' ↔ LocalEquation (block (-1)) sameInput₁ q' := by
  have hR : emb23 (block (-1 : K) sameInput₀.2.2) * emb13 (block (-1) sameInput₀.2.1) *
        emb12 (block (-1) sameInput₀.1) =
      emb23 (block (-1 : K) sameInput₁.2.2) * emb13 (block (-1) sameInput₁.2.1) *
        emb12 (block (-1) sameInput₁.1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sameInput₀, sameInput₁, block, emb12, emb13, emb23, Matrix.mul_apply,
        Fin.sum_univ_succ]
  simp only [LocalEquation, hR]

theorem domain_sameInput₀ : Domain (-1 : K) sameInput₀ := by
  rw [sameInput₀, domain_iff]
  norm_num [g1, g2, g3, g4]

theorem domain_sameInput₁ : Domain (-1 : K) sameInput₁ := by
  rw [sameInput₁, domain_iff]
  norm_num [g1, g2, g3, g4]

/-- The local map is not injective on its uniqueness domain. -/
theorem localMap_eq :
    localMap (-1 : K) sameInput₀ = localMap (-1) sameInput₁ ∧
      (sameInput₀ : Triple (Label K)) ≠ sameInput₁ := by
  refine ⟨?_, sameInput_ne⟩
  have h1 := localMap_spec (-1 : K) sameInput₁ domain_sameInput₁
  rw [← same_solutions] at h1
  exact ((local_iff (by norm_num) sameInput₀ domain_sameInput₀ _).mp h1).symm

/-! ### The hypersurface family on 3-space -/

namespace Hypersurface

variable {K : Type*} [Field K]

/-- An output that no input reaches: all three labels equal to `(2, 0, 1)`. -/
def unreachedOutput : Triple (Label K) := ((2, 0, 1), (2, 0, 1), (2, 0, 1))

theorem unreachedOutput_det (h2 : (2 : K) ≠ 0) (γ : K) :
    (block γ (unreachedOutput : Triple (Label K)).1).det ≠ 0 ∧
      (block γ (unreachedOutput : Triple (Label K)).2.1).det ≠ 0 ∧
      (block γ (unreachedOutput : Triple (Label K)).2.2).det ≠ 0 := by
  simp [unreachedOutput, block_det, h2]

/-- For `γ ≠ 0, 1` the output `unreachedOutput` solves the local equation for no input. -/
theorem not_reached {γ : K} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (q : Triple (Label K)) :
    ¬ LocalEquation (block γ) q unreachedOutput := by
  intro h
  have := firstRow_relation (block γ) γ (fun p ↦ by simp [block]) h
  simp [unreachedOutput, block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this
  have h' : γ * (γ - 1) = 0 := by linear_combination this
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact hγ0 h0
  · exact hγ1 (sub_eq_zero.mp h1)

/-- First of two inputs with the same solutions. -/
def sameInput₀ : Triple (Label K) := ((2, 1, 3), (-1, 2, 1), (3, -2, 1))

/-- Second of two inputs with the same solutions. -/
def sameInput₁ : Triple (Label K) := ((2, 3 / 2, 9 / 2), (-1, 4, 2), (2, -4 / 3, 1 / 2))

variable [CharZero K]

theorem sameInput_ne : (sameInput₀ : Triple (Label K)) ≠ sameInput₁ := by
  simp [sameInput₀, sameInput₁]

theorem reverse_sameInput : reverse (-1 : K) sameInput₀ = reverse (-1) sameInput₁ := by
  simp only [sameInput₀, sameInput₁, reverse]
  congr 1 <;> norm_num

/-- The two inputs have the same input-side product, hence the same solutions. -/
theorem same_solutions (q' : Triple (Label K)) :
    LocalEquation (block (-1)) sameInput₀ q' ↔ LocalEquation (block (-1)) sameInput₁ q' := by
  rw [localEquation_iff, localEquation_iff, reverse_sameInput]

theorem domain_sameInput₀ : Domain (-1 : K) sameInput₀ := by
  simp only [Domain, sameInput₀, reverse, Entries.guard, Entries.Δ, Entries.N, Entries.P,
    Entries.E, Entries.G, Entries.F1, Entries.F2, Entries.F3]
  norm_num

theorem domain_sameInput₁ : Domain (-1 : K) sameInput₁ := by
  rw [Domain, ← reverse_sameInput]
  exact domain_sameInput₀

/-- The local map is not injective on its uniqueness domain. -/
theorem localMap_eq :
    localMap (-1 : K) sameInput₀ = localMap (-1) sameInput₁ ∧
      (sameInput₀ : Triple (Label K)) ≠ sameInput₁ :=
  ⟨by rw [localMap, localMap, reverse_sameInput], sameInput_ne⟩

end Hypersurface

end IntegrableSystems.Simplex.TGL2Algebraic
