module

public import IntegrableSystems.Simplex.TGL2CharP.Basic
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The triangular family `[[a, γ (1 - a)], [0, d]]` over an arbitrary field: one witness suffices

`TGL2Algebraic/TriangularSlice.lean` proves generic local uniqueness for this family over every
field, and `TGL2Algebraic/Generic.lean` proves that a tetrahedron discrepancy at one regular
point is generic. The characteristic-zero files then evaluate one rational witness. Here the
witness is a hypothesis:

* `tri_not_algebraicClaim_two`: over an infinite field `K`, if `γ ≠ 0` and some state `s` has
  all eight local steps of the two tetrahedron paths in the domain `Domain γ` and different
  path ends, then `AlgebraicClaim K 2` is false. The polynomial family is
  `triBlock γ = [[a, γ (1 - a)], [0, d]]`.

No assumption on the characteristic is made. The witness files of this directory supply such
states in every characteristic.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic

variable {K : Type*} [Field K]

/-- The polynomial family `[[a, γ (1 - a)], [0, d]]` in the coordinates `a = X 0`, `d = X 1`. -/
noncomputable def triBlock (γ : K) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  !![X 0, C γ * (1 - X 0); 0, X 1]

theorem triBlock_det_ne_zero (γ : K) : (triBlock γ).det ≠ 0 := by
  simp [triBlock, Matrix.det_fin_two]

theorem evalBlock_triBlock (γ : K) (v : Fin 2 → K) :
    evalBlock (triBlock γ) v = block γ (pairEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, triBlock, block]

/-- The coordinates of a state of labels `(a, d)`. -/
def triPoint (s : State (Label K)) : Fin 6 × Fin 2 → K := fun i ↦
  if i.2 = 0 then (s i.1).1 else (s i.1).2

omit [Field K] in
theorem pairState_triPoint (s : State (Label K)) : pairState (triPoint s) = s := by
  funext k
  simp [pairState, triPoint]

/-- The coordinates of the first three labels of a state. -/
def triInput (s : State (Label K)) : Fin 3 × Fin 2 → K := fun i ↦
  if i.2 = 0 then (![s 0, s 1, s 2] i.1).1 else (![s 0, s 1, s 2] i.1).2

omit [Field K] in
theorem pairTriple_triInput (s : State (Label K)) :
    pairTriple (triInput s) = readTriple s 0 1 2 := by
  simp [pairTriple, triInput, readTriple]

/-- Generic local uniqueness, from one input in the domain. -/
theorem tri_generically_local_iff {γ : K} (hγ : γ ≠ 0) (x₀ : Fin 3 × Fin 2 → K)
    (h₀ : Domain γ (pairTriple x₀)) :
    Generically fun x : Fin 3 × Fin 2 → K ↦ ∀ q' : Triple (Label K),
      LocalEquation (block γ) (pairTriple x) q' ↔ q' = localMap γ (pairTriple x) :=
  ⟨guardPoly γ, fun h ↦ (domain_pairTriple_iff γ x₀).mp h₀ (by rw [h, map_zero]),
    fun x hx ↦ local_iff hγ _ ((domain_pairTriple_iff γ x).mpr hx)⟩

/-- A witness state gives a generic tetrahedron discrepancy. -/
theorem tri_generically_discrepancy (γ : K) (s : State (Label K))
    (hdom : PathsDomain (localMap γ) (Domain γ) s)
    (hne : leftPath (localMap γ) s ≠ rightPath (localMap γ) s) :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      PathsDomain (localMap γ) (Domain γ) (pairState x) ∧
        leftPath (localMap γ) (pairState x) ≠ rightPath (localMap γ) (pairState x) :=
  ((rationalLocal (Fin 6 × Fin 2) γ).nearAt_discrepancy (ratState_pairState γ (triPoint s))
    (by rwa [pairState_triPoint]) (by rwa [pairState_triPoint])).generically

/-- **A witness refutes T-GL2-ALG on the affine plane.** Over an infinite field, a state at
which all eight local steps of the family `[[a, γ (1 - a)], [0, d]]` (with `γ ≠ 0`) lie in the
domain and the two tetrahedron paths differ refutes `AlgebraicClaim K 2`. -/
theorem tri_not_algebraicClaim_two [Infinite K] {γ : K} (hγ : γ ≠ 0) (s : State (Label K))
    (hdom : PathsDomain (localMap γ) (Domain γ) s)
    (hne : leftPath (localMap γ) s ≠ rightPath (localMap γ) s) : ¬ AlgebraicClaim K 2 := by
  have h₀ : Domain γ (pairTriple (triInput s)) := by
    rw [pairTriple_triInput]
    exact ((pathsDomain_iff _ _ _).mp hdom).1.1
  exact not_algebraicClaim_of (pairEquiv K) (triBlock γ) (triBlock_det_ne_zero γ) (block γ)
    (evalBlock_triBlock γ) (localMap γ) pairTriple pairState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    (tri_generically_local_iff hγ _ h₀)
    (Generically.not_of_not ((tri_generically_discrepancy γ s hdom hne).mono fun _ hx ↦ hx.2))

end IntegrableSystems.Simplex.TGL2CharP
