module

public import IntegrableSystems.Simplex.TGL2Birational.Claim
public import IntegrableSystems.Simplex.TGL2BirSurface.Witness

/-!
# T-GL2-BIR is false on the affine plane: a birational surface family in the Borel subgroup

`TGL2Birational.BirationalClaim K n` states conjecture T-GL2-BIR for the label variety
`X = 𝔸ⁿ` and polynomial families: if the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)

has generically exactly one output for each input (the map `R`) and generically exactly one
input for each output (the map `R'`), then `R` satisfies the tetrahedron equation at a generic
state. `TGL2Birational.not_birationalClaim_three` refutes it for `n = 3`.

`not_birationalClaim_two`: over every field `K` of characteristic zero, `BirationalClaim K 2`
is false. The family is

    A(t, d) = [[1 + t + t d, t d], [0, d]],

a polynomial parametrization of the surface `a d = b d + b + d` inside the upper-triangular
Borel subgroup (`block_surface`, `t = b / d`). The surface is closed under matrix inversion
(`block_mul_block_invLabel`). Its local map and inverse local map are explicit rational maps
(`localMap`, `invMap`, `Family.lean`), all blocks are generically invertible, and the
tetrahedron paths differ at a generic state (`Witness.lean`).

Mechanism. For upper-triangular blocks the fibres of each triple product on `B₂³` are single
orbits of a 3-torus, and the surface meets a generic orbit of either torus exactly once; this
is the surface analogue of the hyperplane family of `TGL2Birational`. The torus fibres do not
compose to a gauge symmetry of the six-factor products, and the tetrahedron equation fails.

Scope. This refutes the conjecture as registered with `X = 𝔸²` and a polynomial family over
every field of characteristic zero, including algebraically closed ones. The family is
triangular, so it does not decide the case of surfaces that are not contained in a Borel
subgroup. Label curves (`dim X = 1`) and positive characteristic are not treated.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirSurface

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf mapTriple
  conjMap eq_conjMap_iff paths_conjMap_iff pairEquiv pairEquiv_apply)
open IntegrableSystems.Simplex.TGL2Birational (BirationalClaim not_birationalClaim_of)

section Surface

variable {K : Type*} [Field K]

/-- Every block lies in the surface `a d = b d + b + d` of upper-triangular matrices. -/
theorem block_surface (l : Label K) :
    block l 1 0 = 0 ∧
      block l 0 0 * block l 1 1 = block l 0 1 * block l 1 1 + block l 0 1 + block l 1 1 := by
  obtain ⟨t, d⟩ := l
  refine ⟨by simp [block], ?_⟩
  simp only [block, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  ring

/-- The label of the inverse block. -/
def invLabel (l : Label K) : Label K := (-(l.1 * l.2) / (1 + l.1 + l.1 * l.2), 1 / l.2)

/-- The surface is closed under inversion: `block (invLabel l)` is the inverse of `block l`
when the block is invertible. -/
theorem block_mul_block_invLabel (l : Label K) (h : (block l).det ≠ 0) :
    block l * block (invLabel l) = 1 := by
  obtain ⟨t, d⟩ := l
  rw [block_det, blockDet] at h
  have ha : 1 + t + t * d ≠ 0 := left_ne_zero_of_mul h
  have hd : d ≠ 0 := right_ne_zero_of_mul h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, invLabel, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

end Surface

section Refutation

variable (K : Type*) [Field K]

/-- The polynomial family `[[1 + t + t d, t d], [0, d]]` in the coordinates `t = X 0`,
`d = X 1`. -/
noncomputable def polyBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  !![1 + X 0 + X 0 * X 1, X 0 * X 1; 0, X 1]

variable {K}

theorem polyBlock_det_ne_zero : (polyBlock K).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![0, 1] : Fin 2 → K)) h
  simp [polyBlock, Matrix.det_fin_two] at he

/-- The polynomial family evaluates to `block`. -/
theorem evalBlock_polyBlock (v : Fin 2 → K) :
    evalBlock (polyBlock K) v = block (pairEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, polyBlock, block]

variable (K)

/-- The explicit local map of the family on labels `Fin 2 → K`. -/
def polyMap : Triple (Fin 2 → K) → Triple (Fin 2 → K) := conjMap (pairEquiv K) localMap

/-- The explicit inverse local map of the family on labels `Fin 2 → K`. -/
def polyInvMap : Triple (Fin 2 → K) → Triple (Fin 2 → K) := conjMap (pairEquiv K) invMap

variable [CharZero K]

/-- **T-GL2-BIR is false on the affine plane.** Over every field of characteristic zero the
polynomial surface family `[[1 + t + t d, t d], [0, d]]` has a birational local map:
generically one output for each input and generically one input for each output. The local
map fails the tetrahedron equation at a generic state. -/
theorem not_birationalClaim_two : ¬ BirationalClaim K 2 :=
  not_birationalClaim_of (pairEquiv K) (polyBlock K) polyBlock_det_ne_zero block
    evalBlock_polyBlock localMap invMap coordTriple coordState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    (generically_local_iff.mono fun _ hx ↦ hx.2.1)
    (generically_inverse_local_iff.mono fun _ hx ↦ hx.2.1)
    (not_generically_tetrahedron K)

/-- The counterexample with every part displayed: a polynomial family on the affine plane with
nonzero determinant, generic uniqueness of the output, generic uniqueness of the input, and a
generic tetrahedron discrepancy. -/
theorem counterexample :
    (polyBlock K).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 2 → K ↦
      ∀ q' : Triple (Fin 2 → K),
        LocalEquation (evalBlock (polyBlock K)) (tripleOf x) q' ↔
          q' = polyMap K (tripleOf x)) ∧
    (Generically fun x : Fin 3 × Fin 2 → K ↦
      ∀ q : Triple (Fin 2 → K),
        LocalEquation (evalBlock (polyBlock K)) q (tripleOf x) ↔
          q = polyInvMap K (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (polyMap K) (stateOf x) ≠ rightPath (polyMap K) (stateOf x)) := by
  have key : ∀ q q' : Triple (Fin 2 → K), LocalEquation (evalBlock (polyBlock K)) q q' ↔
      LocalEquation block (mapTriple (pairEquiv K) q) (mapTriple (pairEquiv K) q') := by
    intro q q'
    simp only [LocalEquation, evalBlock_polyBlock, mapTriple]
  have hS : ∀ x : Fin 6 × Fin 2 → K, stateOf x = (pairEquiv K).symm ∘ coordState x := by
    intro x
    funext k i
    fin_cases i <;> rfl
  refine ⟨polyBlock_det_ne_zero, ?_, ?_, ?_⟩
  · refine generically_local_iff.mono fun x hx q' ↦ ?_
    rw [key, polyMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine generically_inverse_local_iff.mono fun x hx q ↦ ?_
    rw [key, polyInvMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine (generically_discrepancy K).mono fun x hx he ↦ hx.2 ?_
    rw [hS x] at he
    exact (paths_conjMap_iff (pairEquiv K) _ (coordState x)).mp he

/-- T-GL2-BIR fails for polynomial families on affine `n`-space for `n = 2` and `n = 3`. -/
theorem not_birationalClaim_two_and_three :
    ¬ BirationalClaim K 2 ∧ ¬ BirationalClaim K 3 :=
  ⟨not_birationalClaim_two K, TGL2Birational.not_birationalClaim_three K⟩

end Refutation

end IntegrableSystems.Simplex.TGL2BirSurface
