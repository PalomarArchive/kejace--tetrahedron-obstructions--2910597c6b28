module

public import IntegrableSystems.Simplex.TGL2Birational.Claim
public import IntegrableSystems.Simplex.TGL2BirSurface2.Witness

/-!
# T-GL2-BIR is false for a label surface outside every Borel subgroup

`TGL2Birational.BirationalClaim K n` states conjecture T-GL2-BIR for the label variety
`X = 𝔸ⁿ` and polynomial families. `TGL2BirSurface.not_birationalClaim_two` refutes it for
`n = 2` with a surface inside the upper-triangular Borel subgroup `B₂`.

`not_birationalClaim_two`: over every field `K` of characteristic zero, `BirationalClaim K 2`
is false, witnessed by the linear family

    A(p, q) = [[p, p - q], [q, 0]],

whose image is the plane `{a = b + c, d = 0}` of `2 × 2` matrices. This surface is contained in
no conjugate of `B₂`: for every invertible `g` some block has `(g⁻¹ A g)₂₁ ≠ 0`
(`not_mem_conj_borel`, over every field with `2 ≠ 0`, including algebraically closed ones).
Its local map and inverse local map are explicit rational maps (`localMap`, `invMap`,
`Family.lean`), all blocks are generically invertible, and the tetrahedron paths differ at a
generic state (`Witness.lean`).

Mechanism. The block is `A = B J` with `B = [[p - q, p], [0, q]]` upper triangular and
`J = [[0, 1], [1, 0]]` (`block_eq_mul_swap`). Hence the triple products become
`B₁₂(u) B₂₃(v) B₁₂(w) P` and `B₂₃(z) B₁₂(y) B₂₃(x) P` with the permutation matrix `P` of
`(1 3)`: both lie in the coset `B₃ P` of the 3 × 3 Borel subgroup, a 6-dimensional variety, and
their fibres on triangular triples are 3-torus orbits that the plane `a = b - d` meets once.
The surface is a translate of a Borel plane, not a conjugate.

Scope. This refutes the conjecture as registered with `X = 𝔸²` and a polynomial (even linear)
family whose image lies in no conjugate of the Borel subgroup, over every field of
characteristic zero. It lies in the translate `B₂ J`; label surfaces contained in no translate
`g B₂ h` are not decided here. Positive characteristic `≠ 2`: `CharPClaim.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirSurface2

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf mapTriple
  conjMap eq_conjMap_iff paths_conjMap_iff pairEquiv pairEquiv_apply)
open IntegrableSystems.Simplex.TGL2Birational (BirationalClaim not_birationalClaim_of)

section Surface

variable {K : Type*} [Field K]

/-- Every block lies in the plane `a = b + c`, `d = 0`. -/
theorem block_plane (l : Label K) :
    block l 1 1 = 0 ∧ block l 0 0 = block l 0 1 + block l 1 0 := by
  obtain ⟨p, q⟩ := l
  simp [block]

/-- The block is an upper-triangular matrix times the swap `J = [[0, 1], [1, 0]]`. -/
theorem block_eq_mul_swap (l : Label K) :
    block l = !![l.1 - l.2, l.1; 0, l.2] * !![0, 1; 1, 0] := by
  obtain ⟨p, q⟩ := l
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

/-- **The surface lies in no conjugate of the Borel subgroup.** If `2 ≠ 0` in `K`, then for
every invertible `g` some block `A` has `(g⁻¹ A g)₂₁ ≠ 0`: the blocks have no common
eigenvector. Two labels suffice, `(1, 0)` and `(0, 1)`. -/
theorem not_mem_conj_borel (h2 : (2 : K) ≠ 0) (g : Matrix (Fin 2) (Fin 2) K)
    (hg : g.det ≠ 0) : ∃ l : Label K, (g⁻¹ * block l * g) 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  -- `(g⁻¹ A g)₂₁ = det⁻¹ (α (A v)₂ - γ (A v)₁)` with `v = (α, γ)` the first column of `g`
  have key : ∀ l : Label K, (g⁻¹ * block l * g) 1 0 =
      g.det⁻¹ * (g 0 0 * (block l * g) 1 0 - g 1 0 * (block l * g) 0 0) := by
    intro l
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', Matrix.mul_assoc]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  have h10 := h (1, 0)
  have h01 := h (0, 1)
  rw [key] at h10 h01
  have hi : g.det⁻¹ ≠ 0 := inv_ne_zero hg
  have e10 := (mul_eq_zero.mp h10).resolve_left hi
  have e01 := (mul_eq_zero.mp h01).resolve_left hi
  simp only [block, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e10 e01
  -- `e10 : γ (α + γ) = 0` up to sign, `e01 : α² + γ² = 0`
  have hγ : g 1 0 = 0 := by
    have h1 : g 1 0 * (g 0 0 + g 1 0) = 0 := by linear_combination -e10
    rcases mul_eq_zero.mp h1 with h1 | h1
    · exact h1
    · have : 2 * g 1 0 ^ 2 = 0 := by
        have hα : g 0 0 = -g 1 0 := by linear_combination h1
        rw [hα] at e01
        linear_combination e01
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp this).resolve_left h2)
  have hα : g 0 0 = 0 := by
    rw [hγ] at e01
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination e01)
  apply hg
  rw [Matrix.det_fin_two, hα, hγ]
  ring

end Surface

section Refutation

variable (K : Type*) [Field K]

/-- The polynomial family `[[p, p - q], [q, 0]]` in the coordinates `p = X 0`, `q = X 1`. -/
noncomputable def polyBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  !![X 0, X 0 - X 1; X 1, 0]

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

/-- **T-GL2-BIR is false on the affine plane, off every Borel subgroup.** Over every field of
characteristic zero the linear family `[[p, p - q], [q, 0]]`, whose image lies in no conjugate
of the Borel subgroup (`not_mem_conj_borel`), has a birational local map: generically one
output for each input and generically one input for each output. The local map fails the
tetrahedron equation at a generic state. -/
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
nonzero determinant whose blocks lie in no conjugate of the Borel subgroup, generic uniqueness
of the output, generic uniqueness of the input, and a generic tetrahedron discrepancy. -/
theorem counterexample :
    (polyBlock K).det ≠ 0 ∧
    (∀ g : Matrix (Fin 2) (Fin 2) K, g.det ≠ 0 →
      ∃ v : Fin 2 → K, (g⁻¹ * evalBlock (polyBlock K) v * g) 1 0 ≠ 0) ∧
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
  refine ⟨polyBlock_det_ne_zero, fun g hg ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := not_mem_conj_borel two_ne_zero g hg
    exact ⟨(pairEquiv K).symm l, by rwa [evalBlock_polyBlock, Equiv.apply_symm_apply]⟩
  · refine generically_local_iff.mono fun x hx q' ↦ ?_
    rw [key, polyMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine generically_inverse_local_iff.mono fun x hx q ↦ ?_
    rw [key, polyInvMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine (generically_discrepancy K).mono fun x hx he ↦ hx.2 ?_
    rw [hS x] at he
    exact (paths_conjMap_iff (pairEquiv K) _ (coordState x)).mp he

end Refutation

end IntegrableSystems.Simplex.TGL2BirSurface2
