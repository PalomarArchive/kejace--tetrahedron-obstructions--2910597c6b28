module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid

/-!
# Label families inside a coordinate hyperplane: a scaling symmetry and cone non-rigidity

Two pointwise facts used in the classification of birational label surfaces inside a coordinate
hyperplane of `GL₂` (`docs/conjectures/s-rigid-hyperplanes.md`).

*Scaling symmetry.* Let `D = diag(l, 1, l⁻¹)`. For blocks with `b = 0` (lower triangular) put
`φ_l [[a, 0], [c, d]] = [[l a, 0], [c, d / l]]`; for blocks with `d = 0` put
`φ_l [[a, b], [c, 0]] = [[l a, b], [c, 0]]`. Then both triple products transform by
`P ↦ D P D` (`fwd_scaleB`, `rev_scaleB`, `fwd_scaleD`, `rev_scaleD`), so the original local
equation of the family `φ_l ∘ A` is equivalent to that of `A` (`localEquation_scaleB_iff`,
`localEquation_scaleD_iff`). This removes one coefficient from the equation of a surface in
`{b = 0}` or `{d = 0}`.

*Cones are never rigid.* If `A y = l • A x` with `l ≠ 0, 1`, then the family is neither right nor
left rigid at `x` (`not_rightRigidAt_of_smul`, `not_leftRigidAt_of_smul`). Four of the six
birational hyperplane families of the classification are cones.

All statements hold over every field.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass GaugeClass3

variable {K X : Type*} [Field K]

/-- The diagonal `diag(l, 1, l⁻¹)`. -/
def dl (l : K) : Matrix (Fin 3) (Fin 3) K := !![l, 0, 0; 0, 1, 0; 0, 0, l⁻¹]

theorem dl_mul_dl_inv {l : K} (hl : l ≠ 0) : dl l * dl l⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dl, Matrix.mul_apply, Fin.sum_univ_succ, hl]

theorem dl_inv_mul_dl {l : K} (hl : l ≠ 0) : dl l⁻¹ * dl l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dl, Matrix.mul_apply, Fin.sum_univ_succ, hl]

/-- The scaling `[[a, 0], [c, d]] ↦ [[l a, 0], [c, d / l]]` of a lower-triangular block. -/
def scaleB (l : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![l * M 0 0, M 0 1; M 1 0, M 1 1 / l]

/-- The scaling `[[a, b], [c, 0]] ↦ [[l a, b], [c, 0]]` of a zero-corner block. -/
def scaleD (l : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![l * M 0 0, M 0 1; M 1 0, M 1 1]

section Products

variable {l : K} (hl : l ≠ 0) {M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) K}
include hl

theorem fwd_scaleB (h₁ : M₁ 0 1 = 0) (h₂ : M₂ 0 1 = 0) (h₃ : M₃ 0 1 = 0) :
    emb12 (scaleB l M₁) * emb13 (scaleB l M₂) * emb23 (scaleB l M₃) =
      dl l * (emb12 M₁ * emb13 M₂ * emb23 M₃) * dl l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleB, dl, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, h₁, h₂, h₃] <;>
    field_simp

theorem rev_scaleB (h₁ : M₁ 0 1 = 0) (h₂ : M₂ 0 1 = 0) (h₃ : M₃ 0 1 = 0) :
    emb23 (scaleB l M₃) * emb13 (scaleB l M₂) * emb12 (scaleB l M₁) =
      dl l * (emb23 M₃ * emb13 M₂ * emb12 M₁) * dl l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleB, dl, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, h₁, h₂, h₃] <;>
    field_simp

theorem fwd_scaleD (h₁ : M₁ 1 1 = 0) (h₂ : M₂ 1 1 = 0) (h₃ : M₃ 1 1 = 0) :
    emb12 (scaleD l M₁) * emb13 (scaleD l M₂) * emb23 (scaleD l M₃) =
      dl l * (emb12 M₁ * emb13 M₂ * emb23 M₃) * dl l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleD, dl, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, h₁, h₂, h₃] <;>
    field_simp

theorem rev_scaleD (h₁ : M₁ 1 1 = 0) (h₂ : M₂ 1 1 = 0) (h₃ : M₃ 1 1 = 0) :
    emb23 (scaleD l M₃) * emb13 (scaleD l M₂) * emb12 (scaleD l M₁) =
      dl l * (emb23 M₃ * emb13 M₂ * emb12 M₁) * dl l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleD, dl, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, h₁, h₂, h₃] <;>
    field_simp

end Products

/-- `D P D = D Q D` with `D = diag(l, 1, l⁻¹)` invertible forces `P = Q`. -/
theorem eq_of_dl_conj {l : K} (hl : l ≠ 0) {P Q : Matrix (Fin 3) (Fin 3) K}
    (h : dl l * P * dl l = dl l * Q * dl l) : P = Q := by
  have := congrArg (fun R ↦ dl l⁻¹ * R * dl l⁻¹) h
  simp only [← Matrix.mul_assoc, dl_inv_mul_dl hl, Matrix.one_mul] at this
  simpa only [Matrix.mul_assoc, dl_mul_dl_inv hl, Matrix.mul_one] using this

variable {A : X → Matrix (Fin 2) (Fin 2) K}

/-- The scaling symmetry of the local equation for a family inside `{b = 0}`. -/
theorem localEquation_scaleB_iff {l : K} (hl : l ≠ 0) (hA : ∀ x, A x 0 1 = 0)
    (q q' : Triple X) :
    LocalEquation (fun x ↦ scaleB l (A x)) q q' ↔ LocalEquation A q q' := by
  unfold LocalEquation
  rw [fwd_scaleB hl (hA _) (hA _) (hA _), rev_scaleB hl (hA _) (hA _) (hA _)]
  exact ⟨eq_of_dl_conj hl, fun h ↦ by rw [h]⟩

/-- The scaling symmetry of the local equation for a family inside `{d = 0}`. -/
theorem localEquation_scaleD_iff {l : K} (hl : l ≠ 0) (hA : ∀ x, A x 1 1 = 0)
    (q q' : Triple X) :
    LocalEquation (fun x ↦ scaleD l (A x)) q q' ↔ LocalEquation A q q' := by
  unfold LocalEquation
  rw [fwd_scaleD hl (hA _) (hA _) (hA _), rev_scaleD hl (hA _) (hA _) (hA _)]
  exact ⟨eq_of_dl_conj hl, fun h ↦ by rw [h]⟩

/-! ### Cones are never rigid -/

theorem smul_eq_mul_dg (l : K) (M : Matrix (Fin 2) (Fin 2) K) : l • M = M * dg l l := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

theorem smul_eq_dg_mul (l : K) (M : Matrix (Fin 2) (Fin 2) K) : l • M = dg l l * M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_succ]

/-- A label `x` with a scalar multiple `l • A x = A y`, `l ≠ 0, 1`, is not right rigid. -/
theorem not_rightRigidAt_of_smul {x y : X} {l : K} (hl : l ≠ 0) (hl1 : l ≠ 1)
    (hy : A y = l • A x) : ¬ RightRigidAt A x := fun h ↦
  hl1 (by
    have h1 := (h y (Units.mk0 l hl) (Units.mk0 l hl) (by rw [hy, smul_eq_mul_dg]; rfl)).1
    simpa using congrArg Units.val h1)

/-- A label `x` with a scalar multiple `l • A x = A y`, `l ≠ 0, 1`, is not left rigid. -/
theorem not_leftRigidAt_of_smul {x y : X} {l : K} (hl : l ≠ 0) (hl1 : l ≠ 1)
    (hy : A y = l • A x) : ¬ LeftRigidAt A x := fun h ↦
  hl1 (by
    have h1 := (h y (Units.mk0 l hl) (Units.mk0 l hl) (by rw [hy, smul_eq_dg_mul]; rfl)).1
    simpa using congrArg Units.val h1)

end IntegrableSystems.Simplex.GaugeClass7
