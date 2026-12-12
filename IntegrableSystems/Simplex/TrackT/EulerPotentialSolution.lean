module

public import IntegrableSystems.Simplex.TrackT.EulerPotentialBridge

/-!
# The corrected Euler potential has an explicit branch

The actual Euler matrix relation and the corrected squared-cosine ratios imply both
potential branch equations, with the explicit polynomial witness
`H = -(τ₁ τ₂ τ₃) sin φ sin ψ sin θ'`. In particular, they imply the weighted Cayley
hyperdeterminant equation. No square root is chosen, and no lattice reconstruction or
cube-consistency statement is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.EulerPotentialSolution

open EulerPotentialBridge GroupTetrahedronMaps IntegrableSystems.CubeType.Hyperdet

variable {K : Type*} [Field K]

/-- The branch sign is fixed by the supplied Euler sine coordinates. -/
def branchWitness (τ : Fin 8 → K) (s : Fin 6 → K) : K :=
  -(τ 1 * τ 2 * τ 3) * s 0 * s 2 * s 4

/-- The top-right Euler matrix entry determines the shifted middle sine. -/
theorem sine_entry {c s : Fin 6 → K} (h : EulerMatrices c s) :
    s 4 = c 0 * s 1 * c 2 - s 0 * s 2 := by
  have he := congrArg (fun m : Matrix (Fin 3) (Fin 3) K ↦ m 0 2) h
  simp [rotation, emb12, emb13, emb23] at he
  linear_combination he

/-- The rotation identities turn that matrix entry into the signed branch expression. -/
theorem rotation_branch_identity {c s : Fin 6 → K}
    (hrot : RotationCoordinates c s)
    (hs : s 4 = c 0 * s 1 * c 2 - s 0 * s 2) :
    c 0 ^ 2 * c 2 ^ 2 * c 1 ^ 2 - c 0 ^ 2 - c 4 ^ 2 - c 2 ^ 2 + 2 =
      -2 * s 0 * s 2 * s 4 := by
  linear_combination
    c 0 ^ 2 * c 2 ^ 2 * hrot 1 - hrot 4 + (c 2 ^ 2 - 1) * hrot 0 -
      s 0 ^ 2 * hrot 2 + (s 4 + s 0 * s 2 + c 0 * s 1 * c 2) * hs

/-- The four relevant corrected ratios identify the normalized branch residual. -/
theorem residual_from_ratios {e : Fin 3 → K} {τ : Fin 8 → K} {c : Fin 6 → K}
    (hτ : ∀ i, τ i ≠ 0) (hratio : CorrectedRatios e τ c) :
    branchResidual e τ = (τ 1 * τ 2 * τ 3) *
      (c 0 ^ 2 * c 2 ^ 2 * c 1 ^ 2 - c 0 ^ 2 - c 4 ^ 2 - c 2 ^ 2 + 2) := by
  rw [branchResidual, hratio.2.2.1, hratio.1, hratio.2.2.2.2.1, hratio.2.1]
  field_simp [hτ]
  ring

/-- The three radicand factors are the corresponding sine squares with their potentials. -/
theorem product_from_ratios {e : Fin 3 → K} {τ : Fin 8 → K} {c s : Fin 6 → K}
    (hτ : ∀ i, τ i ≠ 0) (hrot : RotationCoordinates c s)
    (hratio : CorrectedRatios e τ c) :
    branchProduct e τ = branchWitness τ s ^ 2 := by
  have hs (i : Fin 6) : s i ^ 2 = 1 - c i ^ 2 := by linear_combination hrot i
  simp only [branchProduct, branchWitness, mul_pow, neg_sq, hs,
    hratio.2.2.1, hratio.1, hratio.2.1]
  field_simp [hτ]

/-- The literal corrected Euler hypotheses determine both branch equations explicitly.
This stronger witness theorem does not require `2 ≠ 0`. -/
theorem branch_relation {e : Fin 3 → K} {τ : Fin 8 → K} {c s : Fin 6 → K}
    (hregular : Regular e τ) (hrot : RotationCoordinates c s)
    (hratio : CorrectedRatios e τ c) (hmatrix : EulerMatrices c s) :
    BranchRelation e τ (branchWitness τ s) := by
  constructor
  · rw [residual_from_ratios hregular.2 hratio,
      rotation_branch_identity hrot (sine_entry hmatrix)]
    simp [branchWitness, mul_assoc, mul_comm, mul_left_comm]
  · exact (product_from_ratios hregular.2 hrot hratio).symm

/-- The originally stated corrected Euler-potential obligation holds over every field.
Its characteristic guard is retained exactly, although the explicit witness needs none. -/
theorem eulerPotentialObligation : EulerPotentialObligation K :=
  fun _ _ _ _ _ hregular hrot hratio hmatrix ↦
    ⟨_, branch_relation hregular hrot hratio hmatrix⟩

/-- Corrected Euler potentials satisfy the weighted Cayley hyperdeterminant equation.
This is a local implication on the original nonzero chart. -/
theorem hyperdet_of_euler {e : Fin 3 → K} {τ : Fin 8 → K} {c s : Fin 6 → K}
    (hregular : Regular e τ) (hrot : RotationCoordinates c s)
    (hratio : CorrectedRatios e τ c) (hmatrix : EulerMatrices c s) :
    MvPolynomial.eval τ (hyperdetEta (e 0) (e 1) (e 2)) = 0 :=
  branch_implies_hyperdet e τ (branchWitness τ s) (hregular.2 0)
    (branch_relation hregular hrot hratio hmatrix)

/-- The original nonzero potential chart contains the identity-rotation control over every field.
In any field with `2 ≠ 0`, this also satisfies every hypothesis of the original obligation. -/
theorem identity_control :
    Regular (fun _ : Fin 3 ↦ (1 : K)) (fun _ : Fin 8 ↦ 1) ∧
      RotationCoordinates (fun _ : Fin 6 ↦ (1 : K)) (fun _ ↦ 0) ∧
      CorrectedRatios (fun _ : Fin 3 ↦ (1 : K)) (fun _ : Fin 8 ↦ 1)
        (fun _ : Fin 6 ↦ 1) ∧
      EulerMatrices (fun _ : Fin 6 ↦ (1 : K)) (fun _ ↦ 0) := by
  norm_num [Regular, RotationCoordinates, CorrectedRatios, EulerMatrices,
    rotation, emb12, emb13, emb23]

end IntegrableSystems.Simplex.TrackT.EulerPotentialSolution
