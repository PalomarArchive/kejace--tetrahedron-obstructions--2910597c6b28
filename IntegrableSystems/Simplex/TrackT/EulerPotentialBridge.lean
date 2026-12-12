module

public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import IntegrableSystems.Classification.CubeTypeHyperdet

/-!
# Track T5b: the corrected Euler potential target and the branch/hyperdeterminant bridge

Sergeev, arXiv:2303.17726, §1 (1.2), §2 (2.2)–(2.5), read from the local TeX source.
The shifted θ ratio below uses `τ₁₂ τ₂₃`; the printed `τ₁₂ τ₁₃` has a separate proved
obstruction in `EulerPrintedObstruction`. Here `eᵢ` stands for the source's `ηᵢ²`.
The exact branch implies the existing hyperdeterminant equation. The relation between
the Euler matrices and that branch is the named proposition below, now proved with an
explicit witness in `EulerPotentialSolution`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.EulerPotentialBridge

open GroupTetrahedronMaps
open IntegrableSystems.CubeType.Hyperdet

variable {K : Type*} [Field K]

/-- Algebraic rotation, with its sine and cosine recorded separately. -/
def rotation (c s : K) : Matrix (Fin 2) (Fin 2) K := !![c, -s; s, c]

/-- The six angle coordinates are `(φ, θ, ψ, φ', θ', ψ')`. -/
def RotationCoordinates (c s : Fin 6 → K) : Prop := ∀ i, c i ^ 2 + s i ^ 2 = 1

/-- The actual Euler matrix relation (1.2), in the source's direction. -/
def EulerMatrices (c s : Fin 6 → K) : Prop :=
  emb12 (rotation (c 0) (s 0)) * emb13 (rotation (c 1) (s 1)) *
      emb23 (rotation (c 2) (s 2)) =
    emb23 (rotation (c 5) (s 5)) * emb13 (rotation (c 4) (s 4)) *
      emb12 (rotation (c 3) (s 3))

/-- All potential values and coefficients in the chart are nonzero. Cube slots are
`(τ, τ₁, τ₂, τ₃, τ₁₂, τ₁₃, τ₂₃, τ₁₂₃)`. -/
def Regular (e : Fin 3 → K) (τ : Fin 8 → K) : Prop :=
  (∀ i, e i ≠ 0) ∧ ∀ i, τ i ≠ 0

/-- Equations (2.2)–(2.3), with the shifted θ denominator corrected to `τ₁₂ τ₂₃`.
The convention is `e 0 = η₁²`, `e 1 = η₂²`, `e 2 = η₃²`. -/
def CorrectedRatios (e : Fin 3 → K) (τ : Fin 8 → K) (c : Fin 6 → K) : Prop :=
  c 2 ^ 2 = e 0 * τ 0 * τ 6 / (τ 2 * τ 3) ∧
  c 4 ^ 2 = e 1 * τ 0 * τ 5 / (τ 1 * τ 3) ∧
  c 0 ^ 2 = e 2 * τ 0 * τ 4 / (τ 1 * τ 2) ∧
  c 5 ^ 2 = e 0 * τ 1 * τ 7 / (τ 4 * τ 5) ∧
  c 1 ^ 2 = e 1 * τ 2 * τ 7 / (τ 4 * τ 6) ∧
  c 3 ^ 2 = e 2 * τ 3 * τ 7 / (τ 5 * τ 6)

/-- Left side of (2.4), after multiplication by `τ` and moving the non-branch terms. -/
def branchResidual (e : Fin 3 → K) (τ : Fin 8 → K) : K :=
  e 0 * e 1 * e 2 * τ 0 ^ 2 * τ 7 -
    τ 0 * (e 0 * τ 1 * τ 6 + e 1 * τ 2 * τ 5 + e 2 * τ 3 * τ 4) +
    2 * (τ 1 * τ 2 * τ 3)

/-- The three-factor radicand from (2.5). -/
def branchProduct (e : Fin 3 → K) (τ : Fin 8 → K) : K :=
  (τ 1 * τ 2 - e 2 * τ 0 * τ 4) * (τ 1 * τ 3 - e 1 * τ 0 * τ 5) *
    (τ 2 * τ 3 - e 0 * τ 0 * τ 6)

/-- Both source branch equations, including the sign of `H` in (2.4). -/
def BranchRelation (e : Fin 3 → K) (τ : Fin 8 → K) (H : K) : Prop :=
  branchResidual e τ = 2 * H ∧ H ^ 2 = branchProduct e τ

/-- The precise local Euler-potential obligation, proved in `EulerPotentialSolution`.
It keeps the rotation equations, all six corrected ratios, the matrix relation, and a
single branch variable satisfying both source equations. It asserts no cube consistency. -/
def EulerPotentialObligation (K : Type*) [Field K] : Prop :=
  ∀ (e : Fin 3 → K) (τ : Fin 8 → K) (c s : Fin 6 → K),
    (2 : K) ≠ 0 → Regular e τ → RotationCoordinates c s → CorrectedRatios e τ c →
    EulerMatrices c s → ∃ H, BranchRelation e τ H

/-- The existing ring identity, repackaged in the exact potential slot convention. -/
theorem branch_square_identity (e : Fin 3 → K) (τ : Fin 8 → K) :
    branchResidual e τ ^ 2 - 4 * branchProduct e τ =
      τ 0 ^ 2 * MvPolynomial.eval τ (hyperdetEta (e 0) (e 1) (e 2)) := by
  convert sergeev_square (e 0) (e 1) (e 2)
    (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) (τ 6) (τ 7) using 1
  · rfl
  · simp only [eval_hyperdetEta, Matrix.cons_val]

/-- The source branch equations imply the existing η-hyperdeterminant equation when the
base potential is nonzero. No choice of an unrecorded square root is used. -/
theorem branch_implies_hyperdet (e : Fin 3 → K) (τ : Fin 8 → K) (H : K)
    (hx : τ 0 ≠ 0) (h : BranchRelation e τ H) :
    MvPolynomial.eval τ (hyperdetEta (e 0) (e 1) (e 2)) = 0 := by
  have hid := branch_square_identity e τ
  rw [h.1, ← h.2] at hid
  apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hx)
  linear_combination -hid

end IntegrableSystems.Simplex.TrackT.EulerPotentialBridge
