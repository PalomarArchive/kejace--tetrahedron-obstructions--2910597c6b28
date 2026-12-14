module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Comparator challenge: Newton polytope classifications for tetrahedron refactorization

Trusted statements importing ONLY Mathlib, judged by `lake comparator`
(Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- Integer lattice of 3-variable Laurent exponents (`(a, b, c)` on `H_d = {d = 0}`,
or `(a, c, d)` on `H_b = {b = 0}`). -/
abbrev Z3 := Fin 3 → ℤ
/-- `3 × 3` integer character matrix acting on row exponent vectors via `Matrix.vecMul`. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ
/-- Ambient real 3-space `ℝ³` containing Newton polytopes. -/
abbrev R3 := Fin 3 → ℝ

/-!
### Character matrix triples (`d0F`, `d0R`, `b0F`, `b0R`)

On the coordinate hyperplanes `H_d = {d = 0}` (coordinates `(a, b, c)`) and `H_b = {b = 0}`
(coordinates `(a, c, d)`), the forward three-factor gauge torus `T_F` of Theorem 3.3 preserves
`A₁₂(A₁) A₁₃(A₂) A₂₃(A₃)` via
`A₁ ↦ A₁ diag(λ, μ)`, `A₂ ↦ diag(λ⁻¹, 1) A₂ diag(1, ν)`, `A₃ ↦ diag(μ⁻¹, ν⁻¹) A₃`,
while the reverse gauge torus `T_R` preserves `A₂₃(A₃) A₁₃(A₂) A₁₂(A₁)` via
`A₁ ↦ diag(τ₁⁻¹, τ₂⁻¹) A₁`, `A₂ ↦ diag(1, τ₃⁻¹) A₂ diag(τ₁, 1)`, `A₃ ↦ A₃ diag(τ₂, τ₃)`.

Each triple below gives the three `3 × 3` character matrices on slots `(0, 1, 2) = (12, 13, 23)`
with row `r` recording the torus character of coordinate `r`, expressed in a unimodular torus
basis (`U ∈ GL₃(ℤ)`, `|det U| = 1`, which preserves `setMixedVolume`):
- `d0F`: forward torus `T_F` on `H_d = {d = 0}` in coords `(a, b, c)`, with basis change
  `U = !![-1, 0, -1; 0, -1, 0; 0, 0, -1]` (`det U = -1`).
- `d0R`: reverse torus `T_R` on `H_d = {d = 0}` in coords `(a, b, c)`, with basis change
  `U = !![1, 1, 0; 0, 0, 1; 0, 1, 0]` (`det U = -1`).
- `b0F`: forward torus `T_F` on `H_b = {b = 0}` in coords `(a, c, d)`, with basis change
  `U = -1` (`det U = -1`).
- `b0R`: reverse torus `T_R` on `H_b = {b = 0}` in coords `(a, c, d)`, with basis change
  `U = !![1, 0, 1; 0, 1, 0; 0, 0, 1]` (`det U = 1`).
-/

/-- Forward three-factor gauge-torus character matrices on `H_d = {d = 0}` (slots `(12, 13, 23)`). -/
def d0F : Fin 3 → Mat3 :=
  ![!![-1, 0, -1; 0, -1, 0; -1, 0, -1], !![1, 0, 1; 1, 0, 0; 0, 0, 0], !![0, 1, 0; 0, 1, 0; 0, 0, 1]]

/-- Reverse three-factor gauge-torus character matrices on `H_d = {d = 0}` (slots `(12, 13, 23)`). -/
def d0R : Fin 3 → Mat3 :=
  ![!![-1, -1, 0; -1, -1, 0; 0, 0, -1], !![1, 1, 0; 0, 0, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 0, 0, 1]]

/-- Forward three-factor gauge-torus character matrices on `H_b = {b = 0}` (slots `(12, 13, 23)`). -/
def b0F : Fin 3 → Mat3 :=
  ![!![-1, 0, 0; -1, 0, 0; 0, -1, 0], !![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 0, 1; 0, 0, 1]]

/-- Reverse three-factor gauge-torus character matrices on `H_b = {b = 0}` (slots `(12, 13, 23)`). -/
def b0R : Fin 3 → Mat3 :=
  ![!![-1, 0, -1; 0, -1, 0; 0, -1, 0], !![1, 0, 1; 1, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 1, 0; 0, 0, 1]]

/-- Canonical inclusion `ℤ³ → ℝ³`. -/
def embed : Z3 →+ R3 where
  toFun p i := (p i : ℝ)
  map_zero' := by ext i; simp
  map_add' p q := by ext i; simp

/-- Lattice polytope `conv(A) ⊆ ℝ³` spanned by a finite set of integer exponent vectors `A`. -/
def hull (A : Finset Z3) : Set R3 := convexHull ℝ (embed '' (A : Set Z3))

/-- Linear image map `x ↦ x · B` on row vectors in `ℝ³`, corresponding to the pullback of
Laurent monomials under the torus homomorphism with character matrix `B`. -/
def realRowImage (B : Mat3) : R3 →ₗ[ℝ] R3 where
  toFun x := Matrix.vecMul x (B.map (Int.castRingHom ℝ))
  map_add' x y := Matrix.add_vecMul _ x y
  map_smul' r x := Matrix.smul_vecMul r x _

/-- Predicate asserting that `N ⊆ ℝ³` is the convex hull of a finite set of integer lattice points. -/
def IsLatticePolytope (N : Set R3) : Prop := ∃ A : Finset Z3, N = hull A

/-- Lattice-normalized 3D mixed volume computed via the inclusion–exclusion polarization of
Lebesgue volume on Minkowski sums. For compact convex bodies `P, Q, R ⊆ ℝ³`, this equals
`3! · MV(P, Q, R)` under the normalization `MV(K, K, K) = vol(K)`, i.e., the integer
Bernstein–Kushnirenko root count (so `setMixedVolume K K K = 6 · vol(K)` and a unit lattice
simplex has normalized mixed volume `1`). -/
def setMixedVolume (P Q R : Set R3) : ℝ :=
  if P = ∅ ∨ Q = ∅ ∨ R = ∅ then 0 else
    (volume (P + Q + R)).toReal - (volume (P + Q)).toReal -
      (volume (P + R)).toReal - (volume (Q + R)).toReal +
      (volume P).toReal + (volume Q).toReal + (volume R).toReal

/-- Characteristic mixed volume `MV(N · B₀, N · B₁, N · B₂)` of a polytope `N ⊆ ℝ³` under a
character-matrix triple `B : Fin 3 → Mat3`, using row-vector images `realRowImage (B i) '' N`. -/
def polytopeCharacteristicMV (B : Fin 3 → Mat3) (N : Set R3) : ℝ :=
  setMixedVolume (realRowImage (B 0) '' N) (realRowImage (B 1) '' N)
    (realRowImage (B 2) '' N)

/-- Surviving `H_d` Newton polytope `T`. -/
def d0T : Finset Z3 := {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}
/-- Surviving `H_d` Newton polytope `-T`. -/
def d0MinusT : Finset Z3 := d0T.image Neg.neg
/-- Surviving `H_d` Newton polytope `D₂`. -/
def d0D2 : Finset Z3 := {![0, 0, 1], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1]}
/-- Surviving `H_d` Newton polytope `D₃`. -/
def d0D3 : Finset Z3 := {![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 1, 0]}

/-- Surviving `H_b` Newton polytope `B₁`. -/
def b0B1 : Finset Z3 := {![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]}
/-- Surviving `H_b` Newton polytope `B₂`. -/
def b0B2 : Finset Z3 := {![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]}
/-- Surviving `H_b` Newton polytope `B₃`. -/
def b0B3 : Finset Z3 := {![0, 1, 1], ![0, 2, 0], ![1, 0, 1]}
/-- Surviving `H_b` Newton polytope `B₄`. -/
def b0B4 : Finset Z3 := {![0, 2, 0], ![1, 0, 1], ![1, 1, 0]}

/-- `N` is a lattice translate `{t} + conv(A)` of the polytope spanned by `A : Finset Z3`. -/
def IsLatticeTranslateOf (N : Set R3) (A : Finset Z3) : Prop :=
  ∃ t : Z3, N = {embed t} + hull A

/-- **Manuscript Theorem 6.8 (`H_d` locus):** A lattice polytope `N ⊆ ℝ³` of dimension `≥ 1`
satisfies `MV_F(N) = MV_R(N) = 1` for the `H_d = {d = 0}` forward/reverse character triples
`d0F, d0R` if and only if `N` is a lattice translate of `T`, `-T`, `D₂`, or `D₃`. -/
theorem thm_polytopes_d0 (N : Set R3) (hN : IsLatticePolytope N) :
    (1 ≤ Module.finrank ℝ (affineSpan ℝ N).direction ∧
      polytopeCharacteristicMV d0F N = 1 ∧ polytopeCharacteristicMV d0R N = 1) ↔
      IsLatticeTranslateOf N d0T ∨ IsLatticeTranslateOf N d0MinusT ∨
        IsLatticeTranslateOf N d0D2 ∨ IsLatticeTranslateOf N d0D3 := by
  sorry

/-- **Manuscript Theorem 6.8 (`H_b` locus):** A lattice polytope `N ⊆ ℝ³` of dimension `≥ 1`
satisfies `MV_F(N) = MV_R(N) = 1` for the `H_b = {b = 0}` forward/reverse character triples
`b0F, b0R` if and only if `N` is a lattice translate of `B₁`, `B₂`, `B₃`, or `B₄`. -/
theorem thm_polytopes_b0 (N : Set R3) (hN : IsLatticePolytope N) :
    (1 ≤ Module.finrank ℝ (affineSpan ℝ N).direction ∧
      polytopeCharacteristicMV b0F N = 1 ∧ polytopeCharacteristicMV b0R N = 1) ↔
      IsLatticeTranslateOf N b0B1 ∨ IsLatticeTranslateOf N b0B2 ∨
        IsLatticeTranslateOf N b0B3 ∨ IsLatticeTranslateOf N b0B4 := by
  sorry

end IntegrableSystems.Simplex.TetrahedronPolytopes
