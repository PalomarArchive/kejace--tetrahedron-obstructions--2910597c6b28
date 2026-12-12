module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Comparator challenge: Tetrahedron Refactorization flagship theorems

Trusted statements importing ONLY Mathlib, judged by `lake comparator`
(Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronColDirEtale

universe u v

theorem finite_formallyEtale_mvPolynomial_bijective
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (n : ℕ) {C : Type v} [CommRing C] [IsDomain C] [Algebra K C]
    [Algebra (MvPolynomial (Fin n) K) C]
    [IsScalarTower K (MvPolynomial (Fin n) K) C]
    [Module.Finite (MvPolynomial (Fin n) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) C] :
    Function.Bijective (algebraMap (MvPolynomial (Fin n) K) C) := by
  sorry

theorem finite_formallyEtale_affinePlane_bijective
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {C : Type v} [CommRing C] [IsDomain C] [Algebra K C]
    [Algebra (MvPolynomial (Fin 2) K) C]
    [IsScalarTower K (MvPolynomial (Fin 2) K) C]
    [Module.Finite (MvPolynomial (Fin 2) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin 2) K) C] :
    Function.Bijective (algebraMap (MvPolynomial (Fin 2) K) C) := by
  sorry

end IntegrableSystems.Simplex.TetrahedronColDirEtale

noncomputable section
open scoped Pointwise
open MeasureTheory

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

abbrev Z3 := Fin 3 → ℤ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev R3 := Fin 3 → ℝ

def d0F : Fin 3 → Mat3 :=
  ![!![-1, 0, -1; 0, -1, 0; -1, 0, -1], !![1, 0, 1; 1, 0, 0; 0, 0, 0], !![0, 1, 0; 0, 1, 0; 0, 0, 1]]

def d0R : Fin 3 → Mat3 :=
  ![!![-1, -1, 0; -1, -1, 0; 0, 0, -1], !![1, 1, 0; 0, 0, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 0, 0, 1]]

def b0F : Fin 3 → Mat3 :=
  ![!![-1, 0, 0; -1, 0, 0; 0, -1, 0], !![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 0, 1; 0, 0, 1]]

def b0R : Fin 3 → Mat3 :=
  ![!![-1, 0, -1; 0, -1, 0; 0, -1, 0], !![1, 0, 1; 1, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 1, 0; 0, 0, 1]]

def embed : Z3 →+ R3 where
  toFun p i := (p i : ℝ)
  map_zero' := by ext i; simp
  map_add' p q := by ext i; simp

def hull (A : Finset Z3) : Set R3 := convexHull ℝ (embed '' (A : Set Z3))

def realRowImage (B : Mat3) : R3 →ₗ[ℝ] R3 where
  toFun x := Matrix.vecMul x (B.map (Int.castRingHom ℝ))
  map_add' x y := Matrix.add_vecMul _ x y
  map_smul' r x := Matrix.smul_vecMul r x _

def IsLatticePolytope (N : Set R3) : Prop := ∃ A : Finset Z3, N = hull A

def setMixedVolume (P Q R : Set R3) : ℝ :=
  if P = ∅ ∨ Q = ∅ ∨ R = ∅ then 0 else
    (volume (P + Q + R)).toReal - (volume (P + Q)).toReal -
      (volume (P + R)).toReal - (volume (Q + R)).toReal +
      (volume P).toReal + (volume Q).toReal + (volume R).toReal

def polytopeCharacteristicMV (B : Fin 3 → Mat3) (N : Set R3) : ℝ :=
  setMixedVolume (realRowImage (B 0) '' N) (realRowImage (B 1) '' N)
    (realRowImage (B 2) '' N)

def d0T : Finset Z3 := {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}
def d0MinusT : Finset Z3 := d0T.image Neg.neg
def d0D2 : Finset Z3 := {![0, 0, 1], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1]}
def d0D3 : Finset Z3 := {![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 1, 0]}

def b0B1 : Finset Z3 := {![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]}
def b0B2 : Finset Z3 := {![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]}
def b0B3 : Finset Z3 := {![0, 1, 1], ![0, 2, 0], ![1, 0, 1]}
def b0B4 : Finset Z3 := {![0, 2, 0], ![1, 0, 1], ![1, 1, 0]}

def IsLatticeTranslateOf (N : Set R3) (A : Finset Z3) : Prop :=
  ∃ t : Z3, N = {embed t} + hull A

theorem thm_polytopes_d0 (N : Set R3) (hN : IsLatticePolytope N) :
    (1 ≤ Module.finrank ℝ (affineSpan ℝ N).direction ∧
      polytopeCharacteristicMV d0F N = 1 ∧ polytopeCharacteristicMV d0R N = 1) ↔
      IsLatticeTranslateOf N d0T ∨ IsLatticeTranslateOf N d0MinusT ∨
        IsLatticeTranslateOf N d0D2 ∨ IsLatticeTranslateOf N d0D3 := by
  sorry

theorem thm_polytopes_b0 (N : Set R3) (hN : IsLatticePolytope N) :
    (1 ≤ Module.finrank ℝ (affineSpan ℝ N).direction ∧
      polytopeCharacteristicMV b0F N = 1 ∧ polytopeCharacteristicMV b0R N = 1) ↔
      IsLatticeTranslateOf N b0B1 ∨ IsLatticeTranslateOf N b0B2 ∨
        IsLatticeTranslateOf N b0B3 ∨ IsLatticeTranslateOf N b0B4 := by
  sorry

end IntegrableSystems.Simplex.TetrahedronPolytopes
