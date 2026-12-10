import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Comparator challenge: flagship statements (pilot)

Trusted statements importing ONLY Mathlib, judged by `lake comparator`
(Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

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
