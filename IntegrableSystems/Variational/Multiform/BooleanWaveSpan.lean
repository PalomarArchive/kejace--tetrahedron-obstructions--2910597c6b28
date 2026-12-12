module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic

/-!
# Multiplicative Boolean waves span the full cube vertex space

This is the tensor-product interpolation identity behind the all-quadratic BKP
three-form obstruction. The algebraic spanning identity holds over every commutative
ring. Nonzero wave values, needed for a regular solution chart, are a separate condition.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.BooleanWaveSpan

open scoped BigOperators

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A local plane-wave factor, with parameter chosen from `1` and `2`. -/
def localWave (sample vertex : Bool) : R := if vertex then (if sample then 2 else 1) else 1

/-- Entries of the inverse of the two-point evaluation matrix. -/
def localCoefficient (target sample : Bool) : R :=
  if target then (if sample then 1 else -1) else (if sample then -1 else 2)

/-- The elementary two-point inverse identity. -/
theorem local_inverse (target vertex : Bool) :
    ∑ sample : Bool, localCoefficient (R := R) target sample * localWave sample vertex =
      if target = vertex then 1 else 0 := by
  cases target <;> cases vertex <;> norm_num [localCoefficient, localWave]

/-- A multiplicative wave on all Boolean vertices. -/
def wave (sample vertex : ι → Bool) : R := ∏ i, localWave (sample i) (vertex i)

/-- Tensor-product interpolation coefficient for a coordinate vector. -/
def coefficient (target sample : ι → Bool) : R :=
  ∏ i, localCoefficient (target i) (sample i)

/-- The product of the local evaluation inverses is an inverse on the whole cube. -/
theorem inverse (target vertex : ι → Bool) :
    ∑ sample : ι → Bool, coefficient (R := R) target sample * wave sample vertex =
      if target = vertex then 1 else 0 := by
  simp only [coefficient, wave, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun i b ↦ localCoefficient (R := R) (target i) b * localWave b (vertex i))]
  simp only [local_inverse, Finset.prod_boole, Finset.mem_univ, forall_const, funext_iff]

/-- Every coordinate vector is an explicit linear combination of multiplicative waves. -/
theorem single_expansion (target : ι → Bool) :
    (Pi.single target (1 : R)) =
      ∑ sample, coefficient (R := R) target sample • wave (R := R) sample := by
  ext vertex
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inverse, Pi.single_apply, eq_comm]

/-- A linear functional vanishing on every wave vanishes on every coordinate vector. -/
theorem linear_single_eq_zero (L : ((ι → Bool) → R) →ₗ[R] R)
    (h : ∀ sample, L (wave sample) = 0) (target : ι → Bool) :
    L (Pi.single target 1) = 0 := by
  simpa [h] using congrArg L (single_expansion (R := R) target)

/-- The multiplicative waves span the full cube field space over every commutative ring. -/
theorem linear_eq_zero_of_waves (L : ((ι → Bool) → R) →ₗ[R] R)
    (h : ∀ sample, L (wave sample) = 0) : L = 0 := by
  apply LinearMap.pi_ext
  intro target r
  have hs : Pi.single target r = r • Pi.single target (1 : R) := by
    simpa only [smul_eq_mul, mul_one] using Pi.single_smul' target r (1 : R)
  simp [hs, linear_single_eq_zero L h target]

end IntegrableSystems.Variational.Multiform.BooleanWaveSpan
