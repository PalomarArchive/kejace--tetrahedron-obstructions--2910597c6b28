module

public import IntegrableSystems.Simplex.TGL2Finite.TwistedTriangular
public import Mathlib.Algebra.Ring.Subring.Units

/-!
# The twisted triangular family over an ordered field

Over a linearly ordered field the positive units have no element of order two. The twisted
family with twist `2` is the explicit set of matrices

    [[g, 0], [0, g]]   and   [[g, b], [0, 4 * g]],     g > 0,  b ≠ 0.

It has the original all-input/all-output local iff and its map is not a tetrahedron map. This
gives a characteristic-zero failure of the invertible shared-family claim with rational
entries and no formal power series; the carrier is infinite.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2Finite

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive unit with square one is one. -/
theorem posSubgroup_sq_eq_one (g : Units.posSubgroup K) (h : g ^ 2 = 1) : g = 1 := by
  have hpos : (0 : K) < ((g : Kˣ) : K) := (Units.mem_posSubgroup _).mp g.2
  have hsq : (((g : Kˣ) : K)) ^ 2 = 1 := by
    have he := congrArg (fun x : Units.posSubgroup K ↦ ((x : Kˣ) : K)) h
    simpa using he
  have hfac : (((g : Kˣ) : K) - 1) * (((g : Kˣ) : K) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact Subtype.ext (Units.ext (sub_eq_zero.mp h1))
  · linarith

/-- The positive unit two. -/
def posTwo : Units.posSubgroup K :=
  ⟨Units.mk0 2 two_ne_zero, (Units.mem_posSubgroup _).mpr (by simp)⟩

theorem posTwo_ne_one : (posTwo : Units.posSubgroup K) ≠ 1 := by
  intro h
  have he := congrArg (fun x : Units.posSubgroup K ↦ ((x : Kˣ) : K)) h
  simp [posTwo] at he

/-- Over every linearly ordered field the invertible shared-family claim fails on the twisted
triangular carrier of positive diagonal labels. -/
theorem not_claim_orderedField :
    ¬ InvertibleLax.Claim K (Units.posSubgroup K × K) :=
  not_claim (Units.posSubgroup K) posTwo posSubgroup_sq_eq_one posTwo_ne_one

/-- The rational instance: a characteristic-zero failure with rational matrix entries. -/
theorem not_claim_rat : ¬ InvertibleLax.Claim ℚ (Units.posSubgroup ℚ × ℚ) :=
  not_claim_orderedField

end IntegrableSystems.Simplex.TGL2Finite
