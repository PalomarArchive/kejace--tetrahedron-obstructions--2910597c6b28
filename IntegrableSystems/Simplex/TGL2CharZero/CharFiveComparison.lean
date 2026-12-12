module

public import IntegrableSystems.Simplex.TGL2CharZero.Scaling
public import IntegrableSystems.Simplex.TrackT.FormalNeighborhoodCounterexample

/-!
# Comparison with the characteristic-five baseline

Six is invertible in `𝔽₅`, so the general construction applies to `k = 𝔽₅`.
There it has the same block and, by global uniqueness, the same local map as
`TrackT.FormalNeighborhoodLax`. The general coefficients `0` and `1/9` of the
unit witness reduce to the values `0` and `4` of the characteristic-five
theorem. This is a consistency check; the characteristic-zero result does not
depend on it.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open PowerSeries
open IntegrableSystems.Simplex.TrackT
open IntegrableSystems.Simplex.RefactorizationPrinciple

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : NeZero (6 : ZMod 5) := ⟨by decide⟩

/-- Over `𝔽₅` the block is the block of the baseline. -/
theorem block_charFive : block (k := ZMod 5) = FormalNeighborhoodLax.block := rfl

/-- Over `𝔽₅` the local map is the local map of the baseline, by global uniqueness. -/
theorem map_charFive : map (k := ZMod 5) = FormalNeighborhoodLax.map := by
  funext q
  exact (FormalNeighborhoodLax.local_iff q _).mp ((local_iff q (map q)).mpr rfl)

/-- The unit witness is the witness of the baseline. -/
theorem unitWitness_charFive : unitWitness (ZMod 5) = FormalNeighborhoodLax.witness := rfl

/-- The general value `1/9` gives the baseline value `4` on the right path. -/
theorem rightPath_coeff_charFive :
    coeff 4 (rightPath FormalNeighborhoodLax.map FormalNeighborhoodLax.witness 1 0) = 4 := by
  rw [← map_charFive, ← unitWitness_charFive, unit_rightPath_coeff]
  exact inv_eq_of_mul_eq_one_right (by decide : (9 : ZMod 5) * 4 = 1)

/-- The general value `0` gives the baseline value `0` on the left path. -/
theorem leftPath_coeff_charFive :
    coeff 4 (leftPath FormalNeighborhoodLax.map FormalNeighborhoodLax.witness 1 0) = 0 := by
  rw [← map_charFive, ← unitWitness_charFive, unit_leftPath_coeff]

end IntegrableSystems.Simplex.TGL2CharZero
