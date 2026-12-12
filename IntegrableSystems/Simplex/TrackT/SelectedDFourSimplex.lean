module

public import IntegrableSystems.Simplex.TrackT.SelectedDSlaving

/-!
# The selected D map satisfies the full four-simplex equation

The hypotheses are exactly the ten actual denominator charts of the published
map. No raw-factorization uniqueness or unproved local-to-global principle is used.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedDSlaving

variable {K : Type*} [Field K]

set_option maxHeartbeats 2000000 in
/-- The selected map satisfies the full four-simplex identity on all ten actual charts. -/
theorem fourSimplex (s : FourSimplex.State (Fin 3 → K))
    (h : FourSimplex.PathsRegular map Regular s) :
    FourSimplex.leftPath map s = FourSimplex.rightPath map s := by
  simp [FourSimplex.PathsRegular, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE,
    onQuadruple, readQuadruple, map, Regular] at h
  rcases h with ⟨⟨h11, h12, h22⟩, ⟨h41, h42, h52⟩, ⟨_, _, h72⟩,
    ⟨⟨h61, _⟩, _, _⟩, ⟨_, h62, h82⟩, _, ⟨h51, _, _⟩, _⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [FourSimplex.leftPath, FourSimplex.rightPath, FourSimplex.stepA,
      FourSimplex.stepB, FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE,
      onQuadruple, readQuadruple, map]
  all_goals field_simp


/-- All ten actual path charts are simultaneously nonempty over every field. -/
theorem pathsRegular_control :
    FourSimplex.PathsRegular map Regular (fun (_ : Fin 10) (_ : Fin 3) ↦ (1 : K)) := by
  simp [FourSimplex.PathsRegular, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE,
    onQuadruple, readQuadruple, map, Regular]

end IntegrableSystems.Simplex.TrackT.SelectedDSlaving
