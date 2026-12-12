module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelectedAB

/-!
# The scalar part of the selected B four-simplex equation

The fifth coordinates form a closed monomial subsystem. Its identity is proved
on the actual selected-B path chart, without assuming a theorem for the four
block coordinates. This is one part of the full B obligation, not that obligation.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- The scalar subsystem of the selected B map. -/
def bScalarMap (q : Quadruple K) : Quadruple K :=
  (q.1, q.2.1, q.2.1 * q.2.2.2, q.2.2.1 / q.2.1)

/-- The scalar paths agree when the three cancellation pivots are nonzero. -/
theorem bScalar_fourSimplex (s : FourSimplex.State K)
    (he : s 4 ≠ 0) (hf : s 5 ≠ 0) (hg : s 6 ≠ 0) :
    FourSimplex.leftPath bScalarMap s = FourSimplex.rightPath bScalarMap s := by
  funext i
  fin_cases i <;>
    simp [FourSimplex.leftPath, FourSimplex.rightPath, FourSimplex.stepA,
      FourSimplex.stepB, FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE,
      onQuadruple, readQuadruple, bScalarMap, Function.update]
  all_goals field_simp [he, hf, hg]

/-- Taking the fifth coordinate commutes with every supported selected-B move. -/
theorem bScalar_onQuadruple (i j k l : Fin 10) (s : FourSimplex.State (Fin 5 → K)) :
    (fun m ↦ onQuadruple selectedB i j k l s m 4) =
      onQuadruple bScalarMap i j k l (fun m ↦ s m 4) := by
  funext m
  simp only [onQuadruple, readQuadruple, Function.update_apply]
  split_ifs <;> rfl

/-- Projection of both five-step paths to the closed scalar subsystem. -/
theorem bScalar_paths (s : FourSimplex.State (Fin 5 → K)) :
    (fun i ↦ FourSimplex.leftPath selectedB s i 4) =
      FourSimplex.leftPath bScalarMap (fun i ↦ s i 4) ∧
    (fun i ↦ FourSimplex.rightPath selectedB s i 4) =
      FourSimplex.rightPath bScalarMap (fun i ↦ s i 4) := by
  simp only [FourSimplex.leftPath, FourSimplex.rightPath, FourSimplex.stepA,
    FourSimplex.stepB, FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE,
    bScalar_onQuadruple, and_self]

/-- The actual selected B paths agree in every fifth coordinate on their actual local charts. -/
theorem selectedB_scalar_fourSimplex (s : FourSimplex.State (Fin 5 → K))
    (h : FourSimplex.PathsRegular selectedB (fun q ↦ ABRegular q.1 q.2.1 q.2.2.1) s) :
    ∀ i, FourSimplex.leftPath selectedB s i 4 = FourSimplex.rightPath selectedB s i 4 := by
  rcases h with ⟨_, hB, _, _, _, hE', hD', _, _, _⟩
  have he : s 4 4 ≠ 0 := by
    simpa [FourSimplex.stepA, onQuadruple, readQuadruple, Function.update] using hB.2.2.2.2
  have hg : s 6 4 ≠ 0 := hE'.2.2.2.2
  have hf : s 5 4 ≠ 0 := by
    simpa [FourSimplex.stepE, onQuadruple, readQuadruple, Function.update] using hD'.2.2.2.2
  exact congrFun ((bScalar_paths s).1.trans
    ((bScalar_fourSimplex (fun j ↦ s j 4) he hf hg).trans (bScalar_paths s).2.symm))

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
