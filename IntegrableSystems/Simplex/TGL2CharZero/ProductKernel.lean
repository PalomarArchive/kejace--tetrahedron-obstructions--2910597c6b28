module

public import IntegrableSystems.Simplex.TGL2CharZero.Scaling

/-!
# The four-edge tetrahedron defect and the diagonal product kernel

The first-order diagonal contribution to the six-factor product forgets two
parameters. The certified degree-four path difference is supported on a
four-edge circuit in this kernel. A tangent kernel alone does not imply a
nonlinear tetrahedron defect; the endpoint statement uses the existing exact
full-series prefix certificates.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple

variable {k : Type*} [Field k]

/-- Diagonal part of the sum of the six infinitesimal blocks, in plane order. -/
def sixDiagonal (a : Fin 6 → k) : Fin 4 → k :=
  ![a 0 + a 1 + a 3, 2 * a 0 + a 2 + a 4,
    2 * a 1 + 2 * a 2 + a 5, 2 * a 3 + 2 * a 4 + 2 * a 5]

/-- The two free diagonal directions of the six-factor product. -/
def diagonalFibre (u v : k) : Fin 6 → k :=
  ![u, v, -u - v, -u - v, -u + v, 2 * u]

/-- Every displayed fibre direction has zero first-order product contribution. -/
theorem diagonalFibre_mem_kernel (u v : k) : sixDiagonal (diagonalFibre u v) = 0 := by
  ext i
  fin_cases i <;> simp [sixDiagonal, diagonalFibre] <;> ring

/-- The displayed two parameters exhaust the diagonal kernel when six is nonzero. -/
theorem sixDiagonal_eq_zero_iff [NeZero (6 : k)] (a : Fin 6 → k) :
    sixDiagonal a = 0 ↔ a = diagonalFibre (a 0) (a 1) := by
  refine ⟨?_, fun h ↦ (congrArg sixDiagonal h).trans (diagonalFibre_mem_kernel _ _)⟩
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [sixDiagonal] at h0 h1 h2 h3
  have ht : (6 : k) * (a 0 + a 1 + a 2) = 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 - h3
  have hs := (mul_eq_zero.mp ht).resolve_left (NeZero.ne (6 : k))
  ext i
  fin_cases i <;> simp [diagonalFibre]
  · linear_combination hs
  · linear_combination h0
  · linear_combination h1 - hs
  · linear_combination h2 - 2 * hs

/-- The alternating four-edge direction in the order 12,13,23,14,24,34. -/
def cycleDirection : Fin 6 → k := ![0, -1, 1, 1, -1, 0]

/-- The leading four-edge direction is invisible to the diagonal product map. -/
theorem cycleDirection_mem_kernel : sixDiagonal (cycleDirection (k := k)) = 0 := by
  ext i
  fin_cases i <;> simp [sixDiagonal, cycleDirection]

/-- All eighteen degree-four endpoint differences, with the integral witness. -/
theorem path_degree_four_defect [NeZero (6 : k)] (i : Fin 6) (j : Fin 3) :
    coeff 4 (leftPath map (witness k) i j) - coeff 4 (rightPath map (witness k) i j) =
      if j = 0 then 27 * cycleDirection i else 0 := by
  rw [leftPath_prefix k i j 4 (by decide), rightPath_prefix k i j 4 (by decide)]
  fin_cases i <;> fin_cases j <;>
    simp [leftJet4, leftJet3, leftJet2, leftJet1, rightJet4, rightJet3, rightJet2,
      rightJet1, onTriple, unpack, jetOutput0, jetOutput1, jetOutput2, jetOutput3,
      jetOutput4, jetOutput5, jetOutput6, jetOutput7, coeff_X_pow, cycleDirection]

/-- For this witness all coordinates of the two actual paths agree below degree four. -/
theorem paths_agree_below_four [NeZero (6 : k)] :
    StatePrefix 4 (leftPath map (witness k)) (rightPath map (witness k)) := by
  intro i j n hn
  rw [leftPath_prefix k i j n (by omega), rightPath_prefix k i j n (by omega)]
  interval_cases n <;> fin_cases i <;> fin_cases j <;>
    simp [leftJet4, leftJet3, leftJet2, leftJet1, rightJet4, rightJet3, rightJet2,
      rightJet1, onTriple, unpack, jetOutput0, jetOutput1, jetOutput2, jetOutput3,
      jetOutput4, jetOutput5, jetOutput6, jetOutput7, coeff_X_pow]

end IntegrableSystems.Simplex.TGL2CharZero
