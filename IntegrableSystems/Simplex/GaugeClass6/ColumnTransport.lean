module

public import IntegrableSystems.Simplex.GaugeClass4.LocalGauge

/-!
# Column directions of the first output are affine in those of the first input

For a block `M = [[a, b], [c, d]]` let `η = c/a` and `σ = b/d` (the column directions; they are
unchanged by right multiplication by diagonal matrices, so a right relation `M ↦ M · diag(α, β)`
fixes them). For every local solution `(x, y, z) ↦ (u, v, w)` of every shared family:

    η_u = (a_z / a_y) η_x + b_z c_y / a_y,
    σ_u = (d_z Δ_y / (d_y Δ_z)) σ_x − b_y c_z / (d_y Δ_z).

So the column-direction map `γ = (η, σ)` intertwines the first-slot map `x ↦ u` (for fixed
`y, z`) with an element of `Aff(1) × Aff(1)`; at `y = z` it is the translation by
`b c · (1/a, −1/(d Δ))`. These are the identities behind the (unformalized) covering argument that
unique outputs force generic right-rigidity for irreducible surfaces outside the coordinate
hyperplanes (`docs`-level argument: the lifted translations fix the branch locus of `γ`, which is
then empty, and `𝔸²` has no connected finite étale covers in characteristic `0`).

`colDir_eta`, `colDir_sigma` are the cleared polynomial forms (no hypotheses).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass6

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge

variable {K X : Type*} [Field K] (A : X → Matrix (Fin 2) (Fin 2) K)

/-- `c_u (a_x a_y) = a_u (a_x b_z c_y + a_z c_x)`: the `(1,0)` entry against the `(0,0)` entry. -/
theorem colDir_eta {x y z u v w : X} (hq : LocalEquation A (x, y, z) (u, v, w)) :
    A u 1 0 * (A x 0 0 * A y 0 0) =
      A u 0 0 * (A x 0 0 * A z 0 1 * A y 1 0 + A z 0 0 * A x 1 0) := by
  unfold LocalEquation at hq
  have h0 := congrFun (congrFun hq 0) 0
  have h1 := congrFun (congrFun hq 1) 0
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at h0 h1
  linear_combination (-(A u 1 0)) * h0 + A u 0 0 * h1

/-- `b_u (d_x d_y Δ_z) = d_u (b_x a_y d_y d_z − b_x b_y c_y d_z − d_x b_y c_z)`: two `2 × 2`
minors of the product. -/
theorem colDir_sigma {x y z u v w : X} (hq : LocalEquation A (x, y, z) (u, v, w)) :
    A u 0 1 * (A x 1 1 * A y 1 1 * (A z).det) =
      A u 1 1 * (A x 0 1 * A y 0 0 * A y 1 1 * A z 1 1 - A x 0 1 * A y 0 1 * A y 1 0 * A z 1 1 -
        A x 1 1 * A y 0 1 * A z 1 0) := by
  unfold LocalEquation at hq
  set L := emb12 (A u) * emb13 (A v) * emb23 (A w) with hL
  set R := emb23 (A z) * emb13 (A y) * emb12 (A x) with hR
  have m1 : L 1 1 * L 2 2 - L 1 2 * L 2 1 = A u 1 1 * A v 1 1 * (A w).det := by
    simp [hL, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_fin_two]; ring
  have m2 : L 0 1 * L 2 2 - L 0 2 * L 2 1 = A u 0 1 * A v 1 1 * (A w).det := by
    simp [hL, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_fin_two]; ring
  have n1 : R 1 1 * R 2 2 - R 1 2 * R 2 1 = A x 1 1 * A y 1 1 * (A z).det := by
    simp [hR, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_fin_two]; ring
  have n2 : R 0 1 * R 2 2 - R 0 2 * R 2 1 = A x 0 1 * A y 0 0 * A y 1 1 * A z 1 1 -
      A x 0 1 * A y 0 1 * A y 1 0 * A z 1 1 - A x 1 1 * A y 0 1 * A z 1 0 := by
    simp [hR, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_fin_two]; ring
  rw [hq] at m1 m2
  linear_combination (-(A u 0 1)) * n1 + A u 0 1 * m1 + A u 1 1 * n2 - A u 1 1 * m2

end IntegrableSystems.Simplex.GaugeClass6
