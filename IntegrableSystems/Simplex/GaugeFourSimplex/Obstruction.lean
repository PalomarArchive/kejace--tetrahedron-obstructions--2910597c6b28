module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

/-!
# Full `3 × 3` blocks: the local tetrahedron equation is not generically solvable

For arbitrary `3 × 3` blocks the output side `L₁₂₃(u) L₁₄₅(v) L₂₄₆(w) L₃₅₆(r)` of the local
tetrahedron equation (`TrackT.LocalTetrahedron3x3.LocalEquation`) always has entry `(6, 1)`
equal to `0`: column `1` (edge `ab`) is moved only by the faces `abc` and `abd`, which never
reach row `6` (edge `cd`). The input side `L₃₅₆(t) L₂₄₆(z) L₁₄₅(y) L₁₂₃(x)` has entry `(6, 1)`

    t₃₁ x₃₁ + t₃₂ x₁₁ y₃₁ + t₃₃ (x₁₁ y₂₁ z₃₂ + x₂₁ z₃₁),

which is a nonzero polynomial on full blocks. So for a generic input of full blocks the local
equation has no output at all (`no_output`), and the same holds on the output side for the
entry `(1, 6)` (`no_input`). This is why the N = 3 construction (a gauge-fixing section of
full blocks, whose three-factor product is dominant onto `GL₃`) has no direct N = 4 analogue
with full blocks: the four-factor products of `GL₃⁴` have image of dimension `36 - 6 = 30`
inside the `35`-dimensional hyperplanes `M₆₁ = 0` (output side) and `M₁₆ = 0` (input side).
The dimension statements are computational evidence (`scripts/cas/gauge_four_simplex/`);
only the two entry identities below are proved here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeFourSimplex

open Matrix
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

variable {K : Type*} [CommRing K]

/-- Entry `(6, 1)` of the output side vanishes for all blocks. -/
theorem output_entry_zero (u v w r : Matrix (Fin 3) (Fin 3) K) :
    (emb123 u * emb145 v * emb246 w * emb356 r) 5 0 = 0 := by
  simp [emb123, emb145, emb246, emb356, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Entry `(6, 1)` of the input side. -/
theorem input_entry (x y z t : Matrix (Fin 3) (Fin 3) K) :
    (emb356 t * emb246 z * emb145 y * emb123 x) 5 0 =
      t 2 0 * x 2 0 + t 2 1 * x 0 0 * y 2 0 + t 2 2 * (x 0 0 * y 1 0 * z 2 1 + x 1 0 * z 2 0) := by
  simp [emb123, emb145, emb246, emb356, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- Entry `(1, 6)` of the input side vanishes for all blocks. -/
theorem input_entry_zero (x y z t : Matrix (Fin 3) (Fin 3) K) :
    (emb356 t * emb246 z * emb145 y * emb123 x) 0 5 = 0 := by
  simp [emb123, emb145, emb246, emb356, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Entry `(1, 6)` of the output side. -/
theorem output_entry (u v w r : Matrix (Fin 3) (Fin 3) K) :
    (emb123 u * emb145 v * emb246 w * emb356 r) 0 5 =
      u 0 2 * r 0 2 + u 0 0 * v 0 2 * r 1 2 + r 2 2 * (u 0 0 * v 0 1 * w 1 2 + u 0 1 * w 0 2) := by
  simp [emb123, emb145, emb246, emb356, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- For full blocks, an input with `t₃₁ x₃₁ + t₃₂ x₁₁ y₃₁ + t₃₃ (x₁₁ y₂₁ z₃₂ + x₂₁ z₃₁) ≠ 0`
has no output: the local tetrahedron equation of the identity family has no solution. -/
theorem no_output (x y z t : Matrix (Fin 3) (Fin 3) K)
    (h : t 2 0 * x 2 0 + t 2 1 * x 0 0 * y 2 0 + t 2 2 * (x 0 0 * y 1 0 * z 2 1 + x 1 0 * z 2 0)
      ≠ 0)
    (u v w r : Matrix (Fin 3) (Fin 3) K) : ¬ LocalEquation id x y z t u v w r := by
  intro he
  have h1 := congrFun (congrFun he 5) 0
  simp only [id] at h1
  rw [output_entry_zero, input_entry] at h1
  exact h h1.symm

/-- For full blocks, an output with `u₁₃ r₁₃ + u₁₁ v₁₃ r₂₃ + r₃₃ (u₁₁ v₁₂ w₂₃ + u₁₂ w₁₃) ≠ 0`
has no input. -/
theorem no_input (u v w r : Matrix (Fin 3) (Fin 3) K)
    (h : u 0 2 * r 0 2 + u 0 0 * v 0 2 * r 1 2 + r 2 2 * (u 0 0 * v 0 1 * w 1 2 + u 0 1 * w 0 2)
      ≠ 0)
    (x y z t : Matrix (Fin 3) (Fin 3) K) : ¬ LocalEquation id x y z t u v w r := by
  intro he
  have h1 := congrFun (congrFun he 0) 5
  simp only [id] at h1
  rw [output_entry, input_entry_zero] at h1
  exact h h1

end IntegrableSystems.Simplex.GaugeFourSimplex
