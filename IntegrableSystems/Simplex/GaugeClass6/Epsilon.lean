module

public import IntegrableSystems.Simplex.GaugeClass4.LocalGauge

/-!
# The invariant `ε = det/(a d)` of local solutions

`ε(M) = det M / (M₀₀ M₁₁)` is invariant under the whole left-right diagonal torus
`M ↦ diag(l₁, l₂) · M · diag(r₁, r₂)`, in particular under the torus `T_Σ` whose `3`-torsion is
the admissible group `Σ₃` (`GaugeClass6.SigmaThree`). Every local solution
`(x, y, z) ↦ (u, v, w)` of every shared family satisfies (`eps_vw`, `eps_uv`)

    ε_v ε_w = ε_y ε_z,     ε_u ε_v = ε_x ε_y,

in cleared form; equivalently there is one scalar `ρ` with `ε_u = ρ ε_x`, `ε_w = ρ ε_z`,
`ε_v = ε_y / ρ`. These two relations cut out the whole image of the local solution variety of
`GL₂`-blocks in the invariants `(a/d, ε)` of the six blocks (computation: that image has
dimension `10 = 12 − 2`), and the output values `ε_u, ε_v, ε_w` are determined by the input alone,
since the outputs of one input form one orbit of the forward torus
(`GaugeClass.localEquation_outputs_gauge`), which fixes `ε`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass6

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass4

variable {K X : Type*} [Field K] (A : X → Matrix (Fin 2) (Fin 2) K)

/-- `ε_v ε_w = ε_y ε_z` (cleared): `det_y det_z a_v d_v a_w d_w = det_v det_w a_y d_y a_z d_z`,
provided `det_u ≠ 0`. -/
theorem eps_vw {x y z u v w : X} (hq : LocalEquation A (x, y, z) (u, v, w))
    (hu : (A u).det ≠ 0) :
    (A y).det * (A z).det * (A v 0 0 * A v 1 1) * (A w 0 0 * A w 1 1) =
      (A v).det * (A w).det * (A y 0 0 * A y 1 1) * (A z 0 0 * A z 1 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := localEquation_diag A hq
  simp only at h1 h2 h3 h4 h5
  apply mul_left_cancel₀ hu
  linear_combination (-((A y).det * (A z).det * A v 1 1 * A w 1 1)) * h3
    - (A x).det * (A y).det * (A z).det * A y 0 0 * A z 0 0 * h2
    + A y 0 0 * A z 0 0 * A y 1 1 * A z 1 1 * h5

/-- `ε_u ε_v = ε_x ε_y` (cleared): `det_u det_v a_x d_x a_y d_y = det_x det_y a_u d_u a_v d_v`,
provided `det_w ≠ 0`. -/
theorem eps_uv {x y z u v w : X} (hq : LocalEquation A (x, y, z) (u, v, w))
    (hw : (A w).det ≠ 0) :
    (A u).det * (A v).det * (A x 0 0 * A x 1 1) * (A y 0 0 * A y 1 1) =
      (A x).det * (A y).det * (A u 0 0 * A u 1 1) * (A v 0 0 * A v 1 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := localEquation_diag A hq
  simp only at h1 h2 h3 h4 h5
  apply mul_left_cancel₀ hw
  linear_combination (-(A x 0 0 * A y 0 0 * A x 1 1 * A y 1 1)) * h5
    + (A x).det * (A y).det * (A z).det * A x 1 1 * A y 1 1 * h1
    + (A x).det * (A y).det * A u 0 0 * A v 0 0 * h4

/-- The scalar form: with all diagonal entries and determinants nonzero, `ρ = ε_u / ε_x` satisfies
`ε_w = ρ ε_z` and `ε_v = ε_y / ρ`. -/
theorem eps_rho {x y z u v w : X} (hq : LocalEquation A (x, y, z) (u, v, w))
    (hdet : ∀ t ∈ [x, y, z, u, v, w], (A t).det ≠ 0)
    (hdiag : ∀ t ∈ [x, y, z, u, v, w], A t 0 0 ≠ 0 ∧ A t 1 1 ≠ 0) :
    let ε := fun t ↦ (A t).det / (A t 0 0 * A t 1 1)
    ε v * ε w = ε y * ε z ∧ ε u * ε v = ε x * ε y := by
  intro ε
  have hvw := eps_vw A hq (hdet u (by simp))
  have huv := eps_uv A hq (hdet w (by simp))
  have d : ∀ t ∈ [x, y, z, u, v, w], A t 0 0 * A t 1 1 ≠ 0 := fun t ht ↦
    mul_ne_zero (hdiag t ht).1 (hdiag t ht).2
  have dx := d x (by simp); have dy := d y (by simp); have dz := d z (by simp)
  have du := d u (by simp); have dv := d v (by simp); have dw := d w (by simp)
  refine ⟨?_, ?_⟩
  · simp only [ε]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero dv dw)
      (mul_ne_zero dy dz)]
    linear_combination -hvw
  · simp only [ε]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero du dv)
      (mul_ne_zero dx dy)]
    linear_combination huv

end IntegrableSystems.Simplex.GaugeClass6
