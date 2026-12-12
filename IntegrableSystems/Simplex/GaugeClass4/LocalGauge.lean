module

public import IntegrableSystems.Simplex.GaugeClass.ThreeFactor

/-!
# Local gauge moves and diagonal invariants of the original local equation

The original local equation `A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)`
(`LocalEquation A (x, y, z) (u, v, w)`) is unchanged when the output blocks are moved by the
three-dimensional forward torus

    u ↦ u diag(e₁, e₂),   v ↦ diag(1/e₁, 1) v diag(1, f),   w ↦ diag(1/e₂, 1/f) w,

or the input blocks by the reverse torus

    z ↦ z diag(f, g),   y ↦ diag(1, 1/g) y diag(h, 1),   x ↦ diag(1/h, 1/f) x.

* `localEquation_fwdMove`, `localEquation_revMove`: these moves carry local solutions to local
  solutions, for every shared family and every field.
* `localEquation_diag`: five identities between the diagonal entries and determinants of the
  input and output blocks of every local solution. They are entries and `2 × 2` minors of the
  two sides, and every term in them is a character of the two tori.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass4

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass

variable {K X : Type*} [Field K]

/-- The forward product is unchanged by the forward torus. -/
theorem fwd_prod_move (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) K) {e₁ e₂ f : K} (h₁ : e₁ ≠ 0)
    (h₂ : e₂ ≠ 0) (hf : f ≠ 0) :
    emb12 (M₁ * dg e₁ e₂) * emb13 (dg e₁⁻¹ 1 * M₂ * dg 1 f) * emb23 (dg e₂⁻¹ f⁻¹ * M₃) =
      emb12 M₁ * emb13 M₂ * emb23 M₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul,
      dotProduct] <;>
    field_simp

/-- The reverse product is unchanged by the reverse torus. -/
theorem rev_prod_move (N₁ N₂ N₃ : Matrix (Fin 2) (Fin 2) K) {f g h : K} (hf : f ≠ 0)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    emb23 (N₃ * dg f g) * emb13 (dg 1 g⁻¹ * N₂ * dg h 1) * emb12 (dg h⁻¹ f⁻¹ * N₁) =
      emb23 N₃ * emb13 N₂ * emb12 N₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul,
      dotProduct] <;>
    field_simp

/-- Forward moves of the output carry local solutions to local solutions. -/
theorem localEquation_fwdMove (A : X → Matrix (Fin 2) (Fin 2) K) {q q' : Triple X}
    (hq : LocalEquation A q q') {u v w : X} {e₁ e₂ f : K} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0)
    (hf : f ≠ 0) (hu : A u = A q'.1 * dg e₁ e₂) (hv : A v = dg e₁⁻¹ 1 * A q'.2.1 * dg 1 f)
    (hw : A w = dg e₂⁻¹ f⁻¹ * A q'.2.2) : LocalEquation A q (u, v, w) := by
  unfold LocalEquation at hq ⊢
  rw [hu, hv, hw, fwd_prod_move _ _ _ h₁ h₂ hf]
  exact hq

/-- Reverse moves of the input carry local solutions to local solutions. -/
theorem localEquation_revMove (A : X → Matrix (Fin 2) (Fin 2) K) {q q' : Triple X}
    (hq : LocalEquation A q q') {x y z : X} {f g h : K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hh : h ≠ 0) (hz : A z = A q.2.2 * dg f g) (hy : A y = dg 1 g⁻¹ * A q.2.1 * dg h 1)
    (hx : A x = dg h⁻¹ f⁻¹ * A q.1) : LocalEquation A (x, y, z) q' := by
  unfold LocalEquation at hq ⊢
  rw [hz, hy, hx, rev_prod_move _ _ _ hf hg hh]
  exact hq

/-- The diagonal invariants of a local solution: with input `(x, y, z)` and output `(u, v, w)`,
`aₓ a_y = a_u a_v`, `d_y d_z = d_v d_w`, `a_y a_z detₓ = a_v a_w det_u`,
`dₓ d_y det_z = d_u d_v det_w` and `detₓ det_y det_z = det_u det_v det_w`. -/
theorem localEquation_diag (A : X → Matrix (Fin 2) (Fin 2) K) {q q' : Triple X}
    (hq : LocalEquation A q q') :
    A q.1 0 0 * A q.2.1 0 0 = A q'.1 0 0 * A q'.2.1 0 0 ∧
    A q.2.1 1 1 * A q.2.2 1 1 = A q'.2.1 1 1 * A q'.2.2 1 1 ∧
    A q.2.1 0 0 * A q.2.2 0 0 * (A q.1).det = A q'.2.1 0 0 * A q'.2.2 0 0 * (A q'.1).det ∧
    A q.1 1 1 * A q.2.1 1 1 * (A q.2.2).det = A q'.1 1 1 * A q'.2.1 1 1 * (A q'.2.2).det ∧
    (A q.1).det * (A q.2.1).det * (A q.2.2).det =
      (A q'.1).det * (A q'.2.1).det * (A q'.2.2).det := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  unfold LocalEquation at hq
  simp only
  set L := emb12 (A u) * emb13 (A v) * emb23 (A w) with hLdef
  set R := emb23 (A z) * emb13 (A y) * emb12 (A x) with hRdef
  have hL0 : L 0 0 = A u 0 0 * A v 0 0 := by
    simp [hLdef, emb12, emb13, emb23]
  have hR0 : R 0 0 = A x 0 0 * A y 0 0 := by
    simp [hRdef, emb12, emb13, emb23]; ring
  have hL2 : L 2 2 = A v 1 1 * A w 1 1 := by
    simp [hLdef, emb12, emb13, emb23]
  have hR2 : R 2 2 = A y 1 1 * A z 1 1 := by
    simp [hRdef, emb12, emb13, emb23]; ring
  have hL01 : L 0 0 * L 1 1 - L 0 1 * L 1 0 = A v 0 0 * A w 0 0 * (A u).det := by
    simp [hLdef, emb12, emb13, emb23, Matrix.det_fin_two]
    ring
  have hR01 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = A y 0 0 * A z 0 0 * (A x).det := by
    simp [hRdef, emb12, emb13, emb23, Matrix.det_fin_two]
    ring
  have hL12 : L 1 1 * L 2 2 - L 1 2 * L 2 1 = A u 1 1 * A v 1 1 * (A w).det := by
    simp [hLdef, emb12, emb13, emb23, Matrix.det_fin_two]
    ring
  have hR12 : R 1 1 * R 2 2 - R 1 2 * R 2 1 = A x 1 1 * A y 1 1 * (A z).det := by
    simp [hRdef, emb12, emb13, emb23, Matrix.det_fin_two]
    ring
  have hLd : L.det = (A u).det * (A v).det * (A w).det := by
    simp only [hLdef, Matrix.det_mul, emb12, emb13, emb23, Matrix.det_fin_three,
      Matrix.det_fin_two]
    simp
  have hRd : R.det = (A x).det * (A y).det * (A z).det := by
    simp only [hRdef, Matrix.det_mul, emb12, emb13, emb23, Matrix.det_fin_three,
      Matrix.det_fin_two]
    simp
    ring
  rw [hq] at hL0 hL2 hL01 hL12 hLd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hL0 - hR0
  · linear_combination hL2 - hR2
  · linear_combination hL01 - hR01
  · linear_combination hL12 - hR12
  · linear_combination hLd - hRd

end IntegrableSystems.Simplex.GaugeClass4
