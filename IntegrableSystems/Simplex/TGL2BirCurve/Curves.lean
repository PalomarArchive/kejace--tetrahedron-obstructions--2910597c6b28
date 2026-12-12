module

public import IntegrableSystems.Simplex.TGL2BirCurve.StarRecovery
public import IntegrableSystems.Simplex.TrackT.EntwiningInverse
public import IntegrableSystems.Simplex.TrackT.FixedOffDiagonalLaxFolklore

/-!
# Curve families: lines and Sergeev's birational one-parameter cases

Consequences of `StarRecovery` for shared families on label curves, in the pointwise form
used throughout Track T: the original local equation is assumed to have exactly one output for
every input of the carrier (`h`), and where stated also exactly one input for every output
(`h'`, two-sided uniqueness, the pointwise form of birationality).

* `localEquation_transpose`: transposing every block exchanges inputs and outputs. Hence
  under two-sided uniqueness the transposed family has the inverse local map, and the
  tetrahedron equation transfers back (`tetrahedron_of_transpose`). This adds the upper-right
  entry `b` as a recovery coordinate (`tetrahedron_of_upper_graph_first`, `…_last`).
* `tetrahedron_of_lower_parameter_curve`: every curve `[[a(t), b(t)], [t, d(t)]]` on which the
  lower-left entry is the parameter and one diagonal entry never vanishes (one-sided).
* `tetrahedron_of_line`: every line family `M₀ + τ • M₁` with one nowhere-vanishing diagonal
  entry and two-sided uniqueness. If `c` varies on the line it is a coordinate; if `b` varies,
  the transposed family applies; if neither varies, `fixedOffDiagonal` applies.
* `sergeevAlpha`, …, `sergeevEpsilon`: the five birational cases (α)–(ε) of Sergeev,
  solv-int/9709006 §3, on every carrier where the blocks are invertible (one-sided). Case (η),
  the block `[[0,1],[1,t]]`, has constant off-diagonal entries and is covered by
  `FixedOffDiagonalLaxFolklore.fixedOffDiagonal`; case (ζ) has two local solutions.

No statement here uses generic (Zariski-open) uniqueness: these are not instances of
`TGL2Birational.BirationalClaim K 1`, whose hypotheses hold only outside a hypersurface of
inputs and outputs.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurve

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

variable {K X : Type*} [Field K]

section Transpose

theorem emb12_transpose (M : Matrix (Fin 2) (Fin 2) K) : (emb12 M)ᵀ = emb12 Mᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem emb13_transpose (M : Matrix (Fin 2) (Fin 2) K) : (emb13 M)ᵀ = emb13 Mᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem emb23_transpose (M : Matrix (Fin 2) (Fin 2) K) : (emb23 M)ᵀ = emb23 Mᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Transposing every block exchanges the input and the output of the local equation. -/
theorem localEquation_transpose (A : X → Matrix (Fin 2) (Fin 2) K) (p p' : Triple X) :
    LocalEquation (fun x ↦ (A x)ᵀ) p p' ↔ LocalEquation A p' p := by
  unfold LocalEquation
  constructor
  · intro he
    have ht := congrArg Matrix.transpose he
    simp only [Matrix.transpose_mul, emb12_transpose, emb13_transpose, emb23_transpose,
      Matrix.transpose_transpose] at ht
    simpa only [mul_assoc] using ht.symm
  · intro he
    have ht := congrArg Matrix.transpose he
    simp only [Matrix.transpose_mul, emb12_transpose, emb13_transpose, emb23_transpose] at ht
    simpa only [mul_assoc] using ht.symm

variable (A : X → Matrix (Fin 2) (Fin 2) K) (R R' : Triple X → Triple X)
  (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
  (h' : ∀ q q', LocalEquation A q q' ↔ q = R' q')

include h h'

omit h in
/-- Under two-sided uniqueness the transposed family has the inverse local map. -/
theorem transpose_local_iff (p p' : Triple X) :
    LocalEquation (fun x ↦ (A x)ᵀ) p p' ↔ p' = R' p :=
  (localEquation_transpose A p p').trans (h' p' p)

/-- Two-sided uniqueness: the input map is the inverse of the output map. -/
theorem inverse_of_two_sided : TrackT.EntwiningCompanions.Inverse R' R := by
  intro p q
  rw [eq_comm, ← h' q p, h q p, eq_comm]

/-- If the transposed family has a tetrahedron map, so does the family itself. -/
theorem tetrahedron_of_transpose (hT : IsTetrahedronMap R') : IsTetrahedronMap R :=
  TrackT.EntwiningInverse.tetrahedron_inverse R' R (inverse_of_two_sided A R R' h h') hT

/-- The upper-right entry determines the block and the upper-left entry never vanishes
(two-sided uniqueness). -/
theorem tetrahedron_of_upper_graph_first (hdet : ∀ x, (A x).det ≠ 0)
    (ha : ∀ x, A x 0 0 ≠ 0) (hgraph : ∀ x y, A x 0 1 = A y 0 1 → A x = A y) :
    IsTetrahedronMap R :=
  tetrahedron_of_transpose A R R' h h' <|
    tetrahedron_of_lower_graph_first (fun x ↦ (A x)ᵀ) (fun x ↦ by simpa using hdet x) R'
      (transpose_local_iff A R' h') (fun x ↦ by simpa using ha x)
      (fun x y hxy ↦ by simpa using congrArg Matrix.transpose (hgraph x y (by simpa using hxy)))

/-- The upper-right entry determines the block and the lower-right entry never vanishes
(two-sided uniqueness). -/
theorem tetrahedron_of_upper_graph_last (hdet : ∀ x, (A x).det ≠ 0)
    (hd : ∀ x, A x 1 1 ≠ 0) (hgraph : ∀ x y, A x 0 1 = A y 0 1 → A x = A y) :
    IsTetrahedronMap R :=
  tetrahedron_of_transpose A R R' h h' <|
    tetrahedron_of_lower_graph_last (fun x ↦ (A x)ᵀ) (fun x ↦ by simpa using hdet x) R'
      (transpose_local_iff A R' h') (fun x ↦ by simpa using hd x)
      (fun x y hxy ↦ by simpa using congrArg Matrix.transpose (hgraph x y (by simpa using hxy)))

end Transpose

section Curves

/-- **Curves parametrized by the lower-left entry.** For arbitrary functions `a, b, d` of the
parameter and a carrier of parameter values `c : X → K` on which the blocks are invertible and
one diagonal entry never vanishes, the original global local iff implies the tetrahedron
equation. -/
theorem tetrahedron_of_lower_parameter_curve (a b d : K → K) (c : X → K)
    (hdet : ∀ x, a (c x) * d (c x) - b (c x) * c x ≠ 0)
    (hdiag : (∀ x, a (c x) ≠ 0) ∨ (∀ x, d (c x) ≠ 0)) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ !![a (c x), b (c x); c x, d (c x)]) q q' ↔
      q' = R q) : IsTetrahedronMap R := by
  have hdet' : ∀ x, (!![a (c x), b (c x); c x, d (c x)]).det ≠ 0 := fun x ↦ by
    simpa [Matrix.det_fin_two] using hdet x
  have hgraph : ∀ x y, (!![a (c x), b (c x); c x, d (c x)]) 1 0 =
      (!![a (c y), b (c y); c y, d (c y)]) 1 0 →
      !![a (c x), b (c x); c x, d (c x)] = !![a (c y), b (c y); c y, d (c y)] :=
    fun x y he ↦ by simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one] at he; rw [he]
  rcases hdiag with ha | hd
  · exact tetrahedron_of_lower_graph_first _ hdet' R h (fun x ↦ by simpa using ha x) hgraph
  · exact tetrahedron_of_lower_graph_last _ hdet' R h (fun x ↦ by simpa using hd x) hgraph

/-- **Lines.** Every line family `M₀ + τ • M₁` of invertible blocks with one nowhere-vanishing
diagonal entry, whose local equation has exactly one output for every input and exactly one
input for every output, has a tetrahedron map. -/
theorem tetrahedron_of_line (M₀ M₁ : Matrix (Fin 2) (Fin 2) K) (τ : X → K)
    (hdet : ∀ x, (M₀ + τ x • M₁).det ≠ 0)
    (hdiag : (∀ x, (M₀ + τ x • M₁) 0 0 ≠ 0) ∨ (∀ x, (M₀ + τ x • M₁) 1 1 ≠ 0))
    (R R' : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ M₀ + τ x • M₁) q q' ↔ q' = R q)
    (h' : ∀ q q', LocalEquation (fun x ↦ M₀ + τ x • M₁) q q' ↔ q = R' q') :
    IsTetrahedronMap R := by
  by_cases hc : M₁ 1 0 = 0
  · by_cases hb : M₁ 0 1 = 0
    · -- constant off-diagonal entries
      have hm : ∀ x, M₀ + τ x • M₁ = TrackT.FixedOffDiagonalLaxLocal.matrix (M₀ 0 1) (M₀ 1 0)
          ((M₀ + τ x • M₁) 0 0) ((M₀ + τ x • M₁) 1 1) := fun x ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [TrackT.FixedOffDiagonalLaxLocal.matrix, hb, hc]
      apply TrackT.FixedOffDiagonalLaxFolklore.fixedOffDiagonal (M₀ 0 1) (M₀ 1 0)
        (fun x ↦ (M₀ + τ x • M₁) 0 0) (fun x ↦ (M₀ + τ x • M₁) 1 1) R
      intro q q'
      simpa only [LocalEquation, ← hm] using h q q'
    · have hgraph : ∀ x y, (M₀ + τ x • M₁) 0 1 = (M₀ + τ y • M₁) 0 1 →
          M₀ + τ x • M₁ = M₀ + τ y • M₁ := fun x y he ↦ by
        have : τ x = τ y := by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_right_inj] at he
          exact mul_right_cancel₀ hb he
        rw [this]
      rcases hdiag with ha | hd
      · exact tetrahedron_of_upper_graph_first _ R R' h h' hdet ha hgraph
      · exact tetrahedron_of_upper_graph_last _ R R' h h' hdet hd hgraph
  · have hgraph : ∀ x y, (M₀ + τ x • M₁) 1 0 = (M₀ + τ y • M₁) 1 0 →
        M₀ + τ x • M₁ = M₀ + τ y • M₁ := fun x y he ↦ by
      have : τ x = τ y := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_right_inj] at he
        exact mul_right_cancel₀ hc he
      rw [this]
    rcases hdiag with ha | hd
    · exact tetrahedron_of_lower_graph_first _ hdet R h ha hgraph
    · exact tetrahedron_of_lower_graph_last _ hdet R h hd hgraph

end Curves

section Sergeev

variable (τ : X → K) (R : Triple X → Triple X)

/-- Sergeev (α): `[[1, x], [0, k]]`, `k ≠ 0`. The ratio `b / det = x / k` is the coordinate. -/
theorem sergeevAlpha (k : K) (hk : k ≠ 0)
    (h : ∀ q q', LocalEquation (fun x ↦ !![1, τ x; 0, k]) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  have hdet : ∀ x, (!![1, τ x; 0, k] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := fun x ↦ by
    simpa [Matrix.det_fin_two] using hk
  refine tetrahedron_of_upper_ratio_last _ hdet R h (fun _ ↦ by simp) fun x y he ↦ ?_
  simp only [beta, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at he
  simp only [one_mul, mul_zero, sub_zero] at he
  have e : τ x = τ y := (div_left_inj' hk).mp he
  rw [e]

/-- Sergeev (β): `[[1, x], [k / x, 0]]`, `k ≠ 0`, on parameters `x ≠ 0`. The lower-left entry
`k / x` is a coordinate. -/
theorem sergeevBeta (k : K) (hk : k ≠ 0) (hτ : ∀ x, τ x ≠ 0)
    (h : ∀ q q', LocalEquation (fun x ↦ !![1, τ x; k / τ x, 0]) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  have hdet : ∀ x, (!![1, τ x; k / τ x, 0] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := fun x ↦ by
    simp only [Matrix.det_fin_two_of]
    field_simp [hτ x]
    simpa using hk
  refine tetrahedron_of_lower_graph_first _ hdet R h (fun _ ↦ by simp) fun x y he ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at he
  have : τ x = τ y := by
    have h1 := hτ x
    have h2 := hτ y
    field_simp at he
    exact he.symm
  rw [this]

/-- Sergeev (γ): `[[x, 0], [1 - x, 1]]` on parameters `x ≠ 0`. The lower-left entry is a
coordinate and the lower-right entry is `1`. -/
theorem sergeevGamma (hτ : ∀ x, τ x ≠ 0)
    (h : ∀ q q', LocalEquation (fun x ↦ !![τ x, 0; 1 - τ x, 1]) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  have hdet : ∀ x, (!![τ x, 0; 1 - τ x, 1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := fun x ↦ by
    simpa [Matrix.det_fin_two] using hτ x
  refine tetrahedron_of_lower_graph_last _ hdet R h (fun _ ↦ by simp) fun x y he ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, sub_right_inj] at he
  rw [he]

/-- Sergeev (δ): `[[x, 1], [1 - x, 0]]` on parameters `x ≠ 0, 1`. The lower-left entry is a
coordinate and the upper-left entry `x` does not vanish. -/
theorem sergeevDelta (hτ : ∀ x, τ x ≠ 0) (hτ' : ∀ x, τ x ≠ 1)
    (h : ∀ q q', LocalEquation (fun x ↦ !![τ x, 1; 1 - τ x, 0]) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  have hdet : ∀ x, (!![τ x, 1; 1 - τ x, 0] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := fun x ↦ by
    simp only [Matrix.det_fin_two_of, mul_zero, one_mul, zero_sub, neg_ne_zero]
    exact sub_ne_zero.mpr (hτ' x).symm
  refine tetrahedron_of_lower_graph_first _ hdet R h (fun x ↦ by simpa using hτ x)
    fun x y he ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, sub_right_inj] at he
  rw [he]

/-- Sergeev (ε): `[[x, 1 + i x], [1 - i x, x]]` with `i² = -1`, on parameters `x ≠ 0` where the
block is invertible. The lower-left entry is a coordinate and the lower-right entry is `x`. -/
theorem sergeevEpsilon (i : K) (hi : i * i = -1) (hτ : ∀ x, τ x ≠ 0)
    (hdet : ∀ x, (!![τ x, 1 + i * τ x; 1 - i * τ x, τ x] : Matrix (Fin 2) (Fin 2) K).det ≠ 0)
    (h : ∀ q q', LocalEquation (fun x ↦ !![τ x, 1 + i * τ x; 1 - i * τ x, τ x]) q q' ↔
      q' = R q) :
    IsTetrahedronMap R := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  refine tetrahedron_of_lower_graph_last _ hdet R h (fun x ↦ by simpa using hτ x)
    fun x y he ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, sub_right_inj] at he
  rw [mul_left_cancel₀ hi0 he]

end Sergeev

end IntegrableSystems.Simplex.TGL2BirCurve
