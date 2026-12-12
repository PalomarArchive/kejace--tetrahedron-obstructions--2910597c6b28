module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The hyperplane family `bR`: `g c² + a d + a c = 0` inside `{b = 0}`

The label variety is `K²` with coordinates `(w, m)`, and the shared block is

    A_g(w, m) = [[-g w m², 0], [w m, w (1 - m)]],

a polynomial parametrization of the surface `g c² + a d + a c = 0` in the coordinate hyperplane
`{b = 0}` of `GL₂` (inverse chart `w = c + d`, `m = c / w`). Its determinant is
`-g w² m² (1 - m)`.

For lower triangular blocks both triple products are lower triangular, with six possibly nonzero
entries in positions `(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)`:

    A₁₂(u) A₁₃(v) A₂₃(w) = forward g (u, v, w),   A₂₃(z) A₁₃(y) A₁₂(x) = reverse g (x, y, z).

`solve g` and `solveRev g` are explicit rational inverses of `forward g` and `reverse g`
(formulas checked by `scripts/cas/gauge_class8/forms_br.py`).

Main results, for every field `K` and every `g ≠ 0`:

* `localEquation_iff`: the local equation says `forward g q' = reverse g q`.
* `local_iff`: for every input in `Domain g`, a candidate output solves the local equation if and
  only if it equals `localMap g` of the input.
* `inverse_local_iff`: for every output in `InvDomain g`, a candidate input solves the local
  equation if and only if it equals `invMap g` of the output.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BR

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(w, m)`; the block is `[[-g w m², 0], [w m, w (1 - m)]]`. -/
abbrev Label (K : Type*) := K × K

/-- The six entries of a `3 × 3` matrix in positions `(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)`. -/
@[ext]
structure Entries (K : Type*) where
  /-- Entry `(1,1)`. -/
  e11 : K
  /-- Entry `(2,1)`. -/
  e21 : K
  /-- Entry `(2,2)`. -/
  e22 : K
  /-- Entry `(3,1)`. -/
  e31 : K
  /-- Entry `(3,2)`. -/
  e32 : K
  /-- Entry `(3,3)`. -/
  e33 : K

section Polynomial

variable {R : Type*} [CommRing R] (g : R)

namespace Entries

variable (M : Entries R)

/-- `e32 + e33`; equals `d₂ w₃` on forward products. -/
def T : R := M.e32 + M.e33

/-- `g e21 + e11`; equals `-g² m₁ (1 - m₁) m₂² w₁ w₂` on forward products. -/
def U : R := g * M.e21 + M.e11

/-- Equals `-g³ m₁² (1 - m₁) m₂⁵ (1 - m₂) m₃² w₁² w₂⁴ w₃²` on forward products. -/
def V : R := M.U g * M.e21 * M.e32 ^ 2 + M.e11 * M.e22 * M.e31 ^ 2 * M.T

/-- The polynomial whose nonvanishing defines the domain of `solve`. -/
def guard : R := M.e21 * M.e31 * M.e32 * M.T * M.U g * M.V g * (M.e11 * M.e22 * M.e33)

/-- `e21 + e22`; equals `-g m₃² w₁ w₃` on reverse products. -/
def A : R := M.e21 + M.e22

/-- `g e32 + e22`; equals `g (1 - m₁) m₃ (1 - m₃) w₁ w₃` on reverse products. -/
def B : R := g * M.e32 + M.e22

/-- Equals `-g² m₁² (1 - m₁) m₂ m₃² (1 - m₃) w₁² w₂ w₃²` on reverse products. -/
def Dq : R := M.e21 * M.e32 - M.e22 * M.e31

/-- Equals `-g⁵ m₁⁴ (1 - m₁)² m₂³ m₃⁶ (1 - m₃)² w₁⁵ w₂² w₃⁵` on reverse products. -/
def Lq : R := M.e11 * M.e21 ^ 2 * M.e32 * M.e33 * M.B g + M.A * M.Dq ^ 2

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. -/
def rguard : R := M.e21 * M.e32 * M.A * M.B g * M.Dq * M.Lq g * (M.e11 * M.e22 * M.e33)

end Entries

/-- The `(1,1)` entry `a = -g w m²` of a block. -/
def aOf (l : R × R) : R := -(g * l.1 * l.2 ^ 2)

/-- The `(2,1)` entry `c = w m` of a block. -/
def cOf (l : R × R) : R := l.1 * l.2

/-- The `(2,2)` entry `d = w (1 - m)` of a block. -/
def dOf (l : R × R) : R := l.1 * (1 - l.2)

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward (q : (R × R) × (R × R) × (R × R)) : Entries R where
  e11 := aOf g q.1 * aOf g q.2.1
  e21 := cOf q.1 * aOf g q.2.1
  e22 := dOf q.1 * aOf g q.2.2
  e31 := cOf q.2.1
  e32 := dOf q.2.1 * cOf q.2.2
  e33 := dOf q.2.1 * dOf q.2.2

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse (q : (R × R) × (R × R) × (R × R)) : Entries R where
  e11 := aOf g q.2.1 * aOf g q.1
  e21 := aOf g q.2.2 * cOf q.1
  e22 := aOf g q.2.2 * dOf q.1
  e31 := cOf q.2.2 * cOf q.1 + dOf q.2.2 * cOf q.2.1 * aOf g q.1
  e32 := cOf q.2.2 * dOf q.1
  e33 := dOf q.2.2 * dOf q.2.1

/-- The determinant `a d = -g w² m² (1 - m)` of a block, as a polynomial in its label. -/
def blockDet (l : R × R) : R := aOf g l * dOf l

theorem prod_forward (u v w : R × R) :
    (forward g (u, v, w)).e11 * (forward g (u, v, w)).e22 * (forward g (u, v, w)).e33 =
      blockDet g u * blockDet g v * blockDet g w := by
  simp only [forward, blockDet]
  ring

theorem prod_reverse (x y z : R × R) :
    (reverse g (x, y, z)).e11 * (reverse g (x, y, z)).e22 * (reverse g (x, y, z)).e33 =
      blockDet g x * blockDet g y * blockDet g z := by
  simp only [reverse, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K] (g : K)

/-- The block `[[-g w m², 0], [w m, w (1 - m)]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![aOf g l, 0; cOf l, dOf l]

theorem block_det (l : Label K) : (block g l).det = blockDet g l := by
  simp [block, Matrix.det_fin_two, blockDet]

theorem block_det_ne_zero {l : Label K} (h : blockDet g l ≠ 0) : (block g l).det ≠ 0 := by
  rw [block_det]
  exact h

/-- The explicit rational inverse of `forward g`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((M.e21 ^ 2 * M.e22 * M.e31 * M.T / M.V g, -M.e11 / (g * M.e21)),
    (M.e11 * M.e22 * M.e31 ^ 3 * M.T / M.V g, M.V g / (M.e11 * M.e22 * M.e31 ^ 2 * M.T)),
    (-(M.T * M.V g) / (M.e21 * M.e31 * M.e32 ^ 2 * M.U g), M.e32 / M.T))

/-- The explicit rational inverse of `reverse g`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  ((-(M.e11 * M.e32 * M.A ^ 2 * M.B g * M.Dq) / (g * M.e22 * M.Lq g), M.e21 / M.A),
    (-(M.e22 * M.A ^ 2 * M.Dq ^ 3) / (g * M.e21 ^ 2 * M.e32 * M.B g * M.Lq g),
      M.Lq g / (M.A * M.Dq ^ 2)),
    (g ^ 2 * M.e32 * M.Lq g / (M.e11 * M.e22 * M.A * M.B g * M.Dq), -M.e22 / (g * M.e32)))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve g (reverse g q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev g (forward g q')

/-- The domain of the local map: a principal open subset of `K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse g q).guard g ≠ 0

/-- The domain of the inverse local map: a principal open subset of `K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward g q').rguard g ≠ 0

private theorem forward_product (u v w : Label K) :
    emb12 (block g u) * emb13 (block g v) * emb23 (block g w) =
      !![aOf g u * aOf g v, 0, 0;
        cOf u * aOf g v, dOf u * aOf g w, 0;
        cOf v, dOf v * cOf w, dOf v * dOf w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (x y z : Label K) :
    emb23 (block g z) * emb13 (block g y) * emb12 (block g x) =
      !![aOf g y * aOf g x, 0, 0;
        aOf g z * cOf x, aOf g z * dOf x, 0;
        cOf z * cOf x + dOf z * cOf y * aOf g x, cOf z * dOf x, dOf z * dOf y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- The original local equation says that the two triple products have the same six entries in
positions `(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)`; the three entries above the diagonal vanish
on both sides. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ forward g q' = reverse g q := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Entries.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 1 0) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 2 0) h
    · simpa using congrArg (fun M ↦ M 2 1) h
    · simpa using congrArg (fun M ↦ M 2 2) h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

variable {g}

/-- On the principal open set of the guard, `solve g` is a right inverse of `forward g`. -/
theorem forward_solve (hg : g ≠ 0) {M : Entries K} (hM : M.guard g ≠ 0) :
    forward g (solve g M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h21, h31⟩, h32⟩, hT⟩, hU⟩, hV⟩, ⟨h11, h22⟩, -⟩ := hM
  have hT' : M.T = M.e32 + M.e33 := rfl
  have hU' : M.U g = g * M.e21 + M.e11 := rfl
  have hV' : M.V g = M.U g * M.e21 * M.e32 ^ 2 + M.e11 * M.e22 * M.e31 ^ 2 * M.T := rfl
  -- the entries `a`, `c`, `d` of the three output blocks
  have ha1 : aOf g (solve g M).1 = -(M.e11 ^ 2 * M.e22 * M.e31 * M.T) / (g * M.V g) := by
    simp only [solve, aOf]
    field_simp
  have hc1 : cOf (solve g M).1 = -(M.e11 * M.e21 * M.e22 * M.e31 * M.T) / (g * M.V g) := by
    simp only [solve, cOf]
    field_simp
  have hd1 : dOf (solve g M).1 = M.e21 * M.e22 * M.e31 * M.U g * M.T / (g * M.V g) := by
    simp only [solve, dOf]
    rw [hU']
    field_simp
    ring
  have ha2 : aOf g (solve g M).2.1 = -(g * M.V g) / (M.e11 * M.e22 * M.e31 * M.T) := by
    simp only [solve, aOf]
    field_simp
  have hc2 : cOf (solve g M).2.1 = M.e31 := by
    simp only [solve, cOf]
    field_simp
  have hd2 : dOf (solve g M).2.1 = -(M.e21 * M.e31 * M.e32 ^ 2 * M.U g) / M.V g := by
    simp only [solve, dOf]
    field_simp
    rw [hV']
    ring
  have ha3 : aOf g (solve g M).2.2 = g * M.V g / (M.e21 * M.e31 * M.U g * M.T) := by
    simp only [solve, aOf]
    field_simp
  have hc3 : cOf (solve g M).2.2 = -(M.V g) / (M.e21 * M.e31 * M.e32 * M.U g) := by
    simp only [solve, cOf]
    field_simp
  have hd3 : dOf (solve g M).2.2 =
      -(M.e33 * M.V g) / (M.e21 * M.e31 * M.e32 ^ 2 * M.U g) := by
    simp only [solve, dOf]
    field_simp
    rw [hT']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · change aOf g (solve g M).1 * aOf g (solve g M).2.1 = M.e11
    rw [ha1, ha2]
    field_simp
  · change cOf (solve g M).1 * aOf g (solve g M).2.1 = M.e21
    rw [hc1, ha2]
    field_simp
  · change dOf (solve g M).1 * aOf g (solve g M).2.2 = M.e22
    rw [hd1, ha3]
    field_simp
  · exact hc2
  · change dOf (solve g M).2.1 * cOf (solve g M).2.2 = M.e32
    rw [hd2, hc3]
    field_simp
  · change dOf (solve g M).2.1 * dOf (solve g M).2.2 = M.e33
    rw [hd2, hd3]
    field_simp

/-- On the principal open set of the guard, `solve g` is a left inverse of `forward g`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (hg : g ≠ 0) (q' : Triple (Label K)) (h : (forward g q').guard g ≠ 0) :
    solve g (forward g q') = q' := by
  obtain ⟨⟨w1, n1⟩, ⟨w2, n2⟩, ⟨w3, n3⟩⟩ := q'
  generalize hM : forward g ((w1, n1), (w2, n2), (w3, n3)) = M at h
  have e11 : M.e11 = -(g * w1 * n1 ^ 2) * -(g * w2 * n2 ^ 2) := by rw [← hM]; rfl
  have e21 : M.e21 = w1 * n1 * -(g * w2 * n2 ^ 2) := by rw [← hM]; rfl
  have e22 : M.e22 = w1 * (1 - n1) * -(g * w3 * n3 ^ 2) := by rw [← hM]; rfl
  have e31 : M.e31 = w2 * n2 := by rw [← hM]; rfl
  have e32 : M.e32 = w2 * (1 - n2) * (w3 * n3) := by rw [← hM]; rfl
  have e33 : M.e33 = w2 * (1 - n2) * (w3 * (1 - n3)) := by rw [← hM]; rfl
  have eT : M.T = w2 * (1 - n2) * w3 := by
    rw [Entries.T, e32, e33]
    ring
  have eU : M.U g = -(g ^ 2 * n1 * (1 - n1) * n2 ^ 2 * w1 * w2) := by
    rw [Entries.U, e11, e21]
    ring
  have eV : M.V g =
      -(g ^ 3 * n1 ^ 2 * (1 - n1) * n2 ^ 5 * (1 - n2) * n3 ^ 2 * w1 ^ 2 * w2 ^ 4 * w3 ^ 2) := by
    rw [Entries.V, eU, eT, e11, e21, e22, e31, e32]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h21, h31⟩, h32⟩, hT⟩, hU⟩, hV⟩, ⟨h11, h22⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff hV).mpr ?_
    rw [eV, eT, e21, e22, e31]
    ring
  · refine (div_eq_iff (mul_ne_zero hg h21)).mpr ?_
    rw [e11, e21]
    ring
  · refine (div_eq_iff hV).mpr ?_
    rw [eV, eT, e11, e22, e31]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h11 h22) (pow_ne_zero 2 h31))
      hT)).mpr ?_
    rw [eV, eT, e11, e22, e31]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h21 h31) (pow_ne_zero 2 h32))
      hU)).mpr ?_
    rw [eV, eT, eU, e21, e31, e32]
    ring
  · refine (div_eq_iff hT).mpr ?_
    rw [eT, e32]
    ring

/-- On the principal open set of `rguard`, `solveRev g` is a right inverse of `reverse g`. -/
theorem reverse_solveRev (hg : g ≠ 0) {M : Entries K} (hM : M.rguard g ≠ 0) :
    reverse g (solveRev g M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h21, h32⟩, hA⟩, hB⟩, hD⟩, hL⟩, ⟨h11, h22⟩, -⟩ := hM
  have hA' : M.A = M.e21 + M.e22 := rfl
  have hB' : M.B g = g * M.e32 + M.e22 := rfl
  have hD' : M.Dq = M.e21 * M.e32 - M.e22 * M.e31 := rfl
  have hL' : M.Lq g = M.e11 * M.e21 ^ 2 * M.e32 * M.e33 * M.B g + M.A * M.Dq ^ 2 := rfl
  -- the entries `a`, `c`, `d` of the three input blocks
  have ha1 : aOf g (solveRev g M).1 =
      M.e11 * M.e21 ^ 2 * M.e32 * M.B g * M.Dq / (M.e22 * M.Lq g) := by
    simp only [solveRev, aOf]
    field_simp
  have hc1 : cOf (solveRev g M).1 =
      -(M.e11 * M.e21 * M.e32 * M.A * M.B g * M.Dq) / (g * M.e22 * M.Lq g) := by
    simp only [solveRev, cOf]
    field_simp
  have hd1 : dOf (solveRev g M).1 =
      -(M.e11 * M.e32 * M.A * M.B g * M.Dq) / (g * M.Lq g) := by
    simp only [solveRev, dOf]
    field_simp
    rw [hA']
    ring
  have ha2 : aOf g (solveRev g M).2.1 =
      M.e22 * M.Lq g / (M.e21 ^ 2 * M.e32 * M.B g * M.Dq) := by
    simp only [solveRev, aOf]
    field_simp
  have hc2 : cOf (solveRev g M).2.1 =
      -(M.e22 * M.A * M.Dq) / (g * M.e21 ^ 2 * M.e32 * M.B g) := by
    simp only [solveRev, cOf]
    field_simp
  have hd2 : dOf (solveRev g M).2.1 =
      M.e11 * M.e22 * M.e33 * M.A * M.Dq / (g * M.Lq g) := by
    simp only [solveRev, dOf]
    field_simp
    rw [hL']
    ring
  have ha3 : aOf g (solveRev g M).2.2 =
      -(g * M.e22 * M.Lq g) / (M.e11 * M.e32 * M.A * M.B g * M.Dq) := by
    simp only [solveRev, aOf]
    field_simp
  have hc3 : cOf (solveRev g M).2.2 = -(g * M.Lq g) / (M.e11 * M.A * M.B g * M.Dq) := by
    simp only [solveRev, cOf]
    field_simp
  have hd3 : dOf (solveRev g M).2.2 = g * M.Lq g / (M.e11 * M.e22 * M.A * M.Dq) := by
    simp only [solveRev, dOf]
    field_simp
    rw [hB']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · change aOf g (solveRev g M).2.1 * aOf g (solveRev g M).1 = M.e11
    rw [ha1, ha2]
    field_simp
  · change aOf g (solveRev g M).2.2 * cOf (solveRev g M).1 = M.e21
    rw [ha3, hc1]
    field_simp
  · change aOf g (solveRev g M).2.2 * dOf (solveRev g M).1 = M.e22
    rw [ha3, hd1]
    field_simp
  · change cOf (solveRev g M).2.2 * cOf (solveRev g M).1 +
      dOf (solveRev g M).2.2 * cOf (solveRev g M).2.1 * aOf g (solveRev g M).1 = M.e31
    rw [hc3, hc1, hd3, hc2, ha1]
    field_simp
    rw [hD']
    ring
  · change cOf (solveRev g M).2.2 * dOf (solveRev g M).1 = M.e32
    rw [hc3, hd1]
    field_simp
  · change dOf (solveRev g M).2.2 * dOf (solveRev g M).2.1 = M.e33
    rw [hd3, hd2]
    field_simp

/-- On the principal open set of `rguard`, `solveRev g` is a left inverse of `reverse g`. -/
theorem solveRev_reverse (hg : g ≠ 0) (q : Triple (Label K)) (h : (reverse g q).rguard g ≠ 0) :
    solveRev g (reverse g q) = q := by
  obtain ⟨⟨w1, n1⟩, ⟨w2, n2⟩, ⟨w3, n3⟩⟩ := q
  generalize hM : reverse g ((w1, n1), (w2, n2), (w3, n3)) = M at h
  have e11 : M.e11 = -(g * w2 * n2 ^ 2) * -(g * w1 * n1 ^ 2) := by rw [← hM]; rfl
  have e21 : M.e21 = -(g * w3 * n3 ^ 2) * (w1 * n1) := by rw [← hM]; rfl
  have e22 : M.e22 = -(g * w3 * n3 ^ 2) * (w1 * (1 - n1)) := by rw [← hM]; rfl
  have e31 : M.e31 =
      w3 * n3 * (w1 * n1) + w3 * (1 - n3) * (w2 * n2) * -(g * w1 * n1 ^ 2) := by
    rw [← hM]; rfl
  have e32 : M.e32 = w3 * n3 * (w1 * (1 - n1)) := by rw [← hM]; rfl
  have eA : M.A = -(g * n3 ^ 2 * w1 * w3) := by
    rw [Entries.A, e21, e22]
    ring
  have eB : M.B g = g * (1 - n1) * n3 * (1 - n3) * w1 * w3 := by
    rw [Entries.B, e32, e22]
    ring
  have eD : M.Dq =
      -(g ^ 2 * n1 ^ 2 * (1 - n1) * n2 * n3 ^ 2 * (1 - n3) * w1 ^ 2 * w2 * w3 ^ 2) := by
    rw [Entries.Dq, e21, e32, e22, e31]
    ring
  have eL : M.Lq g = -(g ^ 5 * n1 ^ 4 * (1 - n1) ^ 2 * n2 ^ 3 * n3 ^ 6 * (1 - n3) ^ 2 * w1 ^ 5 *
      w2 ^ 2 * w3 ^ 5) := by
    have e33 : M.e33 = w3 * (1 - n3) * (w2 * (1 - n2)) := by rw [← hM]; rfl
    rw [Entries.Lq, eA, eB, eD, e11, e21, e32, e33]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h21, h32⟩, hA⟩, hB⟩, hD⟩, hL⟩, ⟨h11, h22⟩, -⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h22) hL)).mpr ?_
    rw [eL, eA, eB, eD, e11, e32, e22]
    ring
  · refine (div_eq_iff hA).mpr ?_
    rw [eA, e21]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hg
      (pow_ne_zero 2 h21)) h32) hB) hL)).mpr ?_
    rw [eL, eA, eB, eD, e22, e21, e32]
    ring
  · refine (div_eq_iff (mul_ne_zero hA (pow_ne_zero 2 hD))).mpr ?_
    rw [eL, eA, eD]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h11 h22) hA) hB)
      hD)).mpr ?_
    rw [eL, eA, eB, eD, e32, e11, e22]
    ring
  · refine (div_eq_iff (mul_ne_zero hg h32)).mpr ?_
    rw [e22, e32]
    ring

/-- Generic local uniqueness of the output, pointwise form: for every input in the domain, the
original local equation holds exactly for the explicit output, among all candidate outputs. -/
theorem local_iff (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g q) (q' : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ q' = localMap g q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward hg q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve hg hq

/-- Generic local uniqueness of the input, pointwise form. -/
theorem inverse_local_iff (hg : g ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g q')
    (q : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ q = invMap g q' := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [invMap, h]
    exact (solveRev_reverse hg q (h ▸ hq')).symm
  · rintro rfl
    exact (reverse_solveRev hg hq').symm

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (q : Triple (Label K)) (hq : Domain g q) :
    (block g q.1).det ≠ 0 ∧ (block g q.2.1).det ≠ 0 ∧ (block g q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [prod_reverse] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g q) :
    (block g (localMap g q).1).det ≠ 0 ∧ (block g (localMap g q).2.1).det ≠ 0 ∧
      (block g (localMap g q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward g (localMap g q) = reverse g q := forward_solve hg hq
  rw [← hf] at h
  generalize localMap g q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [prod_forward] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (q' : Triple (Label K)) (hq' : InvDomain g q') :
    (block g q'.1).det ≠ 0 ∧ (block g q'.2.1).det ≠ 0 ∧ (block g q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [prod_forward] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (hg : g ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g q') :
    (block g (invMap g q').1).det ≠ 0 ∧ (block g (invMap g q').2.1).det ≠ 0 ∧
      (block g (invMap g q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse g (invMap g q') = forward g q' := reverse_solveRev hg hq'
  rw [← hf] at h
  generalize invMap g q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [prod_reverse] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

end IntegrableSystems.Simplex.GaugeClass8.BR
