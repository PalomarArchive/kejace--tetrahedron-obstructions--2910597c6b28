module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The hyperplane family `dQ`: `a (1 + e c) = c (1 + g b)` inside `{d = 0}`

The label variety is `K²` with coordinates `(w, n)`, and the shared block is

    A_{g,e}(w, n) = [[(w - 1) n / e, (w n - 1) / g], [(w - 1) / e, 0]],

a polynomial parametrization of the surface `a (1 + e c) = c (1 + g b)` in the coordinate
hyperplane `{d = 0}` of `GL₂` (Newton polytope `Q` of
`docs/conjectures/s-rigid-hyperplanes.md`), for parameters `g ≠ 0`, `e ≠ 0`. The inverse of the
chart is `w = 1 + e c`, `n = (1 + g b) / w`. The determinant of the block is
`-(w n - 1) (w - 1) / (g e)`.

For blocks with zero `(2,2)` entry both triple products have the same six possibly nonzero
entries, in positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)`. To keep everything polynomial
in the labels and the parameters, `forward g e` and `reverse g e` record these entries *scaled*
by the nonzero constants `e², g e², g², g e², g² e², e²` (in this order of positions):

    scale · A₁₂(u) A₁₃(v) A₂₃(w) = forward g e (u, v, w),
    scale · A₂₃(z) A₁₃(y) A₁₂(x) = reverse g e (x, y, z).

`solve g e` and `solveRev g e` are explicit rational inverses of `forward g e` and `reverse g e`
(the closed forms of `scripts/cas/gauge_class8/forms.py`, rewritten in the scaled entries by
`scripts/cas/gauge_class8/dq_pieces.py`).

Main results, for every field `K` and all `g ≠ 0`, `e ≠ 0`:

* `localEquation_iff`: the local equation says `forward g e q' = reverse g e q`.
* `local_iff`: for every input in `Domain g e`, a candidate output solves the local equation if
  and only if it equals `localMap g e` of the input.
* `inverse_local_iff`: for every output in `InvDomain g e`, a candidate input solves the local
  equation if and only if it equals `invMap g e` of the output.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.DQ

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(w, n)`; the block is
`[[(w - 1) n / e, (w n - 1) / g], [(w - 1) / e, 0]]`. -/
abbrev Label (K : Type*) := K × K

/-- Six numbers attached to the positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)` of a
`3 × 3` matrix: its entries scaled by `e², g e², g², g e², g² e², e²`. -/
@[ext]
structure Entries (K : Type*) where
  /-- Scaled entry `(1,1)`. -/
  e11 : K
  /-- Scaled entry `(1,2)`. -/
  e12 : K
  /-- Scaled entry `(1,3)`. -/
  e13 : K
  /-- Scaled entry `(2,1)`. -/
  e21 : K
  /-- Scaled entry `(2,2)`. -/
  e22 : K
  /-- Scaled entry `(3,1)`. -/
  e31 : K

section Polynomial

variable {R : Type*} [CommRing R] (g e : R)

namespace Entries

variable (M : Entries R)

/-- Equals `e g n₂ (w₁ - 1) (w₂ - 1) (w₃ - 1) Δ` on forward products, where
`Δ = n₁ n₂ w₁ w₂ - n₁ n₂ w₂ + n₁ n₃ w₁ - n₁ w₁ + n₁ - n₃`. -/
def T : R := M.e12 * M.e21 - (1 - e) * M.e11 * M.e22

/-- Equals `e g n₂ w₃ (w₁ - 1) (w₂ - 1)² Δ` on forward products. -/
def N3 : R :=
  M.e11 * (M.e21 * (M.e31 + e) + M.e31 * (M.e22 + g)) + M.e21 * M.e31 * (M.e13 - 1)

/-- Equals `e² g n₂ (w₁ - 1) (w₂ - 1)² Δ` on forward products. -/
def D1 : R := e * M.N3 g e - M.e31 * M.T e

/-- Equals `-e² g² n₂ (w₁ - 1)² (w₂ - 1)² (w₃ - 1) Δ` on forward products. -/
def D2 : R := M.e22 * M.D1 g e - M.e21 * (M.e31 + e) * M.T e

/-- Equals `-e² g² n₂² (w₁ - 1)² (w₂ - 1)³ (w₃ - 1) (n₁ w₁ - 1) Δ` on forward products. -/
def D3 : R := M.e11 * M.D2 g e + M.e31 * M.T e * (M.e21 - g * M.e11)

/-- Equals `-e g n₂ n₃ (w₁ - 1) (w₂ - 1) (w₃ - 1) (n₁ w₁ - 1)` on forward and on reverse
products. -/
def U : R := M.e11 * M.e22 - M.e12 * M.e21

/-- The polynomial whose nonvanishing defines the domain of `solve`. -/
def guard : R :=
  M.e21 * M.T e * M.D1 g e * M.D2 g e * M.D3 g e * (M.e13 * M.e22 * M.e31)

/-- Equals `e g n₂ (w₁ - 1) (w₂ - 1) (n₁ w₁ - 1) Δ'` on reverse products, where
`Δ' = n₁ n₃ w₂ w₃ - n₁ n₃ w₃ - n₁ w₂ + n₁ + n₃ w₃ - n₃`. -/
def Tr : R := M.e12 * M.e21 - (1 - g) * M.e11 * M.e22

/-- Equals `e² g n₂ w₃ (w₁ - 1) (w₂ - 1) (n₁ w₁ - 1) Δ'` on reverse products. -/
def Nr : R :=
  e * g * M.e11 * M.e22 * (1 - M.e31) + g * M.e12 * M.e31 * (M.e22 + e) +
    e * M.e22 * M.e31 * (M.e13 + g)

/-- Equals `-e² g n₂ (w₁ - 1) (w₂ - 1) (w₃ - 1) (n₁ w₁ - 1) Δ'` on reverse products. -/
def R1 : R := e * M.Tr g - M.Nr g e

/-- Equals `e² g n₂² (w₁ - 1)² (w₂ - 1)² (w₃ - 1) (n₁ w₁ - 1) Δ'` on reverse products. -/
def R2 : R := -(M.e11 * M.R1 g e) + M.e31 * M.Tr g * (e * M.e11 - M.e12)

/-- Equals `-e² g² n₂² (w₁ - 1)² (w₂ - 1) (w₃ - 1) (n₁ w₁ - 1) Δ'` on reverse products. -/
def R3 : R := g * M.R2 g e - e * M.e31 * (M.e13 + g) * M.Tr g

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. -/
def rguard : R :=
  M.e12 * M.Tr g * M.R1 g e * M.R2 g e * M.R3 g e * (M.e13 * M.e22 * M.e31)

end Entries

/-- The scaled entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : (R × R) × (R × R) × (R × R) → Entries R
  | ((w1, n1), (w2, n2), (w3, n3)) =>
    { e11 := (w1 - 1) * n1 * ((w2 - 1) * n2)
      e12 := e * (w1 * n1 - 1) * ((w3 - 1) * n3) + (w1 - 1) * n1 * (w2 * n2 - 1) * (w3 - 1)
      e13 := (w1 * n1 - 1) * (w3 * n3 - 1)
      e21 := g * (w1 - 1) * ((w2 - 1) * n2)
      e22 := g * (w1 - 1) * (w2 * n2 - 1) * (w3 - 1)
      e31 := e * (w2 - 1) }

/-- The scaled entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : (R × R) × (R × R) × (R × R) → Entries R
  | ((w1, n1), (w2, n2), (w3, n3)) =>
    { e11 := (w1 - 1) * n1 * ((w2 - 1) * n2)
      e12 := e * ((w2 - 1) * n2) * (w1 * n1 - 1)
      e13 := g * (w2 * n2 - 1)
      e21 := g * ((w3 - 1) * n3) * (w1 - 1) + (w3 * n3 - 1) * (w2 - 1) * ((w1 - 1) * n1)
      e22 := e * (w3 * n3 - 1) * (w2 - 1) * (w1 * n1 - 1)
      e31 := (w3 - 1) * (w1 - 1) }

/-- Minus `g e` times the determinant of a block, as a polynomial in its label. -/
def blockDet (l : R × R) : R := (l.1 * l.2 - 1) * (l.1 - 1)

theorem prod_forward (u v w : R × R) :
    (forward g e (u, v, w)).e13 * (forward g e (u, v, w)).e22 * (forward g e (u, v, w)).e31 =
      g * e * (blockDet u * blockDet v * blockDet w) := by
  obtain ⟨w1, n1⟩ := u
  obtain ⟨w2, n2⟩ := v
  obtain ⟨w3, n3⟩ := w
  simp only [forward, blockDet]
  ring

theorem prod_reverse (x y z : R × R) :
    (reverse g e (x, y, z)).e13 * (reverse g e (x, y, z)).e22 * (reverse g e (x, y, z)).e31 =
      g * e * (blockDet x * blockDet y * blockDet z) := by
  obtain ⟨w1, n1⟩ := x
  obtain ⟨w2, n2⟩ := y
  obtain ⟨w3, n3⟩ := z
  simp only [reverse, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K] (g e : K)

/-- The block `[[(w - 1) n / e, (w n - 1) / g], [(w - 1) / e, 0]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![(l.1 - 1) * l.2 / e, (l.1 * l.2 - 1) / g; (l.1 - 1) / e, 0]

theorem block_det (l : Label K) : (block g e l).det = -blockDet l / (g * e) := by
  simp only [block, Matrix.det_fin_two_of, blockDet]
  ring

/-- The explicit rational inverse of `forward g e`. -/
def solve (M : Entries K) : Triple (Label K) :=
  (((g * M.e31 * M.T e - M.D2 g e) / (g * M.e31 * M.T e), g * M.e11 / M.e21),
    ((M.e31 + e) / e, -(e * M.e21 * M.T e) / M.D2 g e),
    (e * M.N3 g e / M.D1 g e, M.U * M.D1 g e / (e * M.D3 g e)))

/-- The explicit rational inverse of `reverse g e`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  (((M.R1 g e - e * M.e31 * M.Tr g) / M.R1 g e, -(M.e11 * M.R1 g e) / M.R2 g e),
    (-(e * M.e31 * (M.e13 + g) * M.Tr g) / M.R3 g e, -M.R3 g e / (e * g * M.e31 * M.Tr g)),
    (M.Nr g e / (e * M.Tr g), -M.U / (g * M.e12 * M.e31)))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve g e (reverse g e q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev g e (forward g e q')

/-- The domain of the local map: a principal open subset of `K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse g e q).guard g e ≠ 0

/-- The domain of the inverse local map: a principal open subset of `K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward g e q').rguard g e ≠ 0

private theorem forward_product (a1 b1 c1 a2 b2 c2 a3 b3 c3 : K) :
    emb12 !![a1, b1; c1, 0] * emb13 !![a2, b2; c2, 0] * emb23 !![a3, b3; c3, 0] =
      !![a1 * a2, b1 * a3 + a1 * b2 * c3, b1 * b3;
        c1 * a2, c1 * b2 * c3, 0;
        c2, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (a1 b1 c1 a2 b2 c2 a3 b3 c3 : K) :
    emb23 !![a3, b3; c3, 0] * emb13 !![a2, b2; c2, 0] * emb12 !![a1, b1; c1, 0] =
      !![a1 * a2, a2 * b1, b2;
        a3 * c1 + b3 * c2 * a1, b3 * c2 * b1, 0;
        c3 * c1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- Equality of the two triple products of blocks with zero `(2,2)` entry, entry by entry. -/
private theorem product_eq_iff (a1 b1 c1 a2 b2 c2 a3 b3 c3 x1 y1 z1 x2 y2 z2 x3 y3 z3 : K) :
    emb12 !![x1, y1; z1, 0] * emb13 !![x2, y2; z2, 0] * emb23 !![x3, y3; z3, 0] =
        emb23 !![a3, b3; c3, 0] * emb13 !![a2, b2; c2, 0] * emb12 !![a1, b1; c1, 0] ↔
      x1 * x2 = a1 * a2 ∧ y1 * x3 + x1 * y2 * z3 = a2 * b1 ∧ y1 * y3 = b2 ∧
        z1 * x2 = a3 * c1 + b3 * c2 * a1 ∧ z1 * y2 * z3 = b3 * c2 * b1 ∧ z2 = c3 * c1 := by
  rw [forward_product, reverse_product]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 0 1) h
    · simpa using congrArg (fun M ↦ M 0 2) h
    · simpa using congrArg (fun M ↦ M 1 0) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 2 0) h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

variable {g e}

/-- The block is invertible when `blockDet` does not vanish. -/
theorem block_det_ne_zero (hg : g ≠ 0) (he : e ≠ 0) {l : Label K} (h : blockDet l ≠ 0) :
    (block g e l).det ≠ 0 := by
  rw [block_det]
  exact div_ne_zero (neg_ne_zero.mpr h) (mul_ne_zero hg he)

/-- The original local equation says that the two triple products have the same six entries in
positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)`, here scaled by nonzero constants; the other
three entries vanish on both sides. -/
theorem localEquation_iff (hg : g ≠ 0) (he : e ≠ 0) (q q' : Triple (Label K)) :
    LocalEquation (block g e) q q' ↔ forward g e q' = reverse g e q := by
  obtain ⟨⟨w1, n1⟩, ⟨w2, n2⟩, ⟨w3, n3⟩⟩ := q
  obtain ⟨⟨v1, m1⟩, ⟨v2, m2⟩, ⟨v3, m3⟩⟩ := q'
  rw [LocalEquation]
  simp only [block]
  rw [product_eq_iff]
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have hge2 : g * e ^ 2 ≠ 0 := mul_ne_zero hg he2
  have hg2e2 : g ^ 2 * e ^ 2 ≠ 0 := mul_ne_zero hg2 he2
  simp only [forward, reverse, Entries.mk.injEq]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · refine (mul_right_inj' he2).symm.trans (Eq.congr ?_ ?_) <;> field_simp
  · refine (mul_right_inj' hge2).symm.trans (Eq.congr ?_ ?_) <;> field_simp
  · refine (mul_right_inj' hg2).symm.trans (Eq.congr ?_ ?_) <;> field_simp
  · refine (mul_right_inj' hge2).symm.trans (Eq.congr ?_ ?_) <;> field_simp
  · refine (mul_right_inj' hg2e2).symm.trans (Eq.congr ?_ ?_) <;> field_simp
  · refine (mul_right_inj' he2).symm.trans (Eq.congr ?_ ?_) <;> field_simp

/-- On the principal open set of the guard, `solve g e` is a right inverse of `forward g e`. -/
theorem forward_solve (hg : g ≠ 0) (he : e ≠ 0) {M : Entries K} (hM : M.guard g e ≠ 0) :
    forward g e (solve g e M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨h21, hT⟩, hD1⟩, hD2⟩, hD3⟩, ⟨h13, h22⟩, h31⟩ := hM
  have hD1' : M.D1 g e = e * M.N3 g e - M.e31 * M.T e := rfl
  have hD2' : M.D2 g e = M.e22 * M.D1 g e - M.e21 * (M.e31 + e) * M.T e := rfl
  have hD3' : M.D3 g e = M.e11 * M.D2 g e + M.e31 * M.T e * (M.e21 - g * M.e11) := rfl
  have hU' : M.U = M.e11 * M.e22 - M.e12 * M.e21 := rfl
  have key : M.N3 g e * M.U - M.D3 g e = -(M.e13 * M.e21 * M.e31 * M.T e) := by
    simp only [Entries.D3, Entries.D2, Entries.D1, Entries.N3, Entries.U, Entries.T]
    ring
  -- `w - 1` and `w n - 1` for the three output labels
  have p1 : (g * M.e31 * M.T e - M.D2 g e) / (g * M.e31 * M.T e) - 1 =
      -M.D2 g e / (g * M.e31 * M.T e) := by
    field_simp
    ring
  have r1 : (g * M.e31 * M.T e - M.D2 g e) / (g * M.e31 * M.T e) * (g * M.e11 / M.e21) - 1 =
      -M.D3 g e / (M.e21 * M.e31 * M.T e) := by
    field_simp
    rw [hD3']
    ring
  have p2 : (M.e31 + e) / e - 1 = M.e31 / e := by
    field_simp
    ring
  have r2 : (M.e31 + e) / e * (-(e * M.e21 * M.T e) / M.D2 g e) - 1 =
      -(M.e22 * M.D1 g e) / M.D2 g e := by
    field_simp
    rw [hD2']
    ring
  have p3 : e * M.N3 g e / M.D1 g e - 1 = M.e31 * M.T e / M.D1 g e := by
    field_simp
    rw [hD1']
    ring
  have r3 : e * M.N3 g e / M.D1 g e * (M.U * M.D1 g e / (e * M.D3 g e)) - 1 =
      -(M.e13 * M.e21 * M.e31 * M.T e) / M.D3 g e := by
    rw [← key]
    field_simp
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solve, forward]
    rw [p1, p2]
    field_simp
  · simp only [solve, forward]
    rw [r1, p3, p1, r2]
    field_simp
    rw [hU']
    ring
  · simp only [solve, forward]
    rw [r1, r3]
    field_simp
  · simp only [solve, forward]
    rw [p1, p2]
    field_simp
  · simp only [solve, forward]
    rw [p1, r2, p3]
    field_simp
  · simp only [solve, forward]
    rw [p2]
    field_simp

/-- On the principal open set of the guard, `solve g e` is a left inverse of `forward g e`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (hg : g ≠ 0) (he : e ≠ 0) (q' : Triple (Label K))
    (h : (forward g e q').guard g e ≠ 0) : solve g e (forward g e q') = q' := by
  obtain ⟨⟨w1, n1⟩, ⟨w2, n2⟩, ⟨w3, n3⟩⟩ := q'
  generalize hM : forward g e ((w1, n1), (w2, n2), (w3, n3)) = M at h
  set Δ := n1 * n2 * w1 * w2 - n1 * n2 * w2 + n1 * n3 * w1 - n1 * w1 + n1 - n3 with hΔ
  have e11 : M.e11 = (w1 - 1) * n1 * ((w2 - 1) * n2) := by rw [← hM]; rfl
  have e21 : M.e21 = g * (w1 - 1) * ((w2 - 1) * n2) := by rw [← hM]; rfl
  have e31 : M.e31 = e * (w2 - 1) := by rw [← hM]; rfl
  have eT : M.T e = e * g * n2 * (w1 - 1) * (w2 - 1) * (w3 - 1) * Δ := by
    rw [← hM]
    simp only [Entries.T, forward, hΔ]
    ring
  have eN3 : M.N3 g e = e * g * n2 * w3 * (w1 - 1) * (w2 - 1) ^ 2 * Δ := by
    rw [← hM]
    simp only [Entries.N3, forward, hΔ]
    ring
  have eU : M.U = -(e * g * n2 * n3 * (w1 - 1) * (w2 - 1) * (w3 - 1) * (n1 * w1 - 1)) := by
    rw [← hM]
    simp only [Entries.U, forward]
    ring
  have e22 : M.e22 = g * (w1 - 1) * (w2 * n2 - 1) * (w3 - 1) := by rw [← hM]; rfl
  have eD1 : M.D1 g e = e ^ 2 * g * n2 * (w1 - 1) * (w2 - 1) ^ 2 * Δ := by
    rw [Entries.D1, eN3, eT, e31]
    ring
  have eD2 : M.D2 g e = -(e ^ 2 * g ^ 2 * n2 * (w1 - 1) ^ 2 * (w2 - 1) ^ 2 * (w3 - 1) * Δ) := by
    rw [Entries.D2, eD1, eT, e31, e21, e22]
    ring
  have eD3 : M.D3 g e =
      -(e ^ 2 * g ^ 2 * n2 ^ 2 * (w1 - 1) ^ 2 * (w2 - 1) ^ 3 * (w3 - 1) * (n1 * w1 - 1) * Δ) := by
    rw [Entries.D3, eD2, eT, e31, e21, e11]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨h21, hT⟩, hD1⟩, hD2⟩, hD3⟩, -, h31⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h31) hT)).mpr ?_
    rw [eD2, eT, e31]
    ring
  · refine (div_eq_iff h21).mpr ?_
    rw [e11, e21]
    ring
  · refine (div_eq_iff he).mpr ?_
    rw [e31]
    ring
  · refine (div_eq_iff hD2).mpr ?_
    rw [e21, eT, eD2]
    ring
  · refine (div_eq_iff hD1).mpr ?_
    rw [eN3, eD1]
    ring
  · refine (div_eq_iff (mul_ne_zero he hD3)).mpr ?_
    rw [eU, eD1, eD3]
    ring

/-- On the principal open set of `rguard`, `solveRev g e` is a right inverse of
`reverse g e`. -/
theorem reverse_solveRev (hg : g ≠ 0) (he : e ≠ 0) {M : Entries K} (hM : M.rguard g e ≠ 0) :
    reverse g e (solveRev g e M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨h12, hT⟩, hR1⟩, hR2⟩, hR3⟩, ⟨h13, h22⟩, h31⟩ := hM
  have hR1' : M.R1 g e = e * M.Tr g - M.Nr g e := rfl
  have hR2' : M.R2 g e = -(M.e11 * M.R1 g e) + M.e31 * M.Tr g * (e * M.e11 - M.e12) := rfl
  have hR3' : M.R3 g e = g * M.R2 g e - e * M.e31 * (M.e13 + g) * M.Tr g := rfl
  have hU' : M.U = M.e11 * M.e22 - M.e12 * M.e21 := rfl
  have key : M.Nr g e * (-M.U) - e * g * M.e12 * M.e31 * M.Tr g = -(M.e22 * M.R3 g e) := by
    simp only [Entries.R3, Entries.R2, Entries.R1, Entries.Nr, Entries.U, Entries.Tr]
    ring
  -- `w - 1` and `w n - 1` for the three output labels
  have p1 : (M.R1 g e - e * M.e31 * M.Tr g) / M.R1 g e - 1 =
      -(e * M.e31 * M.Tr g) / M.R1 g e := by
    field_simp
    ring
  have r1 : (M.R1 g e - e * M.e31 * M.Tr g) / M.R1 g e * (-(M.e11 * M.R1 g e) / M.R2 g e) - 1 =
      M.e12 * M.e31 * M.Tr g / M.R2 g e := by
    field_simp
    rw [hR2']
    ring
  have p2 : -(e * M.e31 * (M.e13 + g) * M.Tr g) / M.R3 g e - 1 = -(g * M.R2 g e) / M.R3 g e := by
    field_simp
    rw [hR3']
    ring
  have r2 : -(e * M.e31 * (M.e13 + g) * M.Tr g) / M.R3 g e *
      (-M.R3 g e / (e * g * M.e31 * M.Tr g)) - 1 = M.e13 / g := by
    field_simp
    ring
  have p3 : M.Nr g e / (e * M.Tr g) - 1 = -M.R1 g e / (e * M.Tr g) := by
    field_simp
    rw [hR1']
    ring
  have r3 : M.Nr g e / (e * M.Tr g) * (-M.U / (g * M.e12 * M.e31)) - 1 =
      -(M.e22 * M.R3 g e) / (e * g * M.e12 * M.e31 * M.Tr g) := by
    rw [← key]
    field_simp
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solveRev, reverse]
    rw [p1, p2]
    field_simp
  · simp only [solveRev, reverse]
    rw [p2, r1]
    field_simp
  · simp only [solveRev, reverse]
    rw [r2]
    field_simp
  · simp only [solveRev, reverse]
    rw [p3, p1, r3, p2]
    field_simp
    rw [hU']
    ring
  · simp only [solveRev, reverse]
    rw [r3, p2, r1]
    field_simp
  · simp only [solveRev, reverse]
    rw [p3, p1]
    field_simp

/-- On the principal open set of `rguard`, `solveRev g e` is a left inverse of `reverse g e`. -/
theorem solveRev_reverse (hg : g ≠ 0) (he : e ≠ 0) (q : Triple (Label K))
    (h : (reverse g e q).rguard g e ≠ 0) : solveRev g e (reverse g e q) = q := by
  obtain ⟨⟨w1, n1⟩, ⟨w2, n2⟩, ⟨w3, n3⟩⟩ := q
  generalize hM : reverse g e ((w1, n1), (w2, n2), (w3, n3)) = M at h
  set Δ := n1 * n3 * w2 * w3 - n1 * n3 * w3 - n1 * w2 + n1 + n3 * w3 - n3 with hΔ
  have e11 : M.e11 = (w1 - 1) * n1 * ((w2 - 1) * n2) := by rw [← hM]; rfl
  have e12 : M.e12 = e * ((w2 - 1) * n2) * (w1 * n1 - 1) := by rw [← hM]; rfl
  have e13 : M.e13 = g * (w2 * n2 - 1) := by rw [← hM]; rfl
  have e31 : M.e31 = (w3 - 1) * (w1 - 1) := by rw [← hM]; rfl
  have eT : M.Tr g = e * g * n2 * (w1 - 1) * (w2 - 1) * (n1 * w1 - 1) * Δ := by
    rw [← hM]
    simp only [Entries.Tr, reverse, hΔ]
    ring
  have eNr : M.Nr g e = e ^ 2 * g * n2 * w3 * (w1 - 1) * (w2 - 1) * (n1 * w1 - 1) * Δ := by
    rw [← hM]
    simp only [Entries.Nr, reverse, hΔ]
    ring
  have eU : M.U = -(e * g * n2 * n3 * (w1 - 1) * (w2 - 1) * (w3 - 1) * (n1 * w1 - 1)) := by
    rw [← hM]
    simp only [Entries.U, reverse]
    ring
  have eR1 : M.R1 g e =
      -(e ^ 2 * g * n2 * (w1 - 1) * (w2 - 1) * (w3 - 1) * (n1 * w1 - 1) * Δ) := by
    rw [Entries.R1, eNr, eT]
    ring
  have eR2 : M.R2 g e =
      e ^ 2 * g * n2 ^ 2 * (w1 - 1) ^ 2 * (w2 - 1) ^ 2 * (w3 - 1) * (n1 * w1 - 1) * Δ := by
    rw [Entries.R2, eR1, eT, e31, e11, e12]
    ring
  have eR3 : M.R3 g e =
      -(e ^ 2 * g ^ 2 * n2 ^ 2 * (w1 - 1) ^ 2 * (w2 - 1) * (w3 - 1) * (n1 * w1 - 1) * Δ) := by
    rw [Entries.R3, eR2, eT, e31, e13]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨h12, hT⟩, hR1⟩, hR2⟩, hR3⟩, -, h31⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff hR1).mpr ?_
    rw [eR1, eT, e31]
    ring
  · refine (div_eq_iff hR2).mpr ?_
    rw [e11, eR1, eR2]
    ring
  · refine (div_eq_iff hR3).mpr ?_
    rw [e31, e13, eT, eR3]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero he hg) h31) hT)).mpr ?_
    rw [eR3, e31, eT]
    ring
  · refine (div_eq_iff (mul_ne_zero he hT)).mpr ?_
    rw [eNr, eT]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h12) h31)).mpr ?_
    rw [eU, e12, e31]
    ring

/-- Generic local uniqueness of the output, pointwise form: for every input in the domain, the
original local equation holds exactly for the explicit output, among all candidate outputs. -/
theorem local_iff (hg : g ≠ 0) (he : e ≠ 0) (q : Triple (Label K)) (hq : Domain g e q)
    (q' : Triple (Label K)) : LocalEquation (block g e) q q' ↔ q' = localMap g e q := by
  rw [localEquation_iff hg he]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward hg he q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve hg he hq

/-- Generic local uniqueness of the input, pointwise form. -/
theorem inverse_local_iff (hg : g ≠ 0) (he : e ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain g e q') (q : Triple (Label K)) :
    LocalEquation (block g e) q q' ↔ q = invMap g e q' := by
  rw [localEquation_iff hg he]
  constructor
  · intro h
    rw [invMap, h]
    exact (solveRev_reverse hg he q (h ▸ hq')).symm
  · rintro rfl
    exact (reverse_solveRev hg he hq').symm

/-- Nonvanishing of `blockDet` at the three labels, from the last factor of a guard. -/
private theorem det_ne_zero_of_prod (hg : g ≠ 0) (he : e ≠ 0) {x y z : Label K}
    (h : g * e * (blockDet x * blockDet y * blockDet z) ≠ 0) :
    (block g e x).det ≠ 0 ∧ (block g e y).det ≠ 0 ∧ (block g e z).det ≠ 0 := by
  have h' := right_ne_zero_of_mul h
  exact ⟨block_det_ne_zero hg he (left_ne_zero_of_mul (left_ne_zero_of_mul h')),
    block_det_ne_zero hg he (right_ne_zero_of_mul (left_ne_zero_of_mul h')),
    block_det_ne_zero hg he (right_ne_zero_of_mul h')⟩

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (hg : g ≠ 0) (he : e ≠ 0) (q : Triple (Label K))
    (hq : Domain g e q) :
    (block g e q.1).det ≠ 0 ∧ (block g e q.2.1).det ≠ 0 ∧ (block g e q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [prod_reverse] at h
  exact det_ne_zero_of_prod hg he h

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (hg : g ≠ 0) (he : e ≠ 0) (q : Triple (Label K))
    (hq : Domain g e q) :
    (block g e (localMap g e q).1).det ≠ 0 ∧ (block g e (localMap g e q).2.1).det ≠ 0 ∧
      (block g e (localMap g e q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward g e (localMap g e q) = reverse g e q := forward_solve hg he hq
  rw [← hf] at h
  generalize localMap g e q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [prod_forward] at h
  exact det_ne_zero_of_prod hg he h

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (hg : g ≠ 0) (he : e ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain g e q') :
    (block g e q'.1).det ≠ 0 ∧ (block g e q'.2.1).det ≠ 0 ∧ (block g e q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [prod_forward] at h
  exact det_ne_zero_of_prod hg he h

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (hg : g ≠ 0) (he : e ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain g e q') :
    (block g e (invMap g e q').1).det ≠ 0 ∧ (block g e (invMap g e q').2.1).det ≠ 0 ∧
      (block g e (invMap g e q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse g e (invMap g e q') = forward g e q' := reverse_solveRev hg he hq'
  rw [← hf] at h
  generalize invMap g e q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [prod_reverse] at h
  exact det_ne_zero_of_prod hg he h

end IntegrableSystems.Simplex.GaugeClass8.DQ
