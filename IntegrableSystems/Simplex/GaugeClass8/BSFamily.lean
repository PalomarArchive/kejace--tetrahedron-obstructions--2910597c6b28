module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The hyperplane family `bS`: `a d + c d + g c² = 0` inside `{b = 0}`

The label variety is `K²` with coordinates `(t, d)`, and the shared block is

    A_g(t, d) = [[-t d (1 + g t), 0], [t d, d]],

a polynomial parametrization (`t = c / d`) of the surface `a d + c d + g c² = 0` in the coordinate
hyperplane `{b = 0}` of `GL₂` (family `bS`, Newton polytope `B3`, of
`docs/conjectures/s-rigid-hyperplanes.md`, §3). Its determinant is `-t d² (1 + g t)`.

For lower triangular blocks both triple products are lower triangular, with six possibly nonzero
entries, in positions `(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)`:

    A₁₂(u) A₁₃(v) A₂₃(w) = forward g (u, v, w),   A₂₃(z) A₁₃(y) A₁₂(x) = reverse g (x, y, z).

`solve g` and `solveRev g` are explicit rational inverses of `forward g` and `reverse g`.

Main results, for every field `K` and every `g ≠ 0`:

* `localEquation_iff`: the local equation says `forward g q' = reverse g q`.
* `local_iff`: for every input in `Domain g`, a candidate output solves the local equation if and
  only if it equals `localMap g` of the input.
* `inverse_local_iff`: for every output in `InvDomain g`, a candidate input solves the local
  equation if and only if it equals `invMap g` of the output.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BS

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(t, d)`; the block is `[[-t d (1 + g t), 0], [t d, d]]`. -/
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

/-- `e11 + e21`; equals `g d₁ d₂ t₁² t₂ (1 + g t₂)` on forward products. -/
def P : R := M.e11 + M.e21

/-- `g e32 + e33`; equals `d₂ d₃ (1 + g t₃)` on forward products. -/
def U : R := g * M.e32 + M.e33

/-- Equals `d₁² d₂⁴ d₃² t₁² t₂² t₃ (1 + g t₂) (1 + g t₃)` on forward products. -/
def W : R := M.e21 ^ 2 * M.e32 * M.U g + M.P * M.e22 * M.e31 ^ 2 * M.e33

/-- The polynomial whose nonvanishing defines the domain of `solve`. -/
def guard : R :=
  M.e21 * M.e31 * M.e32 * M.P * M.U g * M.W g * (M.e11 * M.e22 * M.e33)

/-- `e22 + e32`; equals `-g d₁ d₃ t₃²` on reverse products. -/
def Q : R := M.e22 + M.e32

/-- `g e21 + e22`; equals `-d₁ d₃ t₃ (1 + g t₁) (1 + g t₃)` on reverse products. -/
def V : R := g * M.e21 + M.e22

/-- Equals `-d₁² d₂ d₃² t₁ t₂ t₃ (1 + g t₁) (1 + g t₃)` on reverse products. -/
def D : R := M.e21 * M.e32 - M.e22 * M.e31

/-- Equals `d₁⁵ d₂² d₃⁵ t₁² t₂ t₃⁴ (1 + g t₁)² (1 + g t₃)²` on reverse products. -/
def L : R := M.e11 * M.e21 * M.e32 ^ 2 * M.e33 * M.V g + M.Q * M.D ^ 2

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. -/
def rguard : R :=
  M.e21 * M.e32 * M.Q * M.V g * M.D * M.L g * (M.e11 * M.e22 * M.e33)

end Entries

/-- The `a`-entry of a block: `-t d (1 + g t)`. -/
def alpha (l : R × R) : R := -(l.1 * l.2 * (1 + g * l.1))

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : (R × R) × (R × R) × (R × R) → Entries R
  | (u, v, w) =>
    { e11 := alpha g u * alpha g v
      e21 := u.1 * u.2 * alpha g v
      e22 := u.2 * alpha g w
      e31 := v.1 * v.2
      e32 := v.2 * (w.1 * w.2)
      e33 := v.2 * w.2 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : (R × R) × (R × R) × (R × R) → Entries R
  | (x, y, z) =>
    { e11 := alpha g y * alpha g x
      e21 := alpha g z * (x.1 * x.2)
      e22 := alpha g z * x.2
      e31 := z.1 * z.2 * (x.1 * x.2) + z.2 * (y.1 * y.2) * alpha g x
      e32 := z.1 * z.2 * x.2
      e33 := z.2 * y.2 }

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (l : R × R) : R := alpha g l * l.2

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

/-- The block `[[-t d (1 + g t), 0], [t d, d]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![alpha g l, 0; l.1 * l.2, l.2]

theorem block_det (l : Label K) : (block g l).det = blockDet g l := by
  simp [block, Matrix.det_fin_two, blockDet]

theorem block_det_ne_zero {l : Label K} (h : blockDet g l ≠ 0) : (block g l).det ≠ 0 := by
  rw [block_det]
  exact h

/-- The explicit rational inverse of `forward g`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((-M.P / (g * M.e21), g * M.W g / (M.e31 * M.e32 * M.P * M.U g)),
    (-(M.e22 * M.e31 ^ 2 * M.e33 * M.P) / (g * M.W g),
      -(g * M.W g) / (M.e22 * M.e31 * M.e33 * M.P)),
    (M.e32 / M.e33, -(M.e22 * M.e31 * M.e33 ^ 2 * M.P) / (g * M.W g)))

/-- The explicit rational inverse of `reverse g`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  ((M.e21 / M.e22, -(g * M.e22 * M.L g) / (M.e21 * M.e33 * M.Q * M.V g * M.D)),
    (-(M.Q * M.D ^ 2) / (g * M.L g), M.e22 * M.L g / (M.e21 * M.e32 ^ 2 * M.V g * M.D)),
    (-M.Q / (g * M.e32), M.e21 * M.e32 ^ 2 * M.e33 * M.V g * M.D / (M.e22 * M.L g)))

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
      !![alpha g u * alpha g v, 0, 0;
        u.1 * u.2 * alpha g v, u.2 * alpha g w, 0;
        v.1 * v.2, v.2 * (w.1 * w.2), v.2 * w.2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (x y z : Label K) :
    emb23 (block g z) * emb13 (block g y) * emb12 (block g x) =
      !![alpha g y * alpha g x, 0, 0;
        alpha g z * (x.1 * x.2), alpha g z * x.2, 0;
        z.1 * z.2 * (x.1 * x.2) + z.2 * (y.1 * y.2) * alpha g x, z.1 * z.2 * x.2,
          z.2 * y.2] := by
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
  obtain ⟨⟨⟨⟨⟨⟨h21, h31⟩, h32⟩, hP⟩, hU⟩, hW⟩, ⟨h11, h22⟩, h33⟩ := hM
  have hP' : M.P = M.e11 + M.e21 := rfl
  have hW' : M.W g = M.e21 ^ 2 * M.e32 * M.U g + M.P * M.e22 * M.e31 ^ 2 * M.e33 := rfl
  have hU' : M.U g = g * M.e32 + M.e33 := rfl
  -- the `a`-entries of the three output blocks
  have ha1 : alpha g (solve g M).1 =
      -(M.e11 * M.W g) / (M.e21 ^ 2 * M.e31 * M.e32 * M.U g) := by
    simp only [alpha, solve]
    field_simp
    rw [hP']
    ring
  have ha2 : alpha g (solve g M).2.1 =
      -(M.e21 ^ 2 * M.e31 * M.e32 * M.U g) / M.W g := by
    simp only [alpha, solve]
    field_simp
    rw [hW']
    ring
  have ha3 : alpha g (solve g M).2.2 =
      M.e22 * M.e31 * M.e32 * M.P * M.U g / (g * M.W g) := by
    simp only [alpha, solve]
    field_simp
    rw [hU']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · change alpha g (solve g M).1 * alpha g (solve g M).2.1 = M.e11
    rw [ha1, ha2]
    field_simp
  · change (solve g M).1.1 * (solve g M).1.2 * alpha g (solve g M).2.1 = M.e21
    rw [ha2]
    simp only [solve]
    field_simp
  · change (solve g M).1.2 * alpha g (solve g M).2.2 = M.e22
    rw [ha3]
    simp only [solve]
    field_simp
  · change (solve g M).2.1.1 * (solve g M).2.1.2 = M.e31
    simp only [solve]
    field_simp
  · change (solve g M).2.1.2 * ((solve g M).2.2.1 * (solve g M).2.2.2) = M.e32
    simp only [solve]
    field_simp
  · change (solve g M).2.1.2 * (solve g M).2.2.2 = M.e33
    simp only [solve]
    field_simp

/-- On the principal open set of the guard, `solve g` is a left inverse of `forward g`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (hg : g ≠ 0) (q' : Triple (Label K)) (h : (forward g q').guard g ≠ 0) :
    solve g (forward g q') = q' := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q'
  generalize hM : forward g ((t1, d1), (t2, d2), (t3, d3)) = M at h
  have e21 : M.e21 = -(d1 * d2 * t1 * t2 * (1 + g * t2)) := by
    rw [← hM]
    simp only [forward, alpha]
    ring
  have e22 : M.e22 = -(d1 * d3 * t3 * (1 + g * t3)) := by
    rw [← hM]
    simp only [forward, alpha]
    ring
  have e31 : M.e31 = t2 * d2 := by rw [← hM]; rfl
  have e32 : M.e32 = d2 * (t3 * d3) := by rw [← hM]; rfl
  have e33 : M.e33 = d2 * d3 := by rw [← hM]; rfl
  have eP : M.P = g * d1 * d2 * t1 ^ 2 * t2 * (1 + g * t2) := by
    rw [← hM]
    simp only [Entries.P, forward, alpha]
    ring
  have eU : M.U g = d2 * d3 * (1 + g * t3) := by
    rw [Entries.U, e32, e33]
    ring
  have eW : M.W g =
      d1 ^ 2 * d2 ^ 4 * d3 ^ 2 * t1 ^ 2 * t2 ^ 2 * t3 * (1 + g * t2) * (1 + g * t3) := by
    rw [Entries.W, eP, eU, e21, e22, e31, e32, e33]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h21, h31⟩, h32⟩, hP⟩, hU⟩, hW⟩, ⟨-, h22⟩, h33⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero hg h21)).mpr ?_
    rw [eP, e21]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h31 h32) hP) hU)).mpr ?_
    rw [eW, e31, e32, eP, eU]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hW)).mpr ?_
    rw [e22, e31, e33, eP, eW]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h22 h31) h33) hP)).mpr ?_
    rw [eW, e22, e31, e33, eP]
    ring
  · refine (div_eq_iff h33).mpr ?_
    rw [e32, e33]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hW)).mpr ?_
    rw [e22, e31, e33, eP, eW]
    ring

/-- On the principal open set of `rguard`, `solveRev g` is a right inverse of `reverse g`. -/
theorem reverse_solveRev (hg : g ≠ 0) {M : Entries K} (hM : M.rguard g ≠ 0) :
    reverse g (solveRev g M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h21, h32⟩, hQ⟩, hV⟩, hD⟩, hL⟩, ⟨h11, h22⟩, h33⟩ := hM
  have hQ' : M.Q = M.e22 + M.e32 := rfl
  have hV' : M.V g = g * M.e21 + M.e22 := rfl
  have hD' : M.D = M.e21 * M.e32 - M.e22 * M.e31 := rfl
  have hL' : M.L g = M.e11 * M.e21 * M.e32 ^ 2 * M.e33 * M.V g + M.Q * M.D ^ 2 := rfl
  -- the `a`-entries of the three input blocks
  have ha1 : alpha g (solveRev g M).1 = g * M.L g / (M.e22 * M.e33 * M.Q * M.D) := by
    simp only [alpha, solveRev]
    field_simp
    rw [hV']
    ring
  have ha2 : alpha g (solveRev g M).2.1 =
      M.e11 * M.e22 * M.e33 * M.Q * M.D / (g * M.L g) := by
    simp only [alpha, solveRev]
    field_simp
    rw [hL']
    ring
  have ha3 : alpha g (solveRev g M).2.2 =
      -(M.e21 * M.e33 * M.Q * M.V g * M.D) / (g * M.L g) := by
    simp only [alpha, solveRev]
    field_simp
    rw [hQ']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · change alpha g (solveRev g M).2.1 * alpha g (solveRev g M).1 = M.e11
    rw [ha1, ha2]
    field_simp
  · change alpha g (solveRev g M).2.2 * ((solveRev g M).1.1 * (solveRev g M).1.2) = M.e21
    rw [ha3]
    simp only [solveRev]
    field_simp
  · change alpha g (solveRev g M).2.2 * (solveRev g M).1.2 = M.e22
    rw [ha3]
    simp only [solveRev]
    field_simp
  · change (solveRev g M).2.2.1 * (solveRev g M).2.2.2 *
        ((solveRev g M).1.1 * (solveRev g M).1.2) +
      (solveRev g M).2.2.2 * ((solveRev g M).2.1.1 * (solveRev g M).2.1.2) *
        alpha g (solveRev g M).1 = M.e31
    rw [ha1]
    simp only [solveRev]
    field_simp
    rw [hD']
    ring
  · change (solveRev g M).2.2.1 * (solveRev g M).2.2.2 * (solveRev g M).1.2 = M.e32
    simp only [solveRev]
    field_simp
  · change (solveRev g M).2.2.2 * (solveRev g M).2.1.2 = M.e33
    simp only [solveRev]
    field_simp

/-- On the principal open set of `rguard`, `solveRev g` is a left inverse of `reverse g`. -/
theorem solveRev_reverse (hg : g ≠ 0) (q : Triple (Label K)) (h : (reverse g q).rguard g ≠ 0) :
    solveRev g (reverse g q) = q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  generalize hM : reverse g ((t1, d1), (t2, d2), (t3, d3)) = M at h
  have e11 : M.e11 = d1 * d2 * t1 * t2 * (1 + g * t1) * (1 + g * t2) := by
    rw [← hM]
    simp only [reverse, alpha]
    ring
  have e21 : M.e21 = -(d1 * d3 * t1 * t3 * (1 + g * t3)) := by
    rw [← hM]
    simp only [reverse, alpha]
    ring
  have e22 : M.e22 = -(d1 * d3 * t3 * (1 + g * t3)) := by
    rw [← hM]
    simp only [reverse, alpha]
    ring
  have e32 : M.e32 = t3 * d3 * d1 := by rw [← hM]; rfl
  have e33 : M.e33 = d3 * d2 := by rw [← hM]; rfl
  have eQ : M.Q = -(g * d1 * d3 * t3 ^ 2) := by
    rw [Entries.Q, e22, e32]
    ring
  have eV : M.V g = -(d1 * d3 * t3 * (1 + g * t1) * (1 + g * t3)) := by
    rw [Entries.V, e21, e22]
    ring
  have eD : M.D = -(d1 ^ 2 * d2 * d3 ^ 2 * t1 * t2 * t3 * (1 + g * t1) * (1 + g * t3)) := by
    rw [← hM]
    simp only [Entries.D, reverse, alpha]
    ring
  have eL : M.L g =
      d1 ^ 5 * d2 ^ 2 * d3 ^ 5 * t1 ^ 2 * t2 * t3 ^ 4 * (1 + g * t1) ^ 2 * (1 + g * t3) ^ 2 := by
    rw [Entries.L, eV, eQ, eD, e11, e21, e32, e33]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h21, h32⟩, hQ⟩, hV⟩, hD⟩, hL⟩, ⟨-, h22⟩, h33⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff h22).mpr ?_
    rw [e21, e22]
    ring
  · refine (div_eq_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h21 h33) hQ) hV) hD)).mpr ?_
    rw [e22, eL, e21, e33, eQ, eV, eD]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hL)).mpr ?_
    rw [eQ, eD, eL]
    ring
  · refine (div_eq_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h21 (pow_ne_zero 2 h32)) hV) hD)).mpr ?_
    rw [e22, eL, e21, e32, eV, eD]
    ring
  · refine (div_eq_iff (mul_ne_zero hg h32)).mpr ?_
    rw [eQ, e32]
    ring
  · refine (div_eq_iff (mul_ne_zero h22 hL)).mpr ?_
    rw [e21, e32, e33, eV, eD, e22, eL]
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

end IntegrableSystems.Simplex.GaugeClass8.BS
