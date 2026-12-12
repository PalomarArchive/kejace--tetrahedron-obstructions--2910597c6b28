module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The lower-triangular surface `X_g`: an explicit birational local map

For `g ∈ K` let `X_g = {[[a, 0], [c, d]] : a d = d + g c − (1 + g) c d}`. The chart
`(t, d) ↦ [[1 + g t − (1 + g) t d, 0], [t d, d]]` is a polynomial parametrization of `X_g`
(`c = t d`; `block_surface`), birational onto `X_g` with inverse `t = c / d` on `d ≠ 0`.

For lower-triangular blocks both triple products of the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)          (q = (x, y, z), q' = (u, v, w))

are lower-triangular `3 × 3` matrices with six entries (`Entries`), and `dim X³ = 6`. Both
entry maps have explicit rational inverses:

* `forward_solve`, `solve_forward`: on `guard ≠ 0`, `forward` and `solve` are inverse;
* `reverse_solveRev`, `solveRev_reverse`: on `rguard ≠ 0`, `reverse` and `solveRev` are inverse;
* `local_iff`: for every input in `Domain g`, a candidate output in `X³` solves the local equation
  if and only if it equals `localMap g` of the input (unique output);
* `inverse_local_iff`: for every output in `InvDomain g`, a candidate input solves it if and only
  if it equals `invMap g` of the output (unique input);
* `localMap_eq`: on `Domain g`, `localMap g` is the explicit rational map `xmap g`.

Every statement holds over every field and for every `g`; the guards contain the factors `g` and
`1 + g`, so the domains are empty for `g = 0` and the inverse domain is empty for `g = -1`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7.Tri

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(t, d)`; the block is `[[1 + g t − (1 + g) t d, 0], [t d, d]]`. -/
abbrev Label (K : Type*) := K × K

/-- The six entries of a lower-triangular `3 × 3` matrix. -/
@[ext]
structure Entries (K : Type*) where
  /-- Entry `(1,1)`. -/
  m11 : K
  /-- Entry `(2,1)`. -/
  m21 : K
  /-- Entry `(2,2)`. -/
  m22 : K
  /-- Entry `(3,1)`. -/
  m31 : K
  /-- Entry `(3,2)`. -/
  m32 : K
  /-- Entry `(3,3)`. -/
  m33 : K

section Polynomial

variable {R : Type*} [CommRing R] (g : R)

namespace Entries

variable (M : Entries R)

/-- The coefficient of the linear equation for the third output `d`-coordinate. -/
def Kd : R := g * (M.m22 * M.m31 - (1 + g) * M.m21 * M.m32)

/-- The right side of the linear equation for the third output `d`-coordinate. -/
def Z : R :=
  (M.m11 + (1 + g) * M.m21) * M.m22 * M.m33 - M.m22 * M.m33 * (1 - (1 + g) * M.m31) -
    g * M.m21 * (M.m33 + g * M.m32)

/-- `m33 · Kd ·` the upper-left entry of the third output block. -/
def A3 : R := M.m33 * M.Kd g + g * M.m32 * M.Kd g - (1 + g) * M.m32 * M.Z g

/-- `m33 · Kd ·` the upper-left entry of the second output block. -/
def A2 : R := M.m33 * M.Kd g * (1 - (1 + g) * M.m31) + g * M.m31 * M.Z g

/-- The determinant. -/
def det : R := M.m11 * M.m22 * M.m33

/-- The polynomial whose nonvanishing defines the domain of `solve`. -/
def guard : R := M.m22 * M.m33 * M.Kd g * M.Z g * M.A3 g * M.A2 g * M.det

/-- Numerator of the reciprocal of the third input `d`-coordinate. -/
def Wn : R :=
  g * (1 + g) * M.m21 * M.m32 * M.m33 + g * M.m21 * M.m22 * M.m33 +
    (1 + g) * M.m21 * M.m32 * M.m33 + g * M.m21 * M.m32 - g * M.m21 * M.m33 -
    g * M.m22 * M.m31 + M.m11 * M.m22 * M.m33 + M.m21 * M.m22 * M.m33 - M.m22 * M.m33

/-- Denominator of the reciprocal of the third input `d`-coordinate. -/
def Wd : R := (1 + g) * M.m33 * ((1 + g) * M.m21 * M.m32 - M.m22 * M.m31)

/-- `Wd ·` the first input `d`-coordinate. -/
def D1n : R := (M.m22 + (1 + g) * M.m32) * M.Wd g - g * M.m32 * M.Wn g

/-- `m22 · Wd ·` the upper-left entry of the first input block. -/
def A1n : R := M.m22 * M.Wd g + g * M.m21 * M.Wd g - (1 + g) * M.m21 * M.D1n g

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. -/
def rguard : R := M.m22 * M.m33 * M.Wn g * M.Wd g * M.D1n g * M.A1n g * M.det

end Entries

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : Triple (Label R) → Entries R
  | ((t1, d1), (t2, d2), (t3, d3)) =>
    { m11 := (1 + g * t1 - (1 + g) * t1 * d1) * (1 + g * t2 - (1 + g) * t2 * d2)
      m21 := t1 * d1 * (1 + g * t2 - (1 + g) * t2 * d2)
      m22 := d1 * (1 + g * t3 - (1 + g) * t3 * d3)
      m31 := t2 * d2
      m32 := d2 * d3 * t3
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : Triple (Label R) → Entries R
  | ((t1, d1), (t2, d2), (t3, d3)) =>
    { m11 := (1 + g * t2 - (1 + g) * t2 * d2) * (1 + g * t1 - (1 + g) * t1 * d1)
      m21 := t1 * d1 * (1 + g * t3 - (1 + g) * t3 * d3)
      m22 := d1 * (1 + g * t3 - (1 + g) * t3 * d3)
      m31 := d3 * (t1 * d1 * t3 + t2 * d2 * (1 + g * t1 - (1 + g) * t1 * d1))
      m32 := d1 * d3 * t3
      m33 := d2 * d3 }

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (l : Label R) : R := (1 + g * l.1 - (1 + g) * l.1 * l.2) * l.2

theorem det_forward (u v w : Label R) :
    (forward g (u, v, w)).det = blockDet g u * blockDet g v * blockDet g w := by
  obtain ⟨t1, d1⟩ := u
  obtain ⟨t2, d2⟩ := v
  obtain ⟨t3, d3⟩ := w
  simp only [forward, Entries.det, blockDet]
  ring

theorem det_reverse (x y z : Label R) :
    (reverse g (x, y, z)).det = blockDet g x * blockDet g y * blockDet g z := by
  obtain ⟨t1, d1⟩ := x
  obtain ⟨t2, d2⟩ := y
  obtain ⟨t3, d3⟩ := z
  simp only [reverse, Entries.det, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K] (g : K)

/-- The block `[[1 + g t − (1 + g) t d, 0], [t d, d]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![1 + g * l.1 - (1 + g) * l.1 * l.2, 0; l.1 * l.2, l.2]

theorem block_det (l : Label K) : (block g l).det = blockDet g l := by
  simp [block, Matrix.det_fin_two, blockDet]

/-- Every block lies on the surface `a d = d + g c − (1 + g) c d` inside `{b = 0}`. -/
theorem block_surface (l : Label K) :
    block g l 0 1 = 0 ∧
      block g l 0 0 * block g l 1 1 =
        block g l 1 1 + g * block g l 1 0 - (1 + g) * block g l 1 0 * block g l 1 1 := by
  obtain ⟨t, d⟩ := l
  refine ⟨by simp [block], ?_⟩
  simp only [block, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  ring

/-- Every point `(a, c, d)` of the surface with `d ≠ 0` is a block: take `t = c / d`. -/
theorem block_of_surface {a c d : K} (hd : d ≠ 0)
    (h : a * d = d + g * c - (1 + g) * c * d) :
    block g (c / d, d) = !![a, 0; c, d] := by
  have ha : a = 1 + g * (c / d) - (1 + g) * (c / d) * d := by
    field_simp
    linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, ha, div_mul_cancel₀ c hd]

/-- The explicit rational inverse of `forward`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((M.m21 * M.A3 g / (M.m22 * M.A2 g), M.m22 * M.m33 * M.Kd g / M.A3 g),
    (M.m31 * M.Z g / (M.m33 * M.Kd g), M.m33 * M.Kd g / M.Z g),
    (M.m32 / M.m33, M.Z g / M.Kd g))

/-- The explicit rational inverse of `reverse`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  ((M.m21 / M.m22, M.D1n g / M.Wd g),
    ((M.m22 * M.m31 - M.m21 * M.m32) * M.Wd g / (M.m33 * M.A1n g), M.m33 * M.Wn g / M.Wd g),
    (M.m32 * M.Wn g / M.D1n g, M.Wd g / M.Wn g))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve g (reverse g q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev g (forward g q')

/-- The domain of the local map: a principal open subset of `X³ = K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse g q).guard g ≠ 0

/-- The domain of the inverse local map: a principal open subset of `X³ = K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward g q').rguard g ≠ 0

private theorem forward_product (t1 d1 t2 d2 t3 d3 : K) :
    emb12 (block g (t1, d1)) * emb13 (block g (t2, d2)) * emb23 (block g (t3, d3)) =
      !![(1 + g * t1 - (1 + g) * t1 * d1) * (1 + g * t2 - (1 + g) * t2 * d2), 0, 0;
        t1 * d1 * (1 + g * t2 - (1 + g) * t2 * d2), d1 * (1 + g * t3 - (1 + g) * t3 * d3), 0;
        t2 * d2, d2 * d3 * t3, d2 * d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

private theorem reverse_product (t1 d1 t2 d2 t3 d3 : K) :
    emb23 (block g (t3, d3)) * emb13 (block g (t2, d2)) * emb12 (block g (t1, d1)) =
      !![(1 + g * t2 - (1 + g) * t2 * d2) * (1 + g * t1 - (1 + g) * t1 * d1), 0, 0;
        t1 * d1 * (1 + g * t3 - (1 + g) * t3 * d3), d1 * (1 + g * t3 - (1 + g) * t3 * d3), 0;
        d3 * (t1 * d1 * t3 + t2 * d2 * (1 + g * t1 - (1 + g) * t1 * d1)), d1 * d3 * t3,
          d2 * d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The original local equation says that the two triple products have the same six
lower-triangular entries; the entries above the diagonal vanish on both sides. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ forward g q' = reverse g q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  obtain ⟨⟨e1, f1⟩, ⟨e2, f2⟩, ⟨e3, f3⟩⟩ := q'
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

/-- On the principal open set of the guard, `solve` is a right inverse of `forward`. -/
theorem forward_solve {M : Entries K} (hM : M.guard g ≠ 0) : forward g (solve g M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h22, h33⟩, hK⟩, hZ⟩, hA3⟩, hA2⟩, -⟩ := hM
  have hA3' : M.A3 g = M.m33 * M.Kd g + g * M.m32 * M.Kd g - (1 + g) * M.m32 * M.Z g := rfl
  have hA2' : M.A2 g = M.m33 * M.Kd g * (1 - (1 + g) * M.m31) + g * M.m31 * M.Z g := rfl
  have hZ' : M.Z g = (M.m11 + (1 + g) * M.m21) * M.m22 * M.m33 -
      M.m22 * M.m33 * (1 - (1 + g) * M.m31) - g * M.m21 * (M.m33 + g * M.m32) := rfl
  have hK' : M.Kd g = g * (M.m22 * M.m31 - (1 + g) * M.m21 * M.m32) := rfl
  have a3 : 1 + g * (M.m32 / M.m33) - (1 + g) * (M.m32 / M.m33) * (M.Z g / M.Kd g) =
      M.A3 g / (M.m33 * M.Kd g) := by
    rw [hA3']
    field_simp
  have a2 : 1 + g * (M.m31 * M.Z g / (M.m33 * M.Kd g)) -
      (1 + g) * (M.m31 * M.Z g / (M.m33 * M.Kd g)) * (M.m33 * M.Kd g / M.Z g) =
      M.A2 g / (M.m33 * M.Kd g) := by
    rw [hA2']
    field_simp
    ring
  have a1 : (1 + g * (M.m21 * M.A3 g / (M.m22 * M.A2 g)) -
      (1 + g) * (M.m21 * M.A3 g / (M.m22 * M.A2 g)) * (M.m22 * M.m33 * M.Kd g / M.A3 g)) *
      (M.A2 g / (M.m33 * M.Kd g)) = M.m11 := by
    field_simp
    rw [hA2', hA3', hZ', hK']
    ring
  ext
  · simp only [solve, forward]
    rw [a2, a1]
  · simp only [solve, forward]
    rw [a2]
    field_simp
  · simp only [solve, forward]
    rw [a3]
    field_simp
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp

/-- The polynomial `S` with `Kd (forward q') = g d₁ d₂ S`. -/
def fwdS (q' : Triple (Label K)) : K :=
  (1 + g) ^ 2 * q'.2.1.2 * q'.2.2.2 * q'.1.1 * q'.2.1.1 * q'.2.2.1 -
    g * (1 + g) * q'.2.2.2 * q'.1.1 * q'.2.1.1 * q'.2.2.1 -
    (1 + g) * q'.2.2.2 * q'.1.1 * q'.2.2.1 - (1 + g) * q'.2.2.2 * q'.2.1.1 * q'.2.2.1 +
    g * q'.2.1.1 * q'.2.2.1 + q'.2.1.1

/-- On the principal open set of the guard, `solve` is a left inverse of `forward`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (q' : Triple (Label K)) (h : (forward g q').guard g ≠ 0) :
    solve g (forward g q') = q' := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q'
  obtain ⟨S, hS⟩ : ∃ S, S = fwdS g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  simp only [fwdS] at hS
  generalize hM : forward g ((t1, d1), (t2, d2), (t3, d3)) = M at h
  have e21 : M.m21 = t1 * d1 * (1 + g * t2 - (1 + g) * t2 * d2) := by rw [← hM]; rfl
  have e22 : M.m22 = d1 * (1 + g * t3 - (1 + g) * t3 * d3) := by rw [← hM]; rfl
  have e31 : M.m31 = t2 * d2 := by rw [← hM]; rfl
  have e32 : M.m32 = d2 * d3 * t3 := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  have eK : M.Kd g = g * d1 * d2 * S := by
    rw [← hM, hS]
    simp only [Entries.Kd, forward]
    ring
  have eZ : M.Z g = g * d1 * d2 * d3 * S := by
    rw [← hM, hS]
    simp only [Entries.Z, forward]
    ring
  have eA3 : M.A3 g = g * d1 * d2 ^ 2 * d3 * (1 + g * t3 - (1 + g) * t3 * d3) * S := by
    rw [Entries.A3, eK, eZ, e33, e32]
    ring
  have eA2 : M.A2 g = g * d1 * d2 ^ 2 * d3 * (1 + g * t2 - (1 + g) * t2 * d2) * S := by
    rw [Entries.A2, eK, eZ, e33, e31]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h22, h33⟩, hK⟩, hZ⟩, hA3⟩, hA2⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero h22 hA2)).mpr ?_
    rw [e21, eA3, e22, eA2]
    ring
  · refine (div_eq_iff hA3).mpr ?_
    rw [e22, e33, eK, eA3]
    ring
  · refine (div_eq_iff (mul_ne_zero h33 hK)).mpr ?_
    rw [e31, eZ, e33, eK]
    ring
  · refine (div_eq_iff hZ).mpr ?_
    rw [e33, eK, eZ]
    ring
  · refine (div_eq_iff h33).mpr ?_
    rw [e32, e33]
    ring
  · refine (div_eq_iff hK).mpr ?_
    rw [eZ, eK]
    ring

/-- On the principal open set of `rguard`, `solveRev` is a right inverse of `reverse`. -/
theorem reverse_solveRev {M : Entries K} (hM : M.rguard g ≠ 0) :
    reverse g (solveRev g M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h22, h33⟩, hWn⟩, hWd⟩, hD⟩, hA⟩, -⟩ := hM
  have hD' : M.D1n g = (M.m22 + (1 + g) * M.m32) * M.Wd g - g * M.m32 * M.Wn g := rfl
  have hA' : M.A1n g = M.m22 * M.Wd g + g * M.m21 * M.Wd g - (1 + g) * M.m21 * M.D1n g := rfl
  have hWn' : M.Wn g = g * (1 + g) * M.m21 * M.m32 * M.m33 + g * M.m21 * M.m22 * M.m33 +
      (1 + g) * M.m21 * M.m32 * M.m33 + g * M.m21 * M.m32 - g * M.m21 * M.m33 -
      g * M.m22 * M.m31 + M.m11 * M.m22 * M.m33 + M.m21 * M.m22 * M.m33 - M.m22 * M.m33 := rfl
  have hWd' : M.Wd g = (1 + g) * M.m33 * ((1 + g) * M.m21 * M.m32 - M.m22 * M.m31) := rfl
  have a1 : 1 + g * (M.m21 / M.m22) - (1 + g) * (M.m21 / M.m22) * (M.D1n g / M.Wd g) =
      M.A1n g / (M.m22 * M.Wd g) := by
    rw [hA']
    field_simp
  have a3 : 1 + g * (M.m32 * M.Wn g / M.D1n g) -
      (1 + g) * (M.m32 * M.Wn g / M.D1n g) * (M.Wd g / M.Wn g) = M.m22 * M.Wd g / M.D1n g := by
    field_simp
    rw [hD']
    ring
  have a2 : (1 + g * ((M.m22 * M.m31 - M.m21 * M.m32) * M.Wd g / (M.m33 * M.A1n g)) -
      (1 + g) * ((M.m22 * M.m31 - M.m21 * M.m32) * M.Wd g / (M.m33 * M.A1n g)) *
        (M.m33 * M.Wn g / M.Wd g)) * (M.A1n g / (M.m22 * M.Wd g)) = M.m11 := by
    field_simp
    rw [hA', hD', hWn', hWd']
    ring
  ext
  · simp only [solveRev, reverse]
    rw [a1, a2]
  · simp only [solveRev, reverse]
    rw [a3]
    field_simp
  · simp only [solveRev, reverse]
    rw [a3]
    field_simp
  · simp only [solveRev, reverse]
    rw [a1]
    field_simp
    ring
  · simp only [solveRev, reverse]
    field_simp
  · simp only [solveRev, reverse]
    field_simp

/-- The polynomial `W` with `Wn (reverse q) = (1 + g) d₁ d₂ d₃ α₃ W`. -/
def revW (q : Triple (Label K)) : K :=
  (1 + g) * q.1.2 * q.2.1.2 * q.1.1 * q.2.1.1 + g * q.1.2 * q.1.1 * q.2.2.1 -
    g * q.2.1.2 * q.1.1 * q.2.1.1 - q.2.1.2 * q.2.1.1

/-- On the principal open set of `rguard`, `solveRev` is a left inverse of `reverse`. -/
theorem solveRev_reverse (q : Triple (Label K)) (h : (reverse g q).rguard g ≠ 0) :
    solveRev g (reverse g q) = q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  obtain ⟨W, hW⟩ : ∃ W, W = revW g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  simp only [revW] at hW
  obtain ⟨a1, ha1⟩ : ∃ a, a = 1 + g * t1 - (1 + g) * t1 * d1 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, a = 1 + g * t3 - (1 + g) * t3 * d3 := ⟨_, rfl⟩
  generalize hM : reverse g ((t1, d1), (t2, d2), (t3, d3)) = M at h
  have e21 : M.m21 = t1 * d1 * a3 := by rw [← hM, ha3]; rfl
  have e22 : M.m22 = d1 * a3 := by rw [← hM, ha3]; rfl
  have e31 : M.m31 = d3 * (t1 * d1 * t3 + t2 * d2 * a1) := by rw [← hM, ha1]; rfl
  have e32 : M.m32 = d1 * d3 * t3 := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  have eWn : M.Wn g = (1 + g) * d1 * d2 * d3 * a3 * W := by
    rw [← hM, hW, ha3]
    simp only [Entries.Wn, reverse]
    ring
  have eWd : M.Wd g = (1 + g) * d1 * d2 * d3 ^ 2 * a3 * W := by
    rw [← hM, hW, ha3]
    simp only [Entries.Wd, reverse]
    ring
  have eD : M.D1n g = (1 + g) * d1 ^ 2 * d2 * d3 ^ 2 * a3 * W := by
    rw [Entries.D1n, eWd, eWn, e22, e32, ha3]
    ring
  have eA : M.A1n g = (1 + g) * d1 ^ 2 * d2 * d3 ^ 2 * a3 ^ 2 * W * a1 := by
    rw [Entries.A1n, eWd, eD, e22, e21, ha3, ha1]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h22, h33⟩, hWn⟩, hWd⟩, hD⟩, hA⟩, -⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff h22).mpr ?_
    rw [e21, e22]
    ring
  · refine (div_eq_iff hWd).mpr ?_
    rw [eD, eWd]
    ring
  · refine (div_eq_iff (mul_ne_zero h33 hA)).mpr ?_
    rw [e22, e31, e21, e32, eWd, e33, eA]
    ring
  · refine (div_eq_iff hWd).mpr ?_
    rw [e33, eWn, eWd]
    ring
  · refine (div_eq_iff hD).mpr ?_
    rw [e32, eWn, eD]
    ring
  · refine (div_eq_iff hWn).mpr ?_
    rw [eWd, eWn]
    ring

/-- On its domain the explicit map solves the original local equation. -/
theorem localMap_spec (q : Triple (Label K)) (hq : Domain g q) :
    LocalEquation (block g) q (localMap g q) :=
  (localEquation_iff g q _).mpr (forward_solve g hq)

/-- **Unique output.** For every input in the domain, the original local equation holds exactly
for the explicit output, among all candidate outputs in `X³`. -/
theorem local_iff (q : Triple (Label K)) (hq : Domain g q) (q' : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ q' = localMap g q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward g q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve g hq

/-- **Unique input.** For every output in the inverse domain, the original local equation holds
exactly for the explicit input, among all candidate inputs in `X³`. -/
theorem inverse_local_iff (q' : Triple (Label K)) (hq' : InvDomain g q') (q : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ q = invMap g q' := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [invMap, h]
    exact (solveRev_reverse g q (h ▸ hq')).symm
  · rintro rfl
    exact (reverse_solveRev g hq').symm

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (q : Triple (Label K)) (hq : Domain g q) :
    (block g q.1).det ≠ 0 ∧ (block g q.2.1).det ≠ 0 ∧ (block g q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (q : Triple (Label K)) (hq : Domain g q) :
    (block g (localMap g q).1).det ≠ 0 ∧ (block g (localMap g q).2.1).det ≠ 0 ∧
      (block g (localMap g q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward g (localMap g q) = reverse g q := forward_solve g hq
  rw [← hf] at h
  generalize localMap g q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (q' : Triple (Label K)) (hq' : InvDomain g q') :
    (block g q'.1).det ≠ 0 ∧ (block g q'.2.1).det ≠ 0 ∧ (block g q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (q' : Triple (Label K)) (hq' : InvDomain g q') :
    (block g (invMap g q').1).det ≠ 0 ∧ (block g (invMap g q').2.1).det ≠ 0 ∧
      (block g (invMap g q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse g (invMap g q') = forward g q' := reverse_solveRev g hq'
  rw [← hf] at h
  generalize invMap g q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-! ### The local map in closed form -/

/-- `g + (1 + g) d₂ (d₃ − 1)`: `g` times the third output `d`-coordinate. -/
def polyE (q : Triple (Label K)) : K := g + (1 + g) * q.2.1.2 * (q.2.2.2 - 1)

/-- Denominator of the first output `d`-coordinate. -/
def polyN (q : Triple (Label K)) : K :=
  (1 + g) ^ 2 * q.1.2 * q.2.1.2 * q.2.2.1 * (q.2.2.2 - 1) + g * q.1.2 * q.2.2.1 - g * q.2.1.2

/-- Denominator of the first output `t`-coordinate. -/
def polyM (q : Triple (Label K)) : K :=
  let t1 := q.1.1; let d1 := q.1.2; let t2 := q.2.1.1; let d2 := q.2.1.2; let t3 := q.2.2.1
  (1 + g) ^ 2 * d1 * d2 ^ 2 * t1 * t2 - g * (1 + g) * d1 * d2 * t1 * t2 -
    (1 + g) * d1 * d2 * t1 * t3 + g * d1 * t1 * t3 - g * (1 + g) * d2 ^ 2 * t1 * t2 -
    (1 + g) * d2 ^ 2 * t2 + g ^ 2 * d2 * t1 * t2 + g * d2 * t2 + d2

/-- The local map in closed form. -/
def xmap (q : Triple (Label K)) : Triple (Label K) :=
  let t1 := q.1.1; let d1 := q.1.2; let t2 := q.2.1.1; let d2 := q.2.1.2
  let t3 := q.2.2.1; let d3 := q.2.2.2
  ((-(t1 * polyN g q) / (g * polyM g q),
      -(g * d1 * d2 * (1 + g * t3 - (1 + g) * t3 * d3)) / polyN g q),
    ((t1 * d1 * t3 + t2 * d2 * (1 + g * t1 - (1 + g) * t1 * d1)) * polyE g q / (g * d2),
      g * d2 * d3 / polyE g q),
    (d1 * t3 / d2, polyE g q / g))

/-- On the domain, the local map is the closed form `xmap`. -/
theorem localMap_eq (q : Triple (Label K)) (hq : Domain g q) : localMap g q = xmap g q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  obtain ⟨W, hW⟩ : ∃ W, W = revW g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, a = 1 + g * t3 - (1 + g) * t3 * d3 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = polyE g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = polyN g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  obtain ⟨Mp, hMp⟩ : ∃ N, N = polyM g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  have hW' : W = (1 + g) * d1 * d2 * t1 * t2 + g * d1 * t1 * t3 - g * d2 * t1 * t2 - d2 * t2 := by
    rw [hW]; rfl
  have hE' : E = g + (1 + g) * d2 * (d3 - 1) := by rw [hE]; rfl
  have hN' : N = (1 + g) ^ 2 * d1 * d2 * t3 * (d3 - 1) + g * d1 * t3 - g * d2 := by rw [hN]; rfl
  have hMp' : Mp = (1 + g) ^ 2 * d1 * d2 ^ 2 * t1 * t2 - g * (1 + g) * d1 * d2 * t1 * t2 -
      (1 + g) * d1 * d2 * t1 * t3 + g * d1 * t1 * t3 - g * (1 + g) * d2 ^ 2 * t1 * t2 -
      (1 + g) * d2 ^ 2 * t2 + g ^ 2 * d2 * t1 * t2 + g * d2 * t2 + d2 := by rw [hMp]; rfl
  unfold Domain at hq
  generalize hM : reverse g ((t1, d1), (t2, d2), (t3, d3)) = M at hq
  have e21 : M.m21 = t1 * d1 * a3 := by rw [← hM, ha3]; rfl
  have e22 : M.m22 = d1 * a3 := by rw [← hM, ha3]; rfl
  have e31 : M.m31 = d3 * (t1 * d1 * t3 + t2 * d2 * (1 + g * t1 - (1 + g) * t1 * d1)) := by
    rw [← hM]; rfl
  have e32 : M.m32 = d1 * d3 * t3 := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  have eK : M.Kd g = -(g * d1 * d3 * a3 * W) := by
    rw [← hM, hW', ha3]
    simp only [Entries.Kd, reverse]
    ring
  have eZ : M.Z g = -(d1 * d3 * a3 * E * W) := by
    rw [← hM, hW', ha3, hE']
    simp only [Entries.Z, reverse]
    ring
  have eA3 : M.A3 g = d1 * d3 ^ 2 * a3 * W * N := by
    rw [Entries.A3, eK, eZ, e33, e32, hE', hN']
    ring
  have eA2 : M.A2 g = -(g * d1 * d3 ^ 2 * a3 * W * Mp) := by
    rw [Entries.A2, eK, eZ, e33, e31, hE', hMp']
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at hq
  obtain ⟨⟨⟨⟨⟨⟨-, h33⟩, hK⟩, hZ⟩, hA3⟩, hA2⟩, -⟩ := hq
  rw [eK] at hK
  rw [eZ] at hZ
  rw [eA3] at hA3
  rw [eA2] at hA2
  rw [e33] at h33
  have hg : g ≠ 0 := by intro h; apply hK; rw [h]; ring
  have hd1 : d1 ≠ 0 := by intro h; apply hK; rw [h]; ring
  have hd2 : d2 ≠ 0 := left_ne_zero_of_mul h33
  have hd3 : d3 ≠ 0 := right_ne_zero_of_mul h33
  have hW0 : W ≠ 0 := by intro h; apply hK; rw [h]; ring
  have ha30 : a3 ≠ 0 := by intro h; apply hK; rw [h]; ring
  have hE0 : E ≠ 0 := by intro h; apply hZ; rw [h]; ring
  have hN0 : N ≠ 0 := by intro h; apply hA3; rw [h]; ring
  have hM0 : Mp ≠ 0 := by intro h; apply hA2; rw [h]; ring
  rw [localMap, hM]
  simp only [solve, xmap, Prod.mk.injEq]
  rw [← hE, ← hN, ← hMp, ← ha3]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e21, eA3, e22, eA2]
    field_simp
  · rw [e22, e33, eK, eA3]
    field_simp
  · rw [e31, eZ, e33, eK]
    field_simp
  · rw [e33, eK, eZ]
    field_simp
  · rw [e32, e33]
    field_simp
  · rw [eZ, eK]
    field_simp

/-- On the domain, `g`, the three `d`-coordinates and the denominators `polyE`, `polyN` of the
closed form do not vanish. -/
theorem domain_facts (q : Triple (Label K)) (hq : Domain g q) :
    g ≠ 0 ∧ q.1.2 ≠ 0 ∧ q.2.1.2 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ polyE g q ≠ 0 ∧ polyN g q ≠ 0 := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  obtain ⟨W, hW⟩ : ∃ W, W = revW g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, a = 1 + g * t3 - (1 + g) * t3 * d3 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = polyE g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = polyN g ((t1, d1), (t2, d2), (t3, d3)) := ⟨_, rfl⟩
  have hW' : W = (1 + g) * d1 * d2 * t1 * t2 + g * d1 * t1 * t3 - g * d2 * t1 * t2 - d2 * t2 := by
    rw [hW]; rfl
  have hE' : E = g + (1 + g) * d2 * (d3 - 1) := by rw [hE]; rfl
  have hN' : N = (1 + g) ^ 2 * d1 * d2 * t3 * (d3 - 1) + g * d1 * t3 - g * d2 := by rw [hN]; rfl
  unfold Domain at hq
  generalize hM : reverse g ((t1, d1), (t2, d2), (t3, d3)) = M at hq
  have e32 : M.m32 = d1 * d3 * t3 := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  have eK : M.Kd g = -(g * d1 * d3 * a3 * W) := by
    rw [← hM, hW', ha3]
    simp only [Entries.Kd, reverse]
    ring
  have eZ : M.Z g = -(d1 * d3 * a3 * E * W) := by
    rw [← hM, hW', ha3, hE']
    simp only [Entries.Z, reverse]
    ring
  have eA3 : M.A3 g = d1 * d3 ^ 2 * a3 * W * N := by
    rw [Entries.A3, eK, eZ, e33, e32, hE', hN']
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at hq
  obtain ⟨⟨⟨⟨⟨⟨-, h33⟩, hK⟩, hZ⟩, hA3⟩, -⟩, -⟩ := hq
  rw [eK] at hK
  rw [eZ] at hZ
  rw [eA3] at hA3
  rw [e33] at h33
  refine ⟨?_, ?_, left_ne_zero_of_mul h33, right_ne_zero_of_mul h33, ?_, ?_⟩
  · intro h; apply hK; rw [h]; ring
  · intro h; apply hK; simp only at h; rw [h]; ring
  · rw [← hE]; intro h; apply hZ; rw [h]; ring
  · rw [← hN]; intro h; apply hA3; rw [h]; ring

end IntegrableSystems.Simplex.GaugeClass7.Tri
