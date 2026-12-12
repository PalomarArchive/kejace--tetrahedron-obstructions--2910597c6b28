module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# A surface in the Borel subgroup whose local map is birational

The label variety is `X = K²` with coordinates `(t, d)`, and the shared block is

    A(t, d) = [[1 + t + t d, t d], [0, d]].

Its image is the surface `a d = b d + b + d` in the upper-triangular Borel subgroup `B₂`
(`t = b / d`); the surface is closed under matrix inversion. The determinant of the block is
`(1 + t + t d) d`.

For upper-triangular blocks both triple products `A₁₂(u) A₁₃(v) A₂₃(w)` and
`A₂₃(z) A₁₃(y) A₁₂(x)` are upper-triangular `3 × 3` matrices, which have six entries, and
`dim X³ = 6`. The fibres of each product on `B₂³` are orbits of a 3-torus, and the surface meets
a generic orbit exactly once, for either product. So the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)

has, for generic input `(x, y, z)`, exactly one output, given by the explicit rational map
`localMap`, and for generic output exactly one input, given by `invMap`. The local map is
birational.

Main results, for every field `K`:

* `localEquation_iff`: the local equation says `forward q' = reverse q` (six entries).
* `forward_solve`, `solve_forward`: on the principal open set `guard ≠ 0`, `forward` and
  `solve` are inverse to each other.
* `reverse_solveRev`, `solveRev_reverse`: the same for `reverse` and `solveRev` on
  `rguard ≠ 0`.
* `local_iff`: for every input in `Domain`, a candidate output in `X³` solves the local
  equation if and only if it equals `localMap` of the input.
* `inverse_local_iff`: for every output in `InvDomain`, a candidate input in `X³` solves the
  local equation if and only if it equals `invMap` of the output.
* determinant lemmas: on these domains all six blocks are invertible.

The tetrahedron equation is treated in `Witness.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirSurface

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(t, d)`; the block is `[[1 + t + t d, t d], [0, d]]`. -/
abbrev Label (K : Type*) := K × K

/-- The six entries of an upper-triangular `3 × 3` matrix. -/
@[ext]
structure Entries (K : Type*) where
  /-- Entry `(1,1)`. -/
  m11 : K
  /-- Entry `(1,2)`. -/
  m12 : K
  /-- Entry `(1,3)`. -/
  m13 : K
  /-- Entry `(2,2)`. -/
  m22 : K
  /-- Entry `(2,3)`. -/
  m23 : K
  /-- Entry `(3,3)`. -/
  m33 : K

section Polynomial

variable {R : Type*} [CommRing R]

namespace Entries

/-- A minor-like combination; it is the denominator of the second output label. -/
def K1 (M : Entries R) : R := 2 * M.m12 * M.m23 - M.m13 * M.m22

/-- The numerator of the second output `d`-coordinate. -/
def Q (M : Entries R) : R :=
  M.m11 * M.m22 * M.m33 - M.m12 * M.m22 * M.m33 + M.m12 * M.m23 * M.m33 + M.m12 * M.m23 -
    M.m12 * M.m33 - M.m13 * M.m22 - M.m22 * M.m33

/-- The numerator of the first output `d`-coordinate. -/
def W (M : Entries R) : R := M.m23 * M.Q + M.m33 * (M.m22 - M.m23) * M.K1

/-- The denominator of the second output `t`-coordinate. -/
def V (M : Entries R) : R := M.m12 * M.W + M.m33 * (M.m12 + M.m22) * M.K1

/-- The upper-right `2 × 2` minor, up to sign. -/
def P (M : Entries R) : R := M.m13 * M.m22 - M.m12 * M.m23

/-- The determinant. -/
def det (M : Entries R) : R := M.m11 * M.m22 * M.m33

/-- The polynomial whose nonvanishing defines the domain of `solve`. The last factor is the
determinant. -/
def guard (M : Entries R) : R := M.m22 * M.m33 * M.K1 * M.Q * M.W * M.V * M.det

/-- A combination of minors; denominator of the first input label of `solveRev`. -/
def K2 (M : Entries R) : R := M.m12 * M.m23 + M.m13 * M.m22

/-- The numerator of the third input `d`-coordinate. -/
def Qr (M : Entries R) : R :=
  M.m11 * M.m22 * M.m33 - M.m12 * M.m22 * M.m33 - M.m12 * M.m23 - M.m12 * M.m33 -
    M.m13 * M.m22 * M.m33 - M.m22 * M.m33

/-- The denominator of the first input `d`-coordinate. -/
def Wr (M : Entries R) : R :=
  M.m11 * M.m23 * M.m33 - M.m12 * M.m23 * M.m33 - M.m13 * M.m23 * M.m33 + M.m13 * M.m23 +
    M.m13 * M.m33 - M.m23 * M.m33

/-- The denominator of the first input `t`-coordinate. -/
def Vr (M : Entries R) : R := M.m13 * M.Qr + M.m33 * (M.m13 + 1) * M.K2

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. The last factor is
the determinant. -/
def rguard (M : Entries R) : R := M.m33 * M.K2 * M.Qr * M.Wr * M.Vr * M.det

end Entries

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : Triple (Label R) → Entries R
  | ((t1, d1), (t2, d2), (t3, d3)) =>
    { m11 := (1 + t1 + t1 * d1) * (1 + t2 + t2 * d2)
      m12 := t1 * d1 * (1 + t3 + t3 * d3)
      m13 := t1 * d1 * (t3 * d3) + (1 + t1 + t1 * d1) * (t2 * d2) * d3
      m22 := d1 * (1 + t3 + t3 * d3)
      m23 := d1 * (t3 * d3)
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : Triple (Label R) → Entries R
  | ((t1, d1), (t2, d2), (t3, d3)) =>
    { m11 := (1 + t2 + t2 * d2) * (1 + t1 + t1 * d1)
      m12 := (1 + t2 + t2 * d2) * (t1 * d1)
      m13 := t2 * d2
      m22 := (1 + t3 + t3 * d3) * d1
      m23 := t3 * d3 * d2
      m33 := d3 * d2 }

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (l : Label R) : R := (1 + l.1 + l.1 * l.2) * l.2

theorem det_forward (u v w : Label R) :
    (forward (u, v, w)).det = blockDet u * blockDet v * blockDet w := by
  obtain ⟨t1, d1⟩ := u
  obtain ⟨t2, d2⟩ := v
  obtain ⟨t3, d3⟩ := w
  simp only [forward, Entries.det, blockDet]
  ring

theorem det_reverse (x y z : Label R) :
    (reverse (x, y, z)).det = blockDet x * blockDet y * blockDet z := by
  obtain ⟨t1, d1⟩ := x
  obtain ⟨t2, d2⟩ := y
  obtain ⟨t3, d3⟩ := z
  simp only [reverse, Entries.det, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[1 + t + t d, t d], [0, d]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![1 + l.1 + l.1 * l.2, l.1 * l.2; 0, l.2]

theorem block_det (l : Label K) : (block l).det = blockDet l := by
  simp [block, Matrix.det_fin_two, blockDet]

/-- The explicit rational inverse of `forward`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((M.m12 / M.m22, M.W / (M.m33 * M.K1)), (M.P * M.K1 / M.V, -M.Q / M.K1),
    (-(M.m23 * M.Q) / M.W, -(M.m33 * M.K1) / M.Q))

/-- The explicit rational inverse of `reverse`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  ((M.m12 * M.Wr / M.Vr, M.m33 * M.K2 / M.Wr), (M.m13 * M.Qr / (M.m33 * M.K2),
    M.m33 * M.K2 / M.Qr), (M.m23 / M.m33, M.Qr / M.K2))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve (reverse q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev (forward q')

/-- The domain of the local map: a principal open subset of `X³ = K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse q).guard ≠ 0

/-- The domain of the inverse local map: a principal open subset of `X³ = K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward q').rguard ≠ 0

private theorem forward_product (t1 d1 t2 d2 t3 d3 : K) :
    emb12 (block (t1, d1)) * emb13 (block (t2, d2)) * emb23 (block (t3, d3)) =
      !![(1 + t1 + t1 * d1) * (1 + t2 + t2 * d2), t1 * d1 * (1 + t3 + t3 * d3),
          t1 * d1 * (t3 * d3) + (1 + t1 + t1 * d1) * (t2 * d2) * d3;
        0, d1 * (1 + t3 + t3 * d3), d1 * (t3 * d3);
        0, 0, d2 * d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (t1 d1 t2 d2 t3 d3 : K) :
    emb23 (block (t3, d3)) * emb13 (block (t2, d2)) * emb12 (block (t1, d1)) =
      !![(1 + t2 + t2 * d2) * (1 + t1 + t1 * d1), (1 + t2 + t2 * d2) * (t1 * d1), t2 * d2;
        0, (1 + t3 + t3 * d3) * d1, t3 * d3 * d2;
        0, 0, d3 * d2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The original local equation says that the two triple products have the same six
upper-triangular entries; the entries below the diagonal vanish on both sides. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation block q q' ↔ forward q' = reverse q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  obtain ⟨⟨e1, f1⟩, ⟨e2, f2⟩, ⟨e3, f3⟩⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Entries.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 0 1) h
    · simpa using congrArg (fun M ↦ M 0 2) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 1 2) h
    · simpa using congrArg (fun M ↦ M 2 2) h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

/-- On the principal open set of the guard, `solve` is a right inverse of `forward`. -/
theorem forward_solve {M : Entries K} (hM : M.guard ≠ 0) : forward (solve M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h22, h33⟩, hK⟩, hQ⟩, hW⟩, hV⟩, -⟩ := hM
  have hW' : M.W = M.m23 * M.Q + M.m33 * (M.m22 - M.m23) * M.K1 := rfl
  have hV' : M.V = M.m12 * M.W + M.m33 * (M.m12 + M.m22) * M.K1 := rfl
  -- the three upper-left entries of the output blocks
  have ha1 : 1 + M.m12 / M.m22 + M.m12 / M.m22 * (M.W / (M.m33 * M.K1)) =
      M.V / (M.m22 * M.m33 * M.K1) := by
    rw [hV']
    field_simp
    ring
  have ha3 : 1 + -(M.m23 * M.Q) / M.W + -(M.m23 * M.Q) / M.W * (-(M.m33 * M.K1) / M.Q) =
      M.m33 * M.m22 * M.K1 / M.W := by
    field_simp
    rw [hW']
    ring
  have ha2 : 1 + M.P * M.K1 / M.V + M.P * M.K1 / M.V * (-M.Q / M.K1) =
      M.m11 * M.m22 * M.m33 * M.K1 / M.V := by
    field_simp
    rw [hV', hW']
    simp only [Entries.K1, Entries.Q, Entries.P]
    ring
  ext
  · simp only [solve, forward]
    rw [ha1, ha2]
    field_simp
  · simp only [solve, forward]
    rw [ha3]
    field_simp
  · simp only [solve, forward]
    rw [ha1]
    field_simp
    simp only [Entries.P]
    ring
  · simp only [solve, forward]
    rw [ha3]
    field_simp
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp

/-- On the principal open set of the guard, `solve` is a left inverse of `forward`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (q' : Triple (Label K)) (h : (forward q').guard ≠ 0) :
    solve (forward q') = q' := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q'
  generalize hM : forward ((t1, d1), (t2, d2), (t3, d3)) = M at h
  have e12 : M.m12 = t1 * d1 * (1 + t3 + t3 * d3) := by rw [← hM]; rfl
  have e22 : M.m22 = d1 * (1 + t3 + t3 * d3) := by rw [← hM]; rfl
  have e23 : M.m23 = d1 * (t3 * d3) := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  set a1 := 1 + t1 + t1 * d1
  set a3 := 1 + t3 + t3 * d3
  set G := t2 * d2 * a1 - t1 * d1 * t3
  have eK : M.K1 = -(d1 * d3 * a3 * G) := by
    rw [← hM]
    simp only [Entries.K1, forward, a1, a3, G]
    ring
  have eQ : M.Q = d1 * d2 * d3 * a3 * G := by
    rw [← hM]
    simp only [Entries.Q, forward, a1, a3, G]
    ring
  have eW : M.W = -(d1 ^ 2 * d2 * d3 ^ 2 * a3 * G) := by
    rw [Entries.W, eQ, eK, e23, e33, e22]
    ring
  have eV : M.V = -(d1 ^ 2 * d2 * d3 ^ 2 * a1 * a3 ^ 2 * G) := by
    rw [Entries.V, eW, eK, e12, e33, e22]
    ring
  have eP : M.P = d1 * d2 * d3 * t2 * a1 * a3 := by
    rw [← hM]
    simp only [Entries.P, forward, a1, a3]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h22, h33⟩, hK⟩, hQ⟩, hW⟩, hV⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff h22).mpr ?_
    rw [e12, e22]
    ring
  · refine (div_eq_iff (mul_ne_zero h33 hK)).mpr ?_
    rw [eW, e33, eK]
    ring
  · refine (div_eq_iff hV).mpr ?_
    rw [eP, eK, eV]
    ring
  · refine (div_eq_iff hK).mpr ?_
    rw [eQ, eK]
    ring
  · refine (div_eq_iff hW).mpr ?_
    rw [e23, eQ, eW]
    ring
  · refine (div_eq_iff hQ).mpr ?_
    rw [e33, eK, eQ]
    ring

/-- On the principal open set of `rguard`, `solveRev` is a right inverse of `reverse`. -/
theorem reverse_solveRev {M : Entries K} (hM : M.rguard ≠ 0) : reverse (solveRev M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨h33, hK⟩, hQ⟩, hW⟩, hV⟩, -⟩ := hM
  have hV' : M.Vr = M.m13 * M.Qr + M.m33 * (M.m13 + 1) * M.K2 := rfl
  have ha2 : 1 + M.m13 * M.Qr / (M.m33 * M.K2) +
      M.m13 * M.Qr / (M.m33 * M.K2) * (M.m33 * M.K2 / M.Qr) = M.Vr / (M.m33 * M.K2) := by
    rw [hV']
    field_simp
    ring
  have ha1 : 1 + M.m12 * M.Wr / M.Vr + M.m12 * M.Wr / M.Vr * (M.m33 * M.K2 / M.Wr) =
      M.m11 * M.m33 * M.K2 / M.Vr := by
    field_simp
    rw [hV']
    simp only [Entries.K2, Entries.Qr, Entries.Wr]
    ring
  have ha3 : 1 + M.m23 / M.m33 + M.m23 / M.m33 * (M.Qr / M.K2) =
      M.m22 * M.Wr / (M.m33 * M.K2) := by
    field_simp
    simp only [Entries.K2, Entries.Qr, Entries.Wr]
    ring
  ext
  · simp only [solveRev, reverse]
    rw [ha1, ha2]
    field_simp
  · simp only [solveRev, reverse]
    rw [ha2]
    field_simp
  · simp only [solveRev, reverse]
    field_simp
  · simp only [solveRev, reverse]
    rw [ha3]
    field_simp
  · simp only [solveRev, reverse]
    field_simp
  · simp only [solveRev, reverse]
    field_simp

/-- On the principal open set of `rguard`, `solveRev` is a left inverse of `reverse`. -/
theorem solveRev_reverse (q : Triple (Label K)) (h : (reverse q).rguard ≠ 0) :
    solveRev (reverse q) = q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  generalize hM : reverse ((t1, d1), (t2, d2), (t3, d3)) = M at h
  have e12 : M.m12 = (1 + t2 + t2 * d2) * (t1 * d1) := by rw [← hM]; rfl
  have e13 : M.m13 = t2 * d2 := by rw [← hM]; rfl
  have e23 : M.m23 = t3 * d3 * d2 := by rw [← hM]; rfl
  have e33 : M.m33 = d3 * d2 := by rw [← hM]; rfl
  set a2 := 1 + t2 + t2 * d2
  set a3 := 1 + t3 + t3 * d3
  set G := t1 * t3 * d3 * a2 + t2 * a3
  have eK : M.K2 = d1 * d2 * G := by
    rw [← hM]
    simp only [Entries.K2, reverse, a2, a3, G]
    ring
  have eQ : M.Qr = d1 * d2 * d3 * G := by
    rw [← hM]
    simp only [Entries.Qr, reverse, a2, a3, G]
    ring
  have eW : M.Wr = d2 ^ 2 * d3 * G := by
    rw [← hM]
    simp only [Entries.Wr, reverse, a2, a3, G]
    ring
  have eV : M.Vr = d1 * d2 ^ 2 * d3 * a2 * G := by
    rw [Entries.Vr, eQ, eK, e13, e33]
    simp only [a2]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨h33, hK⟩, hQ⟩, hW⟩, hV⟩, -⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff hV).mpr ?_
    rw [e12, eW, eV]
    ring
  · refine (div_eq_iff hW).mpr ?_
    rw [e33, eK, eW]
    ring
  · refine (div_eq_iff (mul_ne_zero h33 hK)).mpr ?_
    rw [e13, eQ, e33, eK]
    ring
  · refine (div_eq_iff hQ).mpr ?_
    rw [e33, eK, eQ]
    ring
  · refine (div_eq_iff h33).mpr ?_
    rw [e23, e33]
    ring
  · refine (div_eq_iff hK).mpr ?_
    rw [eQ, eK]
    ring

/-- On its domain the explicit map solves the original local equation. -/
theorem localMap_spec (q : Triple (Label K)) (hq : Domain q) :
    LocalEquation block q (localMap q) :=
  (localEquation_iff q _).mpr (forward_solve hq)

/-- Generic local uniqueness of the output, pointwise form: for every input in the domain,
the original local equation holds exactly for the explicit output, among all candidate
outputs in `X³`. -/
theorem local_iff (q : Triple (Label K)) (hq : Domain q) (q' : Triple (Label K)) :
    LocalEquation block q q' ↔ q' = localMap q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve hq

/-- Generic local uniqueness of the input, pointwise form: for every output in the inverse
domain, the original local equation holds exactly for the explicit input, among all candidate
inputs in `X³`. -/
theorem inverse_local_iff (q' : Triple (Label K)) (hq' : InvDomain q') (q : Triple (Label K)) :
    LocalEquation block q q' ↔ q = invMap q' := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [invMap, h]
    exact (solveRev_reverse q (h ▸ hq')).symm
  · rintro rfl
    exact (reverse_solveRev hq').symm

/-- The explicit input solves the original local equation for every output in the inverse
domain. -/
theorem invMap_spec (q' : Triple (Label K)) (hq' : InvDomain q') :
    LocalEquation block (invMap q') q' :=
  (inverse_local_iff q' hq' _).mpr rfl

/-- The two explicit maps are inverse to each other on their domains. -/
theorem invMap_localMap (q : Triple (Label K)) (hq : Domain q) (hq' : InvDomain (localMap q)) :
    invMap (localMap q) = q :=
  ((inverse_local_iff _ hq' q).mp (localMap_spec q hq)).symm

theorem localMap_invMap (q' : Triple (Label K)) (hq' : InvDomain q') (hq : Domain (invMap q')) :
    localMap (invMap q') = q' :=
  ((local_iff _ hq q').mp (invMap_spec q' hq')).symm

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (q : Triple (Label K)) (hq : Domain q) :
    (block q.1).det ≠ 0 ∧ (block q.2.1).det ≠ 0 ∧ (block q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (q : Triple (Label K)) (hq : Domain q) :
    (block (localMap q).1).det ≠ 0 ∧ (block (localMap q).2.1).det ≠ 0 ∧
      (block (localMap q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward (localMap q) = reverse q := forward_solve hq
  rw [← hf] at h
  generalize localMap q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (q' : Triple (Label K)) (hq' : InvDomain q') :
    (block q'.1).det ≠ 0 ∧ (block q'.2.1).det ≠ 0 ∧ (block q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (q' : Triple (Label K)) (hq' : InvDomain q') :
    (block (invMap q').1).det ≠ 0 ∧ (block (invMap q').2.1).det ≠ 0 ∧
      (block (invMap q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse (invMap q') = forward q' := reverse_solveRev hq'
  rw [← hf] at h
  generalize invMap q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

end IntegrableSystems.Simplex.TGL2BirSurface
