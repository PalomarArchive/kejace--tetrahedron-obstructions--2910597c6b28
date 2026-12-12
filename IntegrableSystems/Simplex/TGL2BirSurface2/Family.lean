module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# A surface outside every Borel subgroup whose local map is birational

The label variety is `X = K²` with coordinates `(p, q)`, and the shared block is

    A(p, q) = [[p, p - q], [q, 0]].

Its image is the plane `{a = b + c, d = 0}` of `2 × 2` matrices. It is `S' J`, where
`S' = {[[a, b], [0, d]] : a = b - d}` is a plane in the upper-triangular Borel subgroup and
`J = [[0, 1], [1, 0]]`. The surface itself lies in no conjugate of the Borel subgroup
(`Claim.lean`, `not_mem_conj_borel`). The determinant of the block is `-(p - q) q`.

Mechanism. Right multiplication by `J` turns the original local equation into the braid-type
equation `B₁₂(u) B₂₃(v) B₁₂(w) = B₂₃(z) B₁₂(y) B₂₃(x)` in the upper-triangular group `B₃`,
for the triangular parts `B = A J`. Both triple products `A₁₂(u) A₁₃(v) A₂₃(w)` and
`A₂₃(z) A₁₃(y) A₁₂(x)` are `B₃`-matrices times the permutation matrix of `(1 3)`, so they have
the same six possibly nonzero entries (`Corner`), and `dim X³ = 6`. The fibres of each product
on triples of triangular blocks are orbits of a 3-torus, which the plane `S'` meets once. So the
original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)

has, for generic input `(x, y, z)`, exactly one output, given by the explicit rational map
`localMap`, and for generic output exactly one input, given by `invMap`.

Main results, for every field `K`:

* `localEquation_iff`: the local equation says `forward q' = reverse q` (six entries; the other
  three entries vanish on both sides).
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

namespace IntegrableSystems.Simplex.TGL2BirSurface2

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(p, q)`; the block is `[[p, p - q], [q, 0]]`. -/
abbrev Label (K : Type*) := K × K

/-- The six entries `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)` of a `3 × 3` matrix; for both
triple products the entries `(2,3), (3,2), (3,3)` vanish. -/
@[ext]
structure Corner (K : Type*) where
  /-- Entry `(1,1)`. -/
  e11 : K
  /-- Entry `(1,2)`. -/
  e12 : K
  /-- Entry `(1,3)`. -/
  e13 : K
  /-- Entry `(2,1)`. -/
  e21 : K
  /-- Entry `(2,2)`. -/
  e22 : K
  /-- Entry `(3,1)`. -/
  e31 : K

section Polynomial

variable {R : Type*} [CommRing R]

namespace Corner

/-- Denominator of the third output label. -/
def D (M : Corner R) : R := M.e11 - M.e21

/-- Denominator of the second output `p`-coordinate. -/
def E (M : Corner R) : R := M.e21 * (M.e13 - M.e12) + M.e11 * M.e22

/-- Denominator of the first output label. -/
def Hf (M : Corner R) : R := M.e31 * M.E - M.e22 * M.D

/-- A `2 × 2` minor; numerator of the third `p`-coordinate in both directions. -/
def P (M : Corner R) : R := M.e12 * M.e21 - M.e11 * M.e22

/-- Up to sign, the determinant of the product: `det = - e13 e22 e31`. -/
def det (M : Corner R) : R := M.e13 * M.e22 * M.e31

/-- The polynomial whose nonvanishing defines the domain of `solve`. The last factor is the
determinant. -/
def guard (M : Corner R) : R := M.e21 * M.D * M.E * M.Hf * M.det

/-- Denominator of the second input `p`-coordinate. -/
def H (M : Corner R) : R := M.e12 * M.e21 - M.e11 * M.e22 - M.e12 * M.e31

/-- Denominator of the first input label. -/
def L (M : Corner R) : R := M.e13 * M.H - M.e22 * (M.e12 - M.e11)

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. The last factor is
the determinant. -/
def rguard (M : Corner R) : R := M.e12 * (M.e12 - M.e11) * M.H * M.L * M.det

end Corner

/-- The corner entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : Triple (Label R) → Corner R
  | ((p1, q1), (p2, q2), (p3, q3)) =>
    { e11 := p1 * p2
      e12 := p1 * p2 * q3 + p1 * p3 - p1 * q2 * q3 - p3 * q1
      e13 := (p1 - q1) * (p3 - q3)
      e21 := p2 * q1
      e22 := q1 * q3 * (p2 - q2)
      e31 := q2 }

/-- The corner entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : Triple (Label R) → Corner R
  | ((p1, q1), (p2, q2), (p3, q3)) =>
    { e11 := p1 * p2
      e12 := p2 * (p1 - q1)
      e13 := p2 - q2
      e21 := p1 * p3 * q2 - p1 * q2 * q3 + p3 * q1
      e22 := q2 * (p1 - q1) * (p3 - q3)
      e31 := q1 * q3 }

/-- Minus the determinant of a block, as a polynomial in its label. -/
def blockDet (l : Label R) : R := (l.1 - l.2) * l.2

theorem det_forward (u v w : Label R) :
    (forward (u, v, w)).det = blockDet u * blockDet v * blockDet w := by
  obtain ⟨p1, q1⟩ := u
  obtain ⟨p2, q2⟩ := v
  obtain ⟨p3, q3⟩ := w
  simp only [forward, Corner.det, blockDet]
  ring

theorem det_reverse (x y z : Label R) :
    (reverse (x, y, z)).det = blockDet x * blockDet y * blockDet z := by
  obtain ⟨p1, q1⟩ := x
  obtain ⟨p2, q2⟩ := y
  obtain ⟨p3, q3⟩ := z
  simp only [reverse, Corner.det, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[p, p - q], [q, 0]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![l.1, l.1 - l.2; l.2, 0]

theorem block_det (l : Label K) : (block l).det = -blockDet l := by
  simp [block, Matrix.det_fin_two, blockDet]

theorem block_det_ne_zero_iff (l : Label K) : (block l).det ≠ 0 ↔ blockDet l ≠ 0 := by
  rw [block_det, neg_ne_zero]

/-- The explicit rational inverse of `forward`. -/
def solve (M : Corner K) : Triple (Label K) :=
  ((M.e11 * M.E / M.Hf, M.e21 * M.E / M.Hf), (M.Hf / M.E, M.e31),
    (M.P * M.Hf / (M.D * M.e21 * M.E), -M.Hf / (M.D * M.e21)))

/-- The explicit rational inverse of `reverse`. -/
def solveRev (M : Corner K) : Triple (Label K) :=
  ((M.e11 * M.H / M.L, -((M.e12 - M.e11) * M.H) / M.L),
    (M.L / M.H, -(M.e22 * (M.e12 - M.e11)) / M.H),
    (-(M.P * M.L) / (M.e12 * (M.e12 - M.e11) * M.H),
      -(M.e31 * M.L) / ((M.e12 - M.e11) * M.H)))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve (reverse q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev (forward q')

/-- The domain of the local map: a principal open subset of `X³ = K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse q).guard ≠ 0

/-- The domain of the inverse local map: a principal open subset of `X³ = K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward q').rguard ≠ 0

private theorem forward_product (p1 q1 p2 q2 p3 q3 : K) :
    emb12 (block (p1, q1)) * emb13 (block (p2, q2)) * emb23 (block (p3, q3)) =
      !![p1 * p2, p1 * p2 * q3 + p1 * p3 - p1 * q2 * q3 - p3 * q1, (p1 - q1) * (p3 - q3);
        p2 * q1, q1 * q3 * (p2 - q2), 0;
        q2, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem reverse_product (p1 q1 p2 q2 p3 q3 : K) :
    emb23 (block (p3, q3)) * emb13 (block (p2, q2)) * emb12 (block (p1, q1)) =
      !![p1 * p2, p2 * (p1 - q1), p2 - q2;
        p1 * p3 * q2 - p1 * q2 * q3 + p3 * q1, q2 * (p1 - q1) * (p3 - q3), 0;
        q1 * q3, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The original local equation says that the two triple products have the same six corner
entries; the entries `(2,3), (3,2), (3,3)` vanish on both sides. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation block q q' ↔ forward q' = reverse q := by
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩⟩ := q
  obtain ⟨⟨e1, f1⟩, ⟨e2, f2⟩, ⟨e3, f3⟩⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Corner.mk.injEq]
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
    rw [h2, h3, h4, h5, h1, h6]

/-- On the principal open set of the guard, `solve` is a right inverse of `forward`. -/
theorem forward_solve {M : Corner K} (hM : M.guard ≠ 0) : forward (solve M) = M := by
  simp only [Corner.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨h21, hD⟩, hE⟩, hH⟩, -⟩ := hM
  ext <;> simp only [solve, forward] <;> field_simp <;>
    (try simp only [Corner.P, Corner.Hf, Corner.E, Corner.D]) <;> ring

/-- On the principal open set of the guard, `solve` is a left inverse of `forward`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (q' : Triple (Label K)) (h : (forward q').guard ≠ 0) :
    solve (forward q') = q' := by
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩⟩ := q'
  generalize hM : forward ((p1, q1), (p2, q2), (p3, q3)) = M at h
  have e11 : M.e11 = p1 * p2 := by rw [← hM]; rfl
  have e21 : M.e21 = p2 * q1 := by rw [← hM]; rfl
  have e31 : M.e31 = q2 := by rw [← hM]; rfl
  have eD : M.D = p2 * (p1 - q1) := by
    rw [← hM]
    simp only [Corner.D, forward]
    ring
  have eE : M.E = -(p2 * q1 * q3 * (p1 - q1)) := by
    rw [← hM]
    simp only [Corner.E, forward]
    ring
  have eH : M.Hf = -(p2 ^ 2 * q1 * q3 * (p1 - q1)) := by
    rw [← hM]
    simp only [Corner.Hf, Corner.E, Corner.D, forward]
    ring
  have eP : M.P = p2 * p3 * q1 * (p1 - q1) := by
    rw [← hM]
    simp only [Corner.P, forward]
    ring
  simp only [Corner.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨h21, hD⟩, hE⟩, hH⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff hH).mpr ?_
    rw [e11, eE, eH]
    ring
  · refine (div_eq_iff hH).mpr ?_
    rw [e21, eE, eH]
    ring
  · refine (div_eq_iff hE).mpr ?_
    rw [eH, eE]
    ring
  · exact e31
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hD h21) hE)).mpr ?_
    rw [eP, eH, eD, e21, eE]
    ring
  · refine (div_eq_iff (mul_ne_zero hD h21)).mpr ?_
    rw [eH, eD, e21]
    ring

/-- On the principal open set of `rguard`, `solveRev` is a right inverse of `reverse`. -/
theorem reverse_solveRev {M : Corner K} (hM : M.rguard ≠ 0) : reverse (solveRev M) = M := by
  simp only [Corner.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨h12, hB⟩, hH⟩, hL⟩, -⟩ := hM
  have hB' : M.e12 - M.e11 ≠ 0 := hB
  ext <;> simp only [solveRev, reverse] <;> field_simp <;>
    (try simp only [Corner.P, Corner.L, Corner.H]) <;> ring

/-- On the principal open set of `rguard`, `solveRev` is a left inverse of `reverse`. -/
theorem solveRev_reverse (q : Triple (Label K)) (h : (reverse q).rguard ≠ 0) :
    solveRev (reverse q) = q := by
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩⟩ := q
  generalize hM : reverse ((p1, q1), (p2, q2), (p3, q3)) = M at h
  have e11 : M.e11 = p1 * p2 := by rw [← hM]; rfl
  have e12 : M.e12 = p2 * (p1 - q1) := by rw [← hM]; rfl
  have e22 : M.e22 = q2 * (p1 - q1) * (p3 - q3) := by rw [← hM]; rfl
  have e31 : M.e31 = q1 * q3 := by rw [← hM]; rfl
  have eB : M.e12 - M.e11 = -(p2 * q1) := by
    rw [e12, e11]
    ring
  have eH : M.H = p2 * q1 * (p1 - q1) * (p3 - q3) := by
    rw [← hM]
    simp only [Corner.H, reverse]
    ring
  have eL : M.L = p2 ^ 2 * q1 * (p1 - q1) * (p3 - q3) := by
    rw [← hM]
    simp only [Corner.L, Corner.H, reverse]
    ring
  have eP : M.P = p2 * p3 * q1 * (p1 - q1) := by
    rw [← hM]
    simp only [Corner.P, reverse]
    ring
  simp only [Corner.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨h12, hB⟩, hH⟩, hL⟩, -⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff hL).mpr ?_
    rw [e11, eH, eL]
    ring
  · refine (div_eq_iff hL).mpr ?_
    rw [eB, eH, eL]
    ring
  · refine (div_eq_iff hH).mpr ?_
    rw [eL, eH]
    ring
  · refine (div_eq_iff hH).mpr ?_
    rw [e22, eB, eH]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero h12 hB) hH)).mpr ?_
    rw [eB, eP, eL, e12, eH]
    ring
  · refine (div_eq_iff (mul_ne_zero hB hH)).mpr ?_
    rw [e31, eL, eB, eH]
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
  simp only [block_det_ne_zero_iff]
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
  simp only [block_det_ne_zero_iff]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (q' : Triple (Label K)) (hq' : InvDomain q') :
    (block q'.1).det ≠ 0 ∧ (block q'.2.1).det ≠ 0 ∧ (block q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [det_forward] at h
  simp only [block_det_ne_zero_iff]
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
  simp only [block_det_ne_zero_iff]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

end IntegrableSystems.Simplex.TGL2BirSurface2
