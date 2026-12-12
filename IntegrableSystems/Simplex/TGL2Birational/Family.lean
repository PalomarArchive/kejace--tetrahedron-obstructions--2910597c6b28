module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# A hyperplane of `GL₂` whose local map is birational

The label variety is `X = K³` with coordinates `(b, c, d)`, and the shared block is

    A(b, c, d) = [[b + c, b], [c, d]],

the hyperplane `a = b + c` of `2 × 2` matrices. Its determinant is `(b + c) d - b c`.

The map `(u, v, w) ↦ A₁₂(u) A₁₃(v) A₂₃(w)` from `GL₂³` to `GL₃` has three-dimensional torus
fibres

    A₁ ↦ A₁ diag(λ, μ),   A₂ ↦ diag(1/λ, 1) A₂ diag(1, ν),   A₃ ↦ diag(1/μ, 1/ν) A₃,

and the hyperplane meets a generic fibre in exactly one point. So the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)

has, for generic input `(x, y, z)`, exactly one output, given by the explicit rational map
`localMap`. The family is closed under transposition: `A(c, b, d) = A(b, c, d)ᵀ`. Transposing
the local equation exchanges its two sides, so for generic output there is also exactly one
input, given by `invMap`. The local map is birational.

Main results, for every field `K`:

* `localEquation_iff`: the local equation says `forward q' = reverse q` (nine entries).
* `forward_solve`, `solve_forward`: on the principal open set `guard ≠ 0`, `forward` and
  `solve` are inverse to each other.
* `reverse_eq_transpose`: `reverse q` is the transpose of `forward (swapTriple q)`.
* `local_iff`: for every input in `Domain`, a candidate output in `X³` solves the local
  equation if and only if it equals `localMap` of the input.
* `inverse_local_iff`: for every output in `InvDomain`, a candidate input in `X³` solves the
  local equation if and only if it equals `invMap` of the output.
* determinant lemmas: on these domains all six blocks are invertible.

The tetrahedron equation is treated in `Witness.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Birational

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a triple `(b, c, d)`; the upper-left entry of the block is `b + c`. -/
abbrev Label (K : Type*) := K × K × K

/-- The nine entries of a `3 × 3` matrix. -/
@[ext]
structure Entries (K : Type*) where
  /-- Entry `(1,1)`. -/
  m11 : K
  /-- Entry `(1,2)`. -/
  m12 : K
  /-- Entry `(1,3)`. -/
  m13 : K
  /-- Entry `(2,1)`. -/
  m21 : K
  /-- Entry `(2,2)`. -/
  m22 : K
  /-- Entry `(2,3)`. -/
  m23 : K
  /-- Entry `(3,1)`. -/
  m31 : K
  /-- Entry `(3,2)`. -/
  m32 : K
  /-- Entry `(3,3)`. -/
  m33 : K

section Polynomial

variable {R : Type*} [CommRing R]

namespace Entries

/-- The transposed matrix. -/
def tr (M : Entries R) : Entries R :=
  ⟨M.m11, M.m21, M.m31, M.m12, M.m22, M.m32, M.m13, M.m23, M.m33⟩

omit [CommRing R] in
@[simp] theorem tr_tr (M : Entries R) : M.tr.tr = M := rfl

/-- The minor on rows `1, 3` and columns `2, 3`. -/
def N (M : Entries R) : R := M.m12 * M.m33 - M.m13 * M.m32

/-- The lower-right `2 × 2` minor. -/
def Δ (M : Entries R) : R := M.m22 * M.m33 - M.m23 * M.m32

/-- The determinant plus `m31` times a minor. -/
def E (M : Entries R) : R := M.m11 * M.Δ - M.m21 * M.N

/-- The `2 × 2` determinant of rows `1, 2` of the columns `e₁` and `e₂ - e₃`. -/
def G (M : Entries R) : R := M.m11 * (M.m22 - M.m23) - M.m21 * (M.m12 - M.m13)

/-- The upper-right `2 × 2` minor. -/
def P (M : Entries R) : R := M.m12 * M.m23 - M.m13 * M.m22

/-- The difference of the first two entries of the first column. -/
def S (M : Entries R) : R := M.m11 - M.m21

/-- The minor on rows `1, 2` and columns `1, 3`. -/
def T (M : Entries R) : R := M.m11 * M.m23 - M.m13 * M.m21

/-- The common denominator of the first output block. -/
def Q (M : Entries R) : R := M.m31 * M.N * M.G - M.m32 * M.S * M.P

/-- The determinant. -/
def det (M : Entries R) : R :=
  M.m11 * (M.m22 * M.m33 - M.m23 * M.m32) - M.m12 * (M.m21 * M.m33 - M.m23 * M.m31) +
    M.m13 * (M.m21 * M.m32 - M.m22 * M.m31)

/-- The polynomial whose nonvanishing defines the domain of `solve`. The last factor is the
determinant. -/
def guard (M : Entries R) : R := M.m32 * M.S * M.N * M.G * M.Q * M.E * M.det

theorem det_tr (M : Entries R) : M.tr.det = M.det := by
  simp only [det, tr]
  ring

end Entries

/-- Exchange the two off-diagonal coordinates of a label: `A (swap l) = (A l)ᵀ`. -/
def swap (l : Label R) : Label R := (l.2.1, l.1, l.2.2)

/-- Exchange the off-diagonal coordinates of all three labels. -/
def swapTriple (q : Triple (Label R)) : Triple (Label R) := (swap q.1, swap q.2.1, swap q.2.2)

omit [CommRing R] in
@[simp] theorem swapTriple_swapTriple (q : Triple (Label R)) : swapTriple (swapTriple q) = q :=
  rfl

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : Triple (Label R) → Entries R
  | ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) =>
    { m11 := (b1 + c1) * (b2 + c2)
      m12 := b1 * (b3 + c3) + (b1 + c1) * b2 * c3
      m13 := b1 * b3 + (b1 + c1) * b2 * d3
      m21 := c1 * (b2 + c2)
      m22 := d1 * (b3 + c3) + c1 * b2 * c3
      m23 := d1 * b3 + c1 * b2 * d3
      m31 := c2
      m32 := d2 * c3
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : Triple (Label R) → Entries R
  | ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) =>
    { m11 := (b2 + c2) * (b1 + c1)
      m12 := (b2 + c2) * b1
      m13 := b2
      m21 := b3 * c2 * (b1 + c1) + (b3 + c3) * c1
      m22 := b3 * c2 * b1 + (b3 + c3) * d1
      m23 := b3 * d2
      m31 := d3 * c2 * (b1 + c1) + c3 * c1
      m32 := d3 * c2 * b1 + c3 * d1
      m33 := d3 * d2 }

/-- Transposition exchanges the two sides of the local equation. -/
theorem reverse_eq_tr (q : Triple (Label R)) : reverse q = (forward (swapTriple q)).tr := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  ext <;> simp only [reverse, forward, swapTriple, swap, Entries.tr] <;> ring

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (l : Label R) : R := (l.1 + l.2.1) * l.2.2 - l.1 * l.2.1

theorem det_forward (u v w : Label R) :
    (forward (u, v, w)).det = blockDet u * blockDet v * blockDet w := by
  obtain ⟨b1, c1, d1⟩ := u
  obtain ⟨b2, c2, d2⟩ := v
  obtain ⟨b3, c3, d3⟩ := w
  simp only [forward, Entries.det, blockDet]
  ring

theorem det_reverse (x y z : Label R) :
    (reverse (x, y, z)).det = blockDet x * blockDet y * blockDet z := by
  obtain ⟨b1, c1, d1⟩ := x
  obtain ⟨b2, c2, d2⟩ := y
  obtain ⟨b3, c3, d3⟩ := z
  simp only [reverse, Entries.det, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[b + c, b], [c, d]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![l.1 + l.2.1, l.1; l.2.1, l.2.2]

theorem block_det (l : Label K) : (block l).det = blockDet l := by
  simp [block, Matrix.det_fin_two, blockDet]

/-- The family is closed under transposition. -/
theorem block_swap (l : Label K) : block (swap l) = (block l)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, swap, add_comm]

/-- The explicit rational inverse of `forward`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((M.S * M.N * M.G / M.Q, M.m21 * M.N * M.G / M.Q, M.S * M.Δ * M.G / M.Q),
    (-(M.m32 * M.S * M.P) / (M.N * M.G), M.m31, M.m32 * M.S * M.E / M.Q),
    (M.T * M.Q / (M.S * M.G * M.E), M.Q / (M.S * M.E), M.m33 * M.Q / (M.m32 * M.S * M.E)))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve (reverse q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := swapTriple (solve (forward q').tr)

/-- The domain of the local map: a principal open subset of `X³ = K⁹`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse q).guard ≠ 0

/-- The domain of the inverse local map: a principal open subset of `X³ = K⁹`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward q').tr.guard ≠ 0

private theorem forward_product (b1 c1 d1 b2 c2 d2 b3 c3 d3 : K) :
    emb12 (block (b1, c1, d1)) * emb13 (block (b2, c2, d2)) * emb23 (block (b3, c3, d3)) =
      !![(b1 + c1) * (b2 + c2), b1 * (b3 + c3) + (b1 + c1) * b2 * c3,
          b1 * b3 + (b1 + c1) * b2 * d3;
        c1 * (b2 + c2), d1 * (b3 + c3) + c1 * b2 * c3, d1 * b3 + c1 * b2 * d3;
        c2, d2 * c3, d2 * d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (b1 c1 d1 b2 c2 d2 b3 c3 d3 : K) :
    emb23 (block (b3, c3, d3)) * emb13 (block (b2, c2, d2)) * emb12 (block (b1, c1, d1)) =
      !![(b2 + c2) * (b1 + c1), (b2 + c2) * b1, b2;
        b3 * c2 * (b1 + c1) + (b3 + c3) * c1, b3 * c2 * b1 + (b3 + c3) * d1, b3 * d2;
        d3 * c2 * (b1 + c1) + c3 * c1, d3 * c2 * b1 + c3 * d1, d3 * d2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The original local equation says that the two triple products have the same nine
entries. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation block q q' ↔ forward q' = reverse q := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  obtain ⟨⟨e1, f1, g1⟩, ⟨e2, f2, g2⟩, ⟨e3, f3, g3⟩⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Entries.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 0 1) h
    · simpa using congrArg (fun M ↦ M 0 2) h
    · simpa using congrArg (fun M ↦ M 1 0) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 1 2) h
    · simpa using congrArg (fun M ↦ M 2 0) h
    · simpa using congrArg (fun M ↦ M 2 1) h
    · simpa using congrArg (fun M ↦ M 2 2) h
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- On the principal open set of the guard, `solve` is a right inverse of `forward`. -/
theorem forward_solve {M : Entries K} (hM : M.guard ≠ 0) : forward (solve M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h32, hS⟩, hN⟩, hG⟩, hQ⟩, hE⟩, -⟩ := hM
  have hQd : M.Q = M.m31 * M.N * M.G - M.m32 * M.S * M.P := rfl
  have hk : -(M.m32 * M.S * M.P) / (M.N * M.G) + M.m31 = M.Q / (M.N * M.G) := by
    rw [hQd]
    field_simp
    ring
  have hu : M.S * M.N * M.G / M.Q + M.m21 * M.N * M.G / M.Q = M.m11 * M.N * M.G / M.Q := by
    simp only [Entries.S]
    field_simp
    ring
  ext
  · simp only [solve, forward]
    rw [hu, hk]
    field_simp
  · simp only [solve, forward]
    rw [hu]
    field_simp
    simp only [Entries.N, Entries.G, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
    rw [hu]
    field_simp
    simp only [Entries.N, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
    rw [hk]
    field_simp
  · simp only [solve, forward]
    field_simp
    simp only [Entries.N, Entries.G, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
    field_simp
    simp only [Entries.N, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp

/-- On the principal open set of the guard, `solve` is a left inverse of `forward`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (q' : Triple (Label K)) (h : (forward q').guard ≠ 0) :
    solve (forward q') = q' := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q'
  generalize hM : forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) = M at h
  have e11 : M.m11 = (b1 + c1) * (b2 + c2) := by rw [← hM]; rfl
  have e12 : M.m12 = b1 * (b3 + c3) + (b1 + c1) * b2 * c3 := by rw [← hM]; rfl
  have e13 : M.m13 = b1 * b3 + (b1 + c1) * b2 * d3 := by rw [← hM]; rfl
  have e21 : M.m21 = c1 * (b2 + c2) := by rw [← hM]; rfl
  have e22 : M.m22 = d1 * (b3 + c3) + c1 * b2 * c3 := by rw [← hM]; rfl
  have e23 : M.m23 = d1 * b3 + c1 * b2 * d3 := by rw [← hM]; rfl
  have e31 : M.m31 = c2 := by rw [← hM]; rfl
  have e32 : M.m32 = d2 * c3 := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  set δ1 := (b1 + c1) * d1 - b1 * c1
  set δ3 := (b3 + c3) * d3 - b3 * c3
  have eN : M.N = b1 * d2 * δ3 := by
    rw [Entries.N, e12, e33, e13, e32]
    ring
  have eΔ : M.Δ = d1 * d2 * δ3 := by
    rw [Entries.Δ, e22, e33, e23, e32]
    ring
  have eE : M.E = d2 * (b2 + c2) * δ1 * δ3 := by
    rw [Entries.E, eΔ, eN, e11, e21]
    ring
  have eG : M.G = c3 * (b2 + c2) * δ1 := by
    rw [Entries.G, e11, e22, e23, e21, e12, e13]
    ring
  have eP : M.P = -(b2 * δ1 * δ3) := by
    rw [Entries.P, e12, e23, e13, e22]
    ring
  have eS : M.S = b1 * (b2 + c2) := by
    rw [Entries.S, e11, e21]
    ring
  have eT : M.T = b3 * (b2 + c2) * δ1 := by
    rw [Entries.T, e11, e23, e13, e21]
    ring
  have eQ : M.Q = b1 * c3 * d2 * (b2 + c2) ^ 2 * δ1 * δ3 := by
    rw [Entries.Q, eN, eG, eS, eP, e31, e32]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h32, hS⟩, hN⟩, hG⟩, hQ⟩, hE⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, e31, ?_⟩, ?_, ?_, ?_⟩
  · refine (div_eq_iff hQ).mpr ?_
    rw [eS, eN, eG, eQ]
    ring
  · refine (div_eq_iff hQ).mpr ?_
    rw [e21, eN, eG, eQ]
    ring
  · refine (div_eq_iff hQ).mpr ?_
    rw [eS, eΔ, eG, eQ]
    ring
  · refine (div_eq_iff (mul_ne_zero hN hG)).mpr ?_
    rw [e32, eS, eP, eN, eG]
    ring
  · refine (div_eq_iff hQ).mpr ?_
    rw [e32, eS, eE, eQ]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hS hG) hE)).mpr ?_
    rw [eT, eQ, eS, eG, eE]
    ring
  · refine (div_eq_iff (mul_ne_zero hS hE)).mpr ?_
    rw [eQ, eS, eE]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero h32 hS) hE)).mpr ?_
    rw [e33, eQ, e32, eS, eE]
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
  rw [localEquation_iff, reverse_eq_tr]
  constructor
  · intro h
    have h' : (forward q').tr = forward (swapTriple q) := by rw [h, Entries.tr_tr]
    rw [invMap, h', solve_forward _ (h' ▸ hq'), swapTriple_swapTriple]
  · rintro rfl
    rw [invMap, swapTriple_swapTriple, forward_solve hq', Entries.tr_tr]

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
  rw [Entries.det_tr, det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (q' : Triple (Label K)) (hq' : InvDomain q') :
    (block (invMap q').1).det ≠ 0 ∧ (block (invMap q').2.1).det ≠ 0 ∧
      (block (invMap q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse (invMap q') = forward q' := by
    rw [reverse_eq_tr, invMap, swapTriple_swapTriple, forward_solve hq', Entries.tr_tr]
  rw [Entries.det_tr, ← hf] at h
  generalize invMap q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

end IntegrableSystems.Simplex.TGL2Birational
