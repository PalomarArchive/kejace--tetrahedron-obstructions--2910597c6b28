module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# A three-parameter family of full 2×2 blocks with generically unique local solutions

The family of `TriangularSlice.lean` is the lower-left-zero part of a hypersurface of `GL₂`.
Here the label variety is `X = K³` and

    A_γ(a, c, d) = [[a, γ (1 - a)], [c, d]],

all `2 × 2` matrices with one affine-linear relation `a + b / γ = 1` between the entries of the
first row. Nothing is triangular. The map `(u, v, w) ↦ A₁₂(u) A₁₃(v) A₂₃(w)` from `GL₂³` to
`GL₃` has three-dimensional torus fibres

    A₁ ↦ A₁ diag(λ, μ),   A₂ ↦ diag(1/λ, 1) A₂ diag(1, ν),   A₃ ↦ diag(1/μ, 1/ν) A₃,

and `X³` meets a generic fibre in exactly one point. So for generic input the original local
equation has exactly one solution, with an explicit rational formula `solve γ` in the nine
entries of the right-hand side.

Main results, for every field `K` and every `γ`:

* `localEquation_iff`: the local equation says `forward γ q' = reverse γ q` (nine entries).
* `forward_solve`, `solve_forward`: on the principal open set `guard γ ≠ 0` the maps `forward γ`
  and `solve γ` are inverse to each other.
* `local_iff`: for every input in `Domain γ`, a candidate output in `X³` (any nine scalars)
  solves the original local equation if and only if it equals `localMap γ` of the input.
* `det_ne_zero_of_domain`, `localMap_det_ne_zero`: all six blocks are invertible there.

The tetrahedron equation for `γ = -1` is treated in `HypersurfaceWitness.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic.Hypersurface

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a triple `(a, c, d)`; the upper-right entry is `γ (1 - a)`. -/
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

/-- The lower-right `2 × 2` minor. -/
def Δ (M : Entries R) : R := M.m22 * M.m33 - M.m23 * M.m32

/-- The minor on rows `1, 3` and columns `2, 3`. -/
def N (M : Entries R) : R := M.m12 * M.m33 - M.m13 * M.m32

/-- The upper-right `2 × 2` minor, with sign. -/
def P (M : Entries R) : R := M.m13 * M.m22 - M.m12 * M.m23

/-- The determinant plus `m31 * P`. -/
def E (M : Entries R) : R := M.m11 * M.Δ - M.m21 * M.N

/-- Numerator of the upper-left entry of the third output block. -/
def G (M : Entries R) : R := M.m22 * M.E - M.m21 * M.m32 * M.P

/-- Numerator of the lower-right entry of the first output block. -/
def F1 (γ : R) (M : Entries R) : R := γ * M.G + (M.m23 * M.E - M.m21 * M.m33 * M.P)

/-- Numerator of the upper-left entry of the first output block. -/
def F2 (γ : R) (M : Entries R) : R := γ ^ 2 * M.E * M.Δ - M.F1 γ * M.N

/-- Numerator of the lower-right entry of the second output block. -/
def F3 (γ : R) (M : Entries R) : R := M.F2 γ - γ ^ 2 * M.E * M.Δ * M.m11

/-- The polynomial whose nonvanishing defines the domain of `solve`. The last factor is the
determinant of the matrix. -/
def guard (γ : R) (M : Entries R) : R :=
  γ * M.m11 * M.Δ * M.P * M.E * M.F1 γ * M.F2 γ * M.F3 γ * (M.E - M.m31 * M.P)

end Entries

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward (γ : R) : Triple (Label R) → Entries R
  | ((a1, c1, d1), (a2, c2, d2), (a3, c3, d3)) =>
    { m11 := a1 * a2
      m12 := γ * (1 - a1) * a3 + a1 * (γ * (1 - a2)) * c3
      m13 := γ * (1 - a1) * (γ * (1 - a3)) + a1 * (γ * (1 - a2)) * d3
      m21 := c1 * a2
      m22 := d1 * a3 + c1 * (γ * (1 - a2)) * c3
      m23 := d1 * (γ * (1 - a3)) + c1 * (γ * (1 - a2)) * d3
      m31 := c2
      m32 := d2 * c3
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse (γ : R) : Triple (Label R) → Entries R
  | ((ax, cx, dx), (ay, cy, dy), (az, cz, dz)) =>
    { m11 := ay * ax
      m12 := ay * (γ * (1 - ax))
      m13 := γ * (1 - ay)
      m21 := az * cx + γ * (1 - az) * (cy * ax)
      m22 := az * dx + γ * (1 - az) * (cy * (γ * (1 - ax)))
      m23 := γ * (1 - az) * dy
      m31 := cz * cx + dz * (cy * ax)
      m32 := cz * dx + dz * (cy * (γ * (1 - ax)))
      m33 := dz * dy }

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[a, γ (1 - a)], [c, d]]`. -/
def block (γ : K) (p : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![p.1, γ * (1 - p.1); p.2.1, p.2.2]

theorem block_det (γ : K) (p : Label K) :
    (block γ p).det = p.1 * p.2.2 - γ * (1 - p.1) * p.2.1 := by
  simp [block, Matrix.det_fin_two]

/-- The explicit rational inverse of `forward γ`. -/
def solve (γ : K) (M : Entries K) : Triple (Label K) :=
  ((M.F2 γ / (γ ^ 2 * M.E * M.Δ), M.F2 γ * M.m21 / (γ ^ 2 * M.E * M.Δ * M.m11),
      M.F1 γ / (γ * M.E)),
    (γ ^ 2 * M.E * M.Δ * M.m11 / M.F2 γ, M.m31, M.F3 γ / (γ * M.Δ * M.m11 * M.P)),
    (γ * M.G / M.F1 γ, γ * M.Δ * M.m11 * M.P * M.m32 / M.F3 γ,
      γ * M.Δ * M.m11 * M.P * M.m33 / M.F3 γ))

/-- The explicit rational solution of the local equation. -/
def localMap (γ : K) (q : Triple (Label K)) : Triple (Label K) := solve γ (reverse γ q)

/-- The domain of the local map: a principal open subset of `X³ = K⁹`. -/
def Domain (γ : K) (q : Triple (Label K)) : Prop := (reverse γ q).guard γ ≠ 0

private theorem forward_product (γ a1 c1 d1 a2 c2 d2 a3 c3 d3 : K) :
    emb12 (block γ (a1, c1, d1)) * emb13 (block γ (a2, c2, d2)) *
        emb23 (block γ (a3, c3, d3)) =
      !![a1 * a2, γ * (1 - a1) * a3 + a1 * (γ * (1 - a2)) * c3,
          γ * (1 - a1) * (γ * (1 - a3)) + a1 * (γ * (1 - a2)) * d3;
        c1 * a2, d1 * a3 + c1 * (γ * (1 - a2)) * c3,
          d1 * (γ * (1 - a3)) + c1 * (γ * (1 - a2)) * d3;
        c2, d2 * c3, d2 * d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (γ ax cx dx ay cy dy az cz dz : K) :
    emb23 (block γ (az, cz, dz)) * emb13 (block γ (ay, cy, dy)) *
        emb12 (block γ (ax, cx, dx)) =
      !![ay * ax, ay * (γ * (1 - ax)), γ * (1 - ay);
        az * cx + γ * (1 - az) * (cy * ax),
          az * dx + γ * (1 - az) * (cy * (γ * (1 - ax))), γ * (1 - az) * dy;
        cz * cx + dz * (cy * ax), cz * dx + dz * (cy * (γ * (1 - ax))), dz * dy] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The original local equation says that the two triple products have the same nine
entries. -/
theorem localEquation_iff (γ : K) (q q' : Triple (Label K)) :
    LocalEquation (block γ) q q' ↔ forward γ q' = reverse γ q := by
  obtain ⟨⟨ax, cx, dx⟩, ⟨ay, cy, dy⟩, ⟨az, cz, dz⟩⟩ := q
  obtain ⟨⟨a1, c1, d1⟩, ⟨a2, c2, d2⟩, ⟨a3, c3, d3⟩⟩ := q'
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

/-- On the principal open set of the guard, `solve γ` is a right inverse of `forward γ`. -/
theorem forward_solve {γ : K} {M : Entries K} (hM : M.guard γ ≠ 0) :
    forward γ (solve γ M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hγ, h11⟩, hΔ⟩, hP⟩, hE⟩, hF1⟩, hF2⟩, hF3⟩, -⟩ := hM
  have hb1 : γ * (1 - M.F2 γ / (γ ^ 2 * M.E * M.Δ)) = M.F1 γ * M.N / (γ * M.E * M.Δ) := by
    rw [Entries.F2]
    field_simp
    ring
  have hb2 : γ * (1 - γ ^ 2 * M.E * M.Δ * M.m11 / M.F2 γ) = γ * M.F3 γ / M.F2 γ := by
    rw [Entries.F3]
    field_simp
  have hb3 : γ * (1 - γ * M.G / M.F1 γ) =
      γ * (M.m23 * M.E - M.m21 * M.m33 * M.P) / M.F1 γ := by
    have he : M.m23 * M.E - M.m21 * M.m33 * M.P = M.F1 γ - γ * M.G := by
      rw [Entries.F1]
      ring
    rw [he]
    field_simp
  ext
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    rw [hb1, hb2]
    field_simp
    simp only [Entries.G, Entries.E, Entries.Δ, Entries.N, Entries.P]
    ring
  · simp only [solve, forward]
    rw [hb1, hb2, hb3]
    field_simp
    simp only [Entries.E, Entries.Δ, Entries.N, Entries.P]
    ring
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    rw [hb2]
    field_simp
    simp only [Entries.G]
    ring
  · simp only [solve, forward]
    rw [hb2, hb3]
    field_simp
    ring
  · simp only [solve, forward]
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp

/-- On the principal open set of the guard, `solve γ` is a left inverse of `forward γ`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward {γ : K} (q' : Triple (Label K)) (h : (forward γ q').guard γ ≠ 0) :
    solve γ (forward γ q') = q' := by
  obtain ⟨⟨a1, c1, d1⟩, ⟨a2, c2, d2⟩, ⟨a3, c3, d3⟩⟩ := q'
  generalize hM : forward γ ((a1, c1, d1), (a2, c2, d2), (a3, c3, d3)) = M at h
  have e11 : M.m11 = a1 * a2 := by rw [← hM]; rfl
  have e12 : M.m12 = γ * (1 - a1) * a3 + a1 * (γ * (1 - a2)) * c3 := by rw [← hM]; rfl
  have e13 : M.m13 = γ * (1 - a1) * (γ * (1 - a3)) + a1 * (γ * (1 - a2)) * d3 := by
    rw [← hM]; rfl
  have e21 : M.m21 = c1 * a2 := by rw [← hM]; rfl
  have e22 : M.m22 = d1 * a3 + c1 * (γ * (1 - a2)) * c3 := by rw [← hM]; rfl
  have e23 : M.m23 = d1 * (γ * (1 - a3)) + c1 * (γ * (1 - a2)) * d3 := by rw [← hM]; rfl
  have e31 : M.m31 = c2 := by rw [← hM]; rfl
  have e32 : M.m32 = d2 * c3 := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  have eΔ : M.Δ = d1 * d2 * (a3 * d3 - γ * (1 - a3) * c3) := by
    rw [Entries.Δ, e22, e33, e23, e32]
    ring
  have eN : M.N = γ * (1 - a1) * d2 * (a3 * d3 - γ * (1 - a3) * c3) := by
    rw [Entries.N, e12, e33, e13, e32]
    ring
  have eP : M.P = γ * (1 - a2) * (a1 * d1 - γ * (1 - a1) * c1) *
      (a3 * d3 - γ * (1 - a3) * c3) := by
    rw [Entries.P, e13, e22, e12, e23]
    ring
  have eE : M.E = a2 * d2 * (a1 * d1 - γ * (1 - a1) * c1) *
      (a3 * d3 - γ * (1 - a3) * c3) := by
    rw [Entries.E, eΔ, eN, e11, e21]
    ring
  have eG : M.G = d1 * a3 * M.E := by
    rw [Entries.G, eP, eE, e22, e21, e32]
    ring
  have eF1 : M.F1 γ = γ * d1 * M.E := by
    rw [Entries.F1, eG, eP, eE, e23, e21, e33]
    ring
  have eF2 : M.F2 γ = γ ^ 2 * M.E * M.Δ * a1 := by
    rw [Entries.F2, eF1, eN, eΔ]
    ring
  have eF3 : M.F3 γ = γ ^ 2 * M.E * M.Δ * a1 * (1 - a2) := by
    rw [Entries.F3, eF2, e11]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hγ, h11⟩, hΔ⟩, hP⟩, hE⟩, hF1⟩, hF2⟩, hF3⟩, -⟩ := h
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, e31, ?_⟩, ?_, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hγ2 hE) hΔ)).mpr ?_
    rw [eF2]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hγ2 hE) hΔ) h11)).mpr ?_
    rw [eF2, e21, e11]
    ring
  · refine (div_eq_iff (mul_ne_zero hγ hE)).mpr ?_
    rw [eF1]
    ring
  · refine (div_eq_iff hF2).mpr ?_
    rw [eF2, e11]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hγ hΔ) h11) hP)).mpr ?_
    rw [eF3, e11, eP, eE]
    ring
  · refine (div_eq_iff hF1).mpr ?_
    rw [eG, eF1]
    ring
  · refine (div_eq_iff hF3).mpr ?_
    rw [eF3, e11, eP, e32, eE]
    ring
  · refine (div_eq_iff hF3).mpr ?_
    rw [eF3, e11, eP, e33, eE]
    ring

/-- On its domain the explicit map solves the original local equation. -/
theorem localMap_spec (γ : K) (q : Triple (Label K)) (hq : Domain γ q) :
    LocalEquation (block γ) q (localMap γ q) :=
  (localEquation_iff γ q _).mpr (forward_solve hq)

/-- Generic local uniqueness, pointwise form: for every input in the domain, the original
local equation holds exactly for the explicit output, among all candidate outputs in `X³`. -/
theorem local_iff (γ : K) (q : Triple (Label K)) (hq : Domain γ q) (q' : Triple (Label K)) :
    LocalEquation (block γ) q q' ↔ q' = localMap γ q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve hq

/-- The last factor of the guard is the product of the three determinants (inputs). -/
theorem reverse_det (γ : K) (x y z : Label K) :
    (reverse γ (x, y, z)).E - (reverse γ (x, y, z)).m31 * (reverse γ (x, y, z)).P =
      (block γ z).det * (block γ y).det * (block γ x).det := by
  obtain ⟨ax, cx, dx⟩ := x
  obtain ⟨ay, cy, dy⟩ := y
  obtain ⟨az, cz, dz⟩ := z
  simp only [Entries.E, Entries.Δ, Entries.N, Entries.P, reverse, block_det]
  ring

/-- The last factor of the guard is the product of the three determinants (outputs). -/
theorem forward_det (γ : K) (u v w : Label K) :
    (forward γ (u, v, w)).E - (forward γ (u, v, w)).m31 * (forward γ (u, v, w)).P =
      (block γ u).det * (block γ v).det * (block γ w).det := by
  obtain ⟨a1, c1, d1⟩ := u
  obtain ⟨a2, c2, d2⟩ := v
  obtain ⟨a3, c3, d3⟩ := w
  simp only [Entries.E, Entries.Δ, Entries.N, Entries.P, forward, block_det]
  ring

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (γ : K) (q : Triple (Label K)) (hq : Domain γ q) :
    (block γ q.1).det ≠ 0 ∧ (block γ q.2.1).det ≠ 0 ∧ (block γ q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [reverse_det] at h
  exact ⟨right_ne_zero_of_mul h, right_ne_zero_of_mul (left_ne_zero_of_mul h),
    left_ne_zero_of_mul (left_ne_zero_of_mul h)⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (γ : K) (q : Triple (Label K)) (hq : Domain γ q) :
    (block γ (localMap γ q).1).det ≠ 0 ∧ (block γ (localMap γ q).2.1).det ≠ 0 ∧
      (block γ (localMap γ q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward γ (localMap γ q) = reverse γ q := forward_solve hq
  rw [← hf] at h
  generalize localMap γ q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [forward_det] at h
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

end IntegrableSystems.Simplex.TGL2Algebraic.Hypersurface
