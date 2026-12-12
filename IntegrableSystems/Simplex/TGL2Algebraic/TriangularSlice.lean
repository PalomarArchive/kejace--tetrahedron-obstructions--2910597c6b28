module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# A two-parameter triangular family with generically unique local solutions (T-GL2-ALG)

Question: conjecture T-GL2-ALG in `atlas/data/conjectures.json`. Does generic uniqueness of the
solution of the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)

force the tetrahedron equation for an algebraic family `A : X ⇢ GL₂`?

This file treats the affine-linear family on the plane `X = K²`,

    A_γ(a, d) = [[a, γ (1 - a)], [0, d]],

over an arbitrary field `K`, with a parameter `γ`. The embeddings are the literal ones of
`LaxEmbeddingBridge.LocalEquation`. The product `A₁₂ A₁₃ A₂₃` of three upper-triangular blocks
is constant on the orbits of a three-dimensional torus, and the condition "the first row is
`(a, γ (1 - a))`" selects one point of a generic orbit. So the local equation has exactly one
solution for generic input, and the solution is an explicit rational map `localMap γ`.

Main results, for every field `K`:

* `localEquation_iff`: the local equation is six scalar equations.
* `localMap_spec`: on `Domain γ` the map `localMap γ` solves the local equation.
* `local_iff`: for `γ ≠ 0` and every input in `Domain γ`, a candidate output in `X³`
  (any six scalars, invertible or not) solves the local equation if and only if it equals
  `localMap γ` of the input.
* `Domain` is the nonvanishing set of one explicit polynomial `guard γ` in the six input
  coordinates; on it all input and output blocks are invertible (`det_ne_zero_of_domain`,
  `localMap_det_ne_zero`).

The tetrahedron equation is not treated here. `TriangularWitness.lean` shows that it fails for
`γ = -1` at a rational state; `TriangularGeneric.lean` states local uniqueness and the failure
for generic points. For `γ = 1` (first row `(a, 1 - a)`) the third output block always has
lower-right entry `1`, the local map is not dominant, and the tetrahedron equation holds in
exact computer-algebra checks (`scripts/cas/tgl2_algebraic/`); that case is not proved here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(a, d)`: the diagonal of the block. -/
abbrev Label (K : Type*) := K × K

section Guard

variable {R : Type*} [CommRing R]

/-- `a_z d_x + (1 - a_z) d_y`: the lower-right entry of the first output block. -/
def g1 (dx dy az : R) : R := az * dx + (1 - az) * dy

/-- Numerator of the upper-left entry of the first output block. -/
def g2 (ax dx ay dy az : R) : R := az * dx - ay * (1 - ax) * g1 dx dy az

/-- Numerator of `a_u - a_x a_y`. -/
def g3 (ax dx ay dy az : R) : R := g2 ax dx ay dy az - ax * ay * (az * dx)

/-- Numerator of the lower-right entry of the third output block. -/
def g4 (γ ax dx ay dy az : R) : R :=
  γ * g3 ax dx ay dy az + (1 - γ) * (1 - ay) * (az * dx)

/-- The polynomial whose nonvanishing defines the domain of the local map. -/
def guard (γ ax dx ay dy az dz : R) : R :=
  ax * dx * ay * dy * az * dz * g1 dx dy az * g2 ax dx ay dy az * g3 ax dx ay dy az *
    g4 γ ax dx ay dy az

end Guard

variable {K : Type*} [Field K]

/-- The upper-triangular block `[[a, γ (1 - a)], [0, d]]`. -/
def block (γ : K) (p : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![p.1, γ * (1 - p.1); 0, p.2]

/-- The block is invertible exactly when `a d ≠ 0`. -/
theorem block_det (γ : K) (p : Label K) : (block γ p).det = p.1 * p.2 := by
  simp [block, Matrix.det_fin_two]

/-- The explicit rational solution of the local equation. -/
def localMap (γ : K) (q : Triple (Label K)) : Triple (Label K) :=
  let ax := q.1.1
  let dx := q.1.2
  let ay := q.2.1.1
  let dy := q.2.1.2
  let az := q.2.2.1
  let dz := q.2.2.2
  ((g2 ax dx ay dy az / (az * dx), g1 dx dy az),
    (ax * ay * (az * dx) / g2 ax dx ay dy az,
      dy * dz * g3 ax dx ay dy az / g4 γ ax dx ay dy az),
    (az * dx / g1 dx dy az, g4 γ ax dx ay dy az / g3 ax dx ay dy az))

/-- The domain of the local map: a principal open subset of `X³ = K⁶`. -/
def Domain (γ : K) (q : Triple (Label K)) : Prop :=
  guard γ q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 ≠ 0

/-- The ten factors of the guard. -/
theorem domain_iff (γ ax dx ay dy az dz : K) :
    Domain γ ((ax, dx), (ay, dy), (az, dz)) ↔
      ax ≠ 0 ∧ dx ≠ 0 ∧ ay ≠ 0 ∧ dy ≠ 0 ∧ az ≠ 0 ∧ dz ≠ 0 ∧ g1 dx dy az ≠ 0 ∧
        g2 ax dx ay dy az ≠ 0 ∧ g3 ax dx ay dy az ≠ 0 ∧ g4 γ ax dx ay dy az ≠ 0 := by
  simp only [Domain, guard, mul_ne_zero_iff, and_assoc]

private theorem forward_product (γ au du av dv aw dw : K) :
    emb12 (block γ (au, du)) * emb13 (block γ (av, dv)) * emb23 (block γ (aw, dw)) =
      !![au * av, γ * (1 - au) * aw,
          γ * (1 - au) * (γ * (1 - aw)) + au * (γ * (1 - av)) * dw;
        0, du * aw, du * (γ * (1 - aw));
        0, 0, dv * dw] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (γ ax dx ay dy az dz : K) :
    emb23 (block γ (az, dz)) * emb13 (block γ (ay, dy)) * emb12 (block γ (ax, dx)) =
      !![ay * ax, ay * (γ * (1 - ax)), γ * (1 - ay);
        0, az * dx, γ * (1 - az) * dy;
        0, 0, dz * dy] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The original local equation for the triangular family is six scalar equations. -/
theorem localEquation_iff (γ ax dx ay dy az dz au du av dv aw dw : K) :
    LocalEquation (block γ) ((ax, dx), (ay, dy), (az, dz)) ((au, du), (av, dv), (aw, dw)) ↔
      au * av = ay * ax ∧ γ * (1 - au) * aw = ay * (γ * (1 - ax)) ∧
        γ * (1 - au) * (γ * (1 - aw)) + au * (γ * (1 - av)) * dw = γ * (1 - ay) ∧
        du * aw = az * dx ∧ du * (γ * (1 - aw)) = γ * (1 - az) * dy ∧ dv * dw = dz * dy := by
  rw [LocalEquation, forward_product, reverse_product]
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

/-- On its domain the explicit map solves the original local equation. -/
theorem localMap_spec (γ : K) (q : Triple (Label K)) (hq : Domain γ q) :
    LocalEquation (block γ) q (localMap γ q) := by
  obtain ⟨⟨ax, dx⟩, ⟨ay, dy⟩, ⟨az, dz⟩⟩ := q
  obtain ⟨hax, hdx, hay, hdy, haz, hdz, h1, h2, h3, h4⟩ := (domain_iff γ ax dx ay dy az dz).mp hq
  have hT : az * dx ≠ 0 := mul_ne_zero haz hdx
  rw [localMap, localEquation_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    simp only [g2]
    ring
  · field_simp
    simp only [g4, g3, g2]
    ring
  · field_simp
  · field_simp
    simp only [g1]
    ring
  · field_simp

/-- Every solution of the local equation over an input in the domain is the explicit one.
The candidate output is arbitrary: no invertibility of its blocks is assumed. -/
theorem eq_localMap_of_localEquation {γ : K} (hγ : γ ≠ 0) (q q' : Triple (Label K))
    (hq : Domain γ q) (h : LocalEquation (block γ) q q') : q' = localMap γ q := by
  obtain ⟨⟨ax, dx⟩, ⟨ay, dy⟩, ⟨az, dz⟩⟩ := q
  obtain ⟨⟨au, du⟩, ⟨av, dv⟩, ⟨aw, dw⟩⟩ := q'
  obtain ⟨hax, hdx, hay, hdy, haz, hdz, h1, h2, h3, h4⟩ := (domain_iff γ ax dx ay dy az dz).mp hq
  have hT : az * dx ≠ 0 := mul_ne_zero haz hdx
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (localEquation_iff γ ax dx ay dy az dz au du av dv aw dw).mp h
  have e2' : (1 - au) * aw = ay * (1 - ax) :=
    mul_left_cancel₀ hγ (by linear_combination e2)
  have e3' : γ * (1 - au) * (1 - aw) + au * (1 - av) * dw = 1 - ay :=
    mul_left_cancel₀ hγ (by linear_combination e3)
  have e5' : du * (1 - aw) = (1 - az) * dy :=
    mul_left_cancel₀ hγ (by linear_combination e5)
  have hdu : du = g1 dx dy az := by
    simp only [g1]
    linear_combination e4 + e5'
  have haw : aw * g1 dx dy az = az * dx := by linear_combination e4 - aw * hdu
  have hau : au * (az * dx) = g2 ax dx ay dy az := by
    simp only [g2]
    linear_combination (-g1 dx dy az) * e2' + (1 - au) * haw
  have hav : av * g2 ax dx ay dy az = ax * ay * (az * dx) := by
    linear_combination (az * dx) * e1 - av * hau
  have hdw : dw * g3 ax dx ay dy az = g4 γ ax dx ay dy az := by
    simp only [g4, g3]
    linear_combination (az * dx) * e3' + (γ - dw) * hau + γ * (az * dx) * e2' +
      dw * (az * dx) * e1
  have hdv : dv * g4 γ ax dx ay dy az = dy * dz * g3 ax dx ay dy az := by
    linear_combination g3 ax dx ay dy az * e6 - dv * hdw
  simp only [localMap, Prod.mk.injEq]
  exact ⟨⟨(eq_div_iff hT).mpr hau, hdu⟩, ⟨(eq_div_iff h2).mpr hav, (eq_div_iff h4).mpr hdv⟩,
    (eq_div_iff h1).mpr haw, (eq_div_iff h3).mpr hdw⟩

/-- Generic local uniqueness, pointwise form: for `γ ≠ 0` and every input in the domain,
the original local equation holds exactly for the explicit output, among all candidate
outputs in `X³`. -/
theorem local_iff {γ : K} (hγ : γ ≠ 0) (q : Triple (Label K)) (hq : Domain γ q)
    (q' : Triple (Label K)) : LocalEquation (block γ) q q' ↔ q' = localMap γ q :=
  ⟨eq_localMap_of_localEquation hγ q q' hq, fun h ↦ h ▸ localMap_spec γ q hq⟩

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (γ : K) (q : Triple (Label K)) (hq : Domain γ q) :
    (block γ q.1).det ≠ 0 ∧ (block γ q.2.1).det ≠ 0 ∧ (block γ q.2.2).det ≠ 0 := by
  obtain ⟨⟨ax, dx⟩, ⟨ay, dy⟩, ⟨az, dz⟩⟩ := q
  obtain ⟨hax, hdx, hay, hdy, haz, hdz, -⟩ := (domain_iff γ ax dx ay dy az dz).mp hq
  simp only [block_det]
  exact ⟨mul_ne_zero hax hdx, mul_ne_zero hay hdy, mul_ne_zero haz hdz⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (γ : K) (q : Triple (Label K)) (hq : Domain γ q) :
    (block γ (localMap γ q).1).det ≠ 0 ∧ (block γ (localMap γ q).2.1).det ≠ 0 ∧
      (block γ (localMap γ q).2.2).det ≠ 0 := by
  obtain ⟨⟨ax, dx⟩, ⟨ay, dy⟩, ⟨az, dz⟩⟩ := q
  obtain ⟨hax, hdx, hay, hdy, haz, hdz, h1, h2, h3, h4⟩ := (domain_iff γ ax dx ay dy az dz).mp hq
  simp only [block_det, localMap]
  refine ⟨mul_ne_zero (div_ne_zero h2 (mul_ne_zero haz hdx)) h1,
    mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hax hay) (mul_ne_zero haz hdx)) h2)
      (div_ne_zero (mul_ne_zero (mul_ne_zero hdy hdz) h3) h4),
    mul_ne_zero (div_ne_zero (mul_ne_zero haz hdx) h1) (div_ne_zero h4 h3)⟩

/-- For `γ = 1` the third output block has lower-right entry `1`: the local map of the family
`[[a, 1 - a], [0, d]]` takes values in a proper closed subset of `X³`. -/
theorem localMap_one_lowerRight (q : Triple (Label K)) (hq : Domain (1 : K) q) :
    (localMap (1 : K) q).2.2.2 = 1 := by
  obtain ⟨⟨ax, dx⟩, ⟨ay, dy⟩, ⟨az, dz⟩⟩ := q
  obtain ⟨-, -, -, -, -, -, -, -, h3, -⟩ := (domain_iff 1 ax dx ay dy az dz).mp hq
  have h : g4 (1 : K) ax dx ay dy az = g3 ax dx ay dy az := by simp [g4]
  simp only [localMap, h]
  exact div_self h3

end IntegrableSystems.Simplex.TGL2Algebraic
