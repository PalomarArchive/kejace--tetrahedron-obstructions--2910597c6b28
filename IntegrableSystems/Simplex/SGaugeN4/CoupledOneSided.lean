module

public import IntegrableSystems.Simplex.GaugeFourSimplex.Claim

/-!
# A coupled affine-linear `3 × 3` family at `N = 4`: unique local output and 4-label coupling

The label variety is `X = K²` with coordinates `(c, d)`, and the shared affine-linear `3 × 3`
block is

    A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, c + 1]],

with determinant `d (c + 1)`.

Main results (pointwise over every field `K`, coupling over every field of characteristic zero):

* `localEquation_iff`: the `6 × 6` local tetrahedron equation
  `A₁₂₃(u) A₁₄₅(v) A₂₄₆(w) A₃₅₆(r) = A₃₅₆(t) A₂₄₆(z) A₁₄₅(y) A₁₂₃(x)` reduces to eight explicit
  scalar equations.
* `local_iff`: on the principal open set `Domain` (defined by the nonvanishing of one polynomial
  `guard`), every candidate output `q' ∈ X⁴` solves the local tetrahedron equation if and only if
  `q' = localMap q`, for an explicit rational map `localMap`. All four input blocks and all four
  output blocks are invertible on `Domain` (`det_ne_zero_of_domain`, `localMap_det_ne_zero`).
* `genuine_four_label_coupling`: unlike the suspension `[[b + c, b, 0], [c, d, 0], [0, 0, 1]]` of
  `GaugeFourSimplex`, the local map genuinely couples all four labels in both directions:
  - the 4th input `t` nontrivially affects BOTH the 2nd output `v` and the 3rd output `w`;
  - each of the first three inputs `x`, `y`, `z` nontrivially affects the 4th output `r`.
* `image_constraint`, `not_generically_surjective`: the family is **one-sided** (analogous to
  `TGL2Algebraic` at `N = 3`), not two-sided birational — every solution with `(u.1 + 1) u.2 ≠ 0`
  satisfies a polynomial constraint on its output `(u, v, w, r)`, so generic outputs have no input.
  See `Obstruction.lean` for the structural reason behind the gap between one-sided and two-sided
  coupled `3 × 3` families.

The generic 4-simplex discrepancy witness and refutation of the one-sided `N = 4` claim are in
`CoupledOneSidedWitness.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SGaugeN4.CoupledOneSided

open Matrix MvPolynomial
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3 (emb123 emb145 emb246 emb356)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4 evalBlock3 quadOf mapQuad conjMap4)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically pairEquiv pairEquiv_apply)

/-- A label is a pair `(c, d)`. -/
abbrev Label (K : Type*) := K × K

section Polynomial

variable {R : Type*} [CommRing R]

/-- The determinant `d (c + 1)` of a block. -/
def blockDet (l : Label R) : R := l.2 * (l.1 + 1)

/-- `vc = x.c z.c + y.c z.d`: the first coordinate of the second output `v`. -/
def vcPoly (q : Quadruple (Label R)) : R := q.1.1 * q.2.2.1.1 + q.2.1.1 * q.2.2.1.2

/-- `e_v = vc + 1`. -/
def evPoly (q : Quadruple (Label R)) : R := vcPoly q + 1

/-- Numerator of `r.c + 1 = reNum / evPoly`. -/
def reNumPoly (q : Quadruple (Label R)) : R := q.2.2.2.1 * (q.1.1 + 1) + evPoly q

/-- Numerator of `w.c = wcNum / reNumPoly`. -/
def wcNumPoly (q : Quadruple (Label R)) : R :=
  (q.2.2.2.1 + 1) * (q.2.2.1.1 + 1) * evPoly q - reNumPoly q

/-- The guard polynomial whose nonvanishing defines `Domain`. -/
def guard (q : Quadruple (Label R)) : R :=
  q.1.2 * q.2.1.2 * q.2.2.1.2 * q.2.2.2.2 *
    (q.1.1 + 1) * (q.2.1.1 + 1) * (q.2.2.1.1 + 1) * (q.2.2.2.1 + 1) *
    q.2.2.1.1 * evPoly q * reNumPoly q * wcNumPoly q

end Polynomial

variable {K : Type*} [Field K]

/-- The affine-linear `3 × 3` block `[[1, 0, 0], [c, d, 0], [0, 0, c + 1]]`. -/
def block (l : Label K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; l.1, l.2, 0; 0, 0, l.1 + 1]

theorem block_det (l : Label K) : (block l).det = blockDet l := by
  simp [block, Matrix.det_fin_three, blockDet]

/-- The output side `emb123(u) emb145(v) emb246(w) emb356(r)` of the local tetrahedron equation. -/
private theorem output_product (u v w r : Label K) :
    emb123 (block u) * emb145 (block v) * emb246 (block w) * emb356 (block r) =
      !![1, 0, 0, 0, 0, 0;
        u.1, u.2, 0, 0, 0, 0;
        0, 0, u.1 + 1, 0, 0, 0;
        v.1, v.2 * w.1, 0, v.2 * w.2, 0, 0;
        0, 0, r.1 * (v.1 + 1), 0, r.2 * (v.1 + 1), 0;
        0, 0, 0, 0, 0, (w.1 + 1) * (r.1 + 1)] := by
  obtain ⟨uc, ud⟩ := u
  obtain ⟨vc, vd⟩ := v
  obtain ⟨wc, wd⟩ := w
  obtain ⟨rc, rd⟩ := r
  have h1 : emb123 (block (uc, ud)) * emb145 (block (vc, vd)) =
      !![1, 0, 0, 0, 0, 0;
        uc, ud, 0, 0, 0, 0;
        0, 0, uc + 1, 0, 0, 0;
        vc, 0, 0, vd, 0, 0;
        0, 0, 0, 0, vc + 1, 0;
        0, 0, 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb123, emb145, block, Matrix.mul_apply, Fin.sum_univ_succ]
  have h2 : !![1, 0, 0, 0, 0, 0;
        uc, ud, 0, 0, 0, 0;
        0, 0, uc + 1, 0, 0, 0;
        vc, 0, 0, vd, 0, 0;
        0, 0, 0, 0, vc + 1, 0;
        0, 0, 0, 0, 0, (1 : K)] * emb246 (block (wc, wd)) =
      !![1, 0, 0, 0, 0, 0;
        uc, ud, 0, 0, 0, 0;
        0, 0, uc + 1, 0, 0, 0;
        vc, vd * wc, 0, vd * wd, 0, 0;
        0, 0, 0, 0, vc + 1, 0;
        0, 0, 0, 0, 0, wc + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb246, block, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb356, block, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The input side `emb356(t) emb246(z) emb145(y) emb123(x)` of the local tetrahedron equation. -/
private theorem input_product (x y z t : Label K) :
    emb356 (block t) * emb246 (block z) * emb145 (block y) * emb123 (block x) =
      !![1, 0, 0, 0, 0, 0;
        x.1, x.2, 0, 0, 0, 0;
        0, 0, x.1 + 1, 0, 0, 0;
        x.1 * z.1 + y.1 * z.2, x.2 * z.1, 0, y.2 * z.2, 0, 0;
        0, 0, t.1 * (x.1 + 1), 0, t.2 * (y.1 + 1), 0;
        0, 0, 0, 0, 0, (z.1 + 1) * (t.1 + 1)] := by
  obtain ⟨xc, xd⟩ := x
  obtain ⟨yc, yd⟩ := y
  obtain ⟨zc, zd⟩ := z
  obtain ⟨tc, td⟩ := t
  have h1 : emb356 (block (tc, td)) * emb246 (block (zc, zd)) =
      !![1, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0;
        0, zc, 0, zd, 0, 0;
        0, 0, tc, 0, td, 0;
        0, 0, 0, 0, 0, (zc + 1) * (tc + 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [emb356, emb246, block, Matrix.mul_apply, Fin.sum_univ_succ]; try ring)
  have h2 : !![1, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0;
        0, zc, 0, zd, 0, 0;
        0, 0, tc, 0, td, 0;
        0, 0, 0, 0, 0, (zc + 1) * (tc + 1)] * emb145 (block (yc, yd)) =
      !![1, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0;
        yc * zd, zc, 0, yd * zd, 0, 0;
        0, 0, tc, 0, td * (yc + 1), 0;
        0, 0, 0, 0, 0, (zc + 1) * (tc + 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb145, block, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb123, block, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- **Scalar form of the local tetrahedron equation.** -/
theorem localEquation_iff (q q' : Quadruple (Label K)) :
    LocalEquation4 block q q' ↔
      q'.1.1 = q.1.1 ∧
      q'.1.2 = q.1.2 ∧
      q'.2.1.1 = q.1.1 * q.2.2.1.1 + q.2.1.1 * q.2.2.1.2 ∧
      q'.2.1.2 * q'.2.2.1.1 = q.1.2 * q.2.2.1.1 ∧
      q'.2.1.2 * q'.2.2.1.2 = q.2.1.2 * q.2.2.1.2 ∧
      q'.2.2.2.1 * (q'.2.1.1 + 1) = q.2.2.2.1 * (q.1.1 + 1) ∧
      q'.2.2.2.2 * (q'.2.1.1 + 1) = q.2.2.2.2 * (q.2.1.1 + 1) ∧
      (q'.2.2.1.1 + 1) * (q'.2.2.2.1 + 1) = (q.2.2.1.1 + 1) * (q.2.2.2.1 + 1) := by
  obtain ⟨x, y, z, t⟩ := q
  obtain ⟨u, v, w, r⟩ := q'
  simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation, output_product,
    input_product]
  constructor
  · intro h
    have e := fun i j ↦ congrFun (congrFun h i) j
    have h10 := e 1 0; have h11 := e 1 1; have h30 := e 3 0; have h31 := e 3 1
    have h33 := e 3 3; have h42 := e 4 2; have h44 := e 4 4; have h55 := e 5 5
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h10 h11 h30 h31 h33 h42 h44 h55
    exact ⟨h10, h11, h30, h31, h33, h42, h44, h55⟩
  · rintro ⟨h10, h11, h30, h31, h33, h42, h44, h55⟩
    rw [h10, h11, h42, h44, h30, h31, h33, h55]

/-- The explicit rational local map. -/
def localMap (q : Quadruple (Label K)) : Quadruple (Label K) :=
  let vc := vcPoly q
  let ev := evPoly q
  let rc := q.2.2.2.1 * (q.1.1 + 1) / ev
  let rd := q.2.2.2.2 * (q.2.1.1 + 1) / ev
  let wc := wcNumPoly q / reNumPoly q
  let vd := q.1.2 * q.2.2.1.1 * reNumPoly q / wcNumPoly q
  let wd := q.2.1.2 * q.2.2.1.2 * wcNumPoly q / (q.1.2 * q.2.2.1.1 * reNumPoly q)
  ((q.1.1, q.1.2), (vc, vd), (wc, wd), (rc, rd))

/-- The principal open domain of the local map. -/
def Domain (q : Quadruple (Label K)) : Prop := guard q ≠ 0

theorem domain_factors {q : Quadruple (Label K)} (hq : Domain q) :
    q.1.2 ≠ 0 ∧ q.2.1.2 ≠ 0 ∧ q.2.2.1.2 ≠ 0 ∧ q.2.2.2.2 ≠ 0 ∧
    q.1.1 + 1 ≠ 0 ∧ q.2.1.1 + 1 ≠ 0 ∧ q.2.2.1.1 + 1 ≠ 0 ∧ q.2.2.2.1 + 1 ≠ 0 ∧
    q.2.2.1.1 ≠ 0 ∧ evPoly q ≠ 0 ∧ reNumPoly q ≠ 0 ∧ wcNumPoly q ≠ 0 := by
  simp only [Domain, guard, mul_ne_zero_iff] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hq
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **Unique local output.** On `Domain`, a candidate output `q' ∈ X⁴` solves the local
tetrahedron equation if and only if it equals `localMap q`. -/
theorem local_iff (q : Quadruple (Label K)) (hq : Domain q) (q' : Quadruple (Label K)) :
    LocalEquation4 block q q' ↔ q' = localMap q := by
  obtain ⟨hxd, hyd, hzd, htd, hx1, hy1, hz1, ht1, hzc, hev, hre, hwc⟩ := domain_factors hq
  rw [localEquation_iff]
  constructor
  · intro ⟨hu1, hu2, hv1, hvw1, hvw2, hr1, hr2, hwr⟩
    have hrc : q'.2.2.2.1 = q.2.2.2.1 * (q.1.1 + 1) / evPoly q := by
      rw [hv1] at hr1
      exact eq_div_of_mul_eq hev hr1
    have hrd : q'.2.2.2.2 = q.2.2.2.2 * (q.2.1.1 + 1) / evPoly q := by
      rw [hv1] at hr2
      exact eq_div_of_mul_eq hev hr2
    have hrp1 : q'.2.2.2.1 + 1 = reNumPoly q / evPoly q := by
      rw [hrc, reNumPoly]
      field_simp
    have hwp1 : q'.2.2.1.1 + 1 = (q.2.2.1.1 + 1) * (q.2.2.2.1 + 1) * evPoly q / reNumPoly q := by
      rw [hrp1] at hwr
      have hrp0 : reNumPoly q / evPoly q ≠ 0 := div_ne_zero hre hev
      have := eq_div_of_mul_eq hrp0 hwr
      rw [this]
      field_simp
    have hwc_eq : q'.2.2.1.1 = wcNumPoly q / reNumPoly q := by
      have : q'.2.2.1.1 = (q'.2.2.1.1 + 1) - 1 := by ring
      rw [this, hwp1, wcNumPoly]
      field_simp
    have hvd_eq : q'.2.1.2 = q.1.2 * q.2.2.1.1 * reNumPoly q / wcNumPoly q := by
      rw [hwc_eq] at hvw1
      have hwc0 : wcNumPoly q / reNumPoly q ≠ 0 := div_ne_zero hwc hre
      have := eq_div_of_mul_eq hwc0 hvw1
      rw [this]
      field_simp
    have hwd_eq : q'.2.2.1.2 =
        q.2.1.2 * q.2.2.1.2 * wcNumPoly q / (q.1.2 * q.2.2.1.1 * reNumPoly q) := by
      rw [hvd_eq] at hvw2
      have hvd0 : q.1.2 * q.2.2.1.1 * reNumPoly q / wcNumPoly q ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero hxd hzc) hre) hwc
      have hvw2' : q'.2.2.1.2 * (q.1.2 * q.2.2.1.1 * reNumPoly q / wcNumPoly q) =
          q.2.1.2 * q.2.2.1.2 := by
        rw [mul_comm]; exact hvw2
      have := eq_div_of_mul_eq hvd0 hvw2'
      rw [this]
      field_simp
    rcases q' with ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨w1, w2⟩, ⟨r1, r2⟩⟩
    simp only [localMap, Prod.mk.injEq]
    exact ⟨⟨hu1, hu2⟩, ⟨hv1, hvd_eq⟩, ⟨hwc_eq, hwd_eq⟩, hrc, hrd⟩
  · rintro rfl
    dsimp only [localMap]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · change q.2.2.2.1 * (q.1.1 + 1) / evPoly q * evPoly q = _
      exact div_mul_cancel₀ _ hev
    · change q.2.2.2.2 * (q.2.1.1 + 1) / evPoly q * evPoly q = _
      exact div_mul_cancel₀ _ hev
    · field_simp [hre, hev]
      simp only [wcNumPoly, reNumPoly]
      ring

theorem localMap_spec (q : Quadruple (Label K)) (hq : Domain q) :
    LocalEquation4 block q (localMap q) :=
  (local_iff q hq _).mpr rfl

/-- All four input blocks are invertible on `Domain`. -/
theorem det_ne_zero_of_domain (q : Quadruple (Label K)) (hq : Domain q) :
    (block q.1).det ≠ 0 ∧ (block q.2.1).det ≠ 0 ∧ (block q.2.2.1).det ≠ 0 ∧
      (block q.2.2.2).det ≠ 0 := by
  obtain ⟨hxd, hyd, hzd, htd, hx1, hy1, hz1, ht1, -, -, -, -⟩ := domain_factors hq
  simp only [block_det, blockDet]
  exact ⟨mul_ne_zero hxd hx1, mul_ne_zero hyd hy1, mul_ne_zero hzd hz1, mul_ne_zero htd ht1⟩

/-- All four output blocks are invertible on `Domain`. -/
theorem localMap_det_ne_zero (q : Quadruple (Label K)) (hq : Domain q) :
    (block (localMap q).1).det ≠ 0 ∧ (block (localMap q).2.1).det ≠ 0 ∧
      (block (localMap q).2.2.1).det ≠ 0 ∧ (block (localMap q).2.2.2).det ≠ 0 := by
  obtain ⟨hxd, hyd, hzd, htd, hx1, hy1, hz1, ht1, hzc, hev, hre, hwc⟩ := domain_factors hq
  simp only [block_det, blockDet, localMap]
  refine ⟨mul_ne_zero hxd hx1, ?_, ?_, ?_⟩
  · exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hxd hzc) hre) hwc) hev
  · have hwp1 : wcNumPoly q / reNumPoly q + 1 =
        (q.2.2.2.1 + 1) * (q.2.2.1.1 + 1) * evPoly q / reNumPoly q := by
      field_simp [hre]; simp only [wcNumPoly]; ring
    rw [hwp1]
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero hyd hzd) hwc) (mul_ne_zero (mul_ne_zero hxd hzc) hre))
      (div_ne_zero (mul_ne_zero (mul_ne_zero ht1 hz1) hev) hre)
  · have hrp1 : q.2.2.2.1 * (q.1.1 + 1) / evPoly q + 1 = reNumPoly q / evPoly q := by
      simp only [reNumPoly]; field_simp
    rw [hrp1]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero htd hy1) hev) (div_ne_zero hre hev)

/-! ### Genuine bidirectional 4-label coupling -/

section Coupling

variable [CharZero K]

local macro "eval_dom" : tactic =>
  `(tactic| (simp only [Domain, guard, vcPoly, evPoly, reNumPoly, wcNumPoly]; norm_num))

/-- **Genuine 4-label coupling (4th input → 2nd & 3rd outputs, and 1st/2nd/3rd inputs → 4th
output).** Every witness point lies in `Domain`. -/
theorem genuine_four_label_coupling :
    -- (1) Varying `t` changes BOTH `v` (slot 2) AND `w` (slot 3):
    (∃ x y z t₁ t₂ : Label K,
      Domain (x, y, z, t₁) ∧ Domain (x, y, z, t₂) ∧
      (localMap (x, y, z, t₁)).2.1 ≠ (localMap (x, y, z, t₂)).2.1 ∧
      (localMap (x, y, z, t₁)).2.2.1 ≠ (localMap (x, y, z, t₂)).2.2.1) ∧
    -- (2) Varying `x` changes `r` (slot 4):
    (∃ x₁ x₂ y z t : Label K,
      Domain (x₁, y, z, t) ∧ Domain (x₂, y, z, t) ∧
      (localMap (x₁, y, z, t)).2.2.2 ≠ (localMap (x₂, y, z, t)).2.2.2) ∧
    -- (3) Varying `y` changes `r` (slot 4):
    (∃ x y₁ y₂ z t : Label K,
      Domain (x, y₁, z, t) ∧ Domain (x, y₂, z, t) ∧
      (localMap (x, y₁, z, t)).2.2.2 ≠ (localMap (x, y₂, z, t)).2.2.2) ∧
    -- (4) Varying `z` changes `r` (slot 4):
    (∃ x y z₁ z₂ t : Label K,
      Domain (x, y, z₁, t) ∧ Domain (x, y, z₂, t) ∧
      (localMap (x, y, z₁, t)).2.2.2 ≠ (localMap (x, y, z₂, t)).2.2.2) := by
  refine ⟨⟨(1, 1), (1, 1), (1, 1), (1, 1), (2, 1), by eval_dom, by eval_dom, ?_, ?_⟩,
    ⟨(1, 1), (2, 1), (1, 1), (1, 1), (1, 1), by eval_dom, by eval_dom, ?_⟩,
    ⟨(1, 1), (1, 1), (2, 1), (1, 1), (1, 1), by eval_dom, by eval_dom, ?_⟩,
    ⟨(1, 1), (1, 1), (1, 1), (2, 1), (1, 1), by eval_dom, by eval_dom, ?_⟩⟩
  · intro h
    have h2 := congrArg Prod.snd h
    simp only [localMap, vcPoly, evPoly, reNumPoly, wcNumPoly] at h2
    norm_num at h2
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [localMap, vcPoly, evPoly, reNumPoly, wcNumPoly] at h1
    norm_num at h1
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [localMap, vcPoly, evPoly, reNumPoly, wcNumPoly] at h1
    norm_num at h1
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [localMap, vcPoly, evPoly, reNumPoly, wcNumPoly] at h1
    norm_num at h1
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [localMap, vcPoly, evPoly, reNumPoly, wcNumPoly] at h1
    norm_num at h1

end Coupling

/-! ### Exact image constraint (failure of two-sided surjectivity) -/

/-- The output constraint polynomial satisfied by every local solution. -/
def imageConstraint (q' : Quadruple (Label K)) : K :=
  (q'.2.2.2.1 + 1) * (q'.2.2.1.1 + 1) * (q'.1.1 + 1) * q'.1.2 -
    (q'.2.2.2.1 * (q'.2.1.1 + 1) + (q'.1.1 + 1)) * (q'.2.1.2 * q'.2.2.1.1 + q'.1.2)

/-- Every solution `(q, q')` of the local tetrahedron equation satisfies `imageConstraint q' = 0`. -/
theorem image_constraint {q q' : Quadruple (Label K)} (h : LocalEquation4 block q q') :
    imageConstraint q' = 0 := by
  rw [localEquation_iff] at h
  obtain ⟨hu1, hu2, -, hvw1, -, hr1, -, hwr⟩ := h
  unfold imageConstraint
  have h1 : q'.2.2.2.1 * (q'.2.1.1 + 1) + (q'.1.1 + 1) = (q.2.2.2.1 + 1) * (q.1.1 + 1) := by
    linear_combination hr1 + hu1
  have h2 : q'.2.1.2 * q'.2.2.1.1 + q'.1.2 = (q.2.2.1.1 + 1) * q.1.2 := by
    linear_combination hvw1 + hu2
  rw [h1, h2, hu1, hu2]
  linear_combination (q.1.1 + 1) * q.1.2 * hwr

/-- The label with coordinates `x (i, 0), x (i, 1)`. -/
def labelOf {ι : Type*} (x : ι × Fin 2 → K) (i : ι) : Label K := (x (i, 0), x (i, 1))

/-- The quadruple with coordinates `x`. -/
def coordQuad (x : Fin 4 × Fin 2 → K) : Quadruple (Label K) :=
  (labelOf x 0, labelOf x 1, labelOf x 2, labelOf x 3)

/-- The image constraint as a nonzero polynomial on output space `𝔸⁸`. -/
noncomputable def imageConstraintPoly : MvPolynomial (Fin 4 × Fin 2) K :=
  (X (3, 0) + 1) * (X (2, 0) + 1) * (X (0, 0) + 1) * X (0, 1) -
    (X (3, 0) * (X (1, 0) + 1) + (X (0, 0) + 1)) * (X (1, 1) * X (2, 0) + X (0, 1))

theorem imageConstraintPoly_ne_zero : (imageConstraintPoly (K := K)) ≠ 0 := by
  intro h
  -- Evaluate at u=(0,1), v=(0,0), w=(1,0), r=(0,0):
  -- (0+1)*(1+1)*(0+1)*1 - (0*1 + 1)*(0*1 + 1) = 2 - 1 = 1 ≠ 0.
  let pt : Fin 4 × Fin 2 → K := fun p ↦ ![![0, 1], ![0, 0], ![1, 0], ![0, 0]] p.1 p.2
  have he := congrArg (eval pt) h
  simp [imageConstraintPoly, pt] at he

/-- Generic outputs have no local input: the family is strictly one-sided (not birational). -/
theorem not_generically_surjective [Infinite K] :
    ¬ Generically fun x : Fin 4 × Fin 2 → K ↦ ∃ q, LocalEquation4 block q (coordQuad x) := by
  refine Generically.not_of_not ⟨imageConstraintPoly, imageConstraintPoly_ne_zero, fun x hx ↦ ?_⟩
  rintro ⟨q, hq⟩
  apply hx
  have hc := image_constraint hq
  simpa [imageConstraintPoly, imageConstraint, coordQuad, labelOf] using hc

end IntegrableSystems.Simplex.SGaugeN4.CoupledOneSided
