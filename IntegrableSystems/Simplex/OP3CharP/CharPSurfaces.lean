module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid
public import IntegrableSystems.Simplex.TGL2BirCurve.Curves
public import Mathlib.Algebra.CharP.Basic

/-!
# Positive-characteristic surface phenomena: counterexamples to `thm:coldir(ii)` and the char-0 hyperplane monomial no-go

This file establishes two sharp characteristic-`p` surface results (Open Problem 3, Goal 3):

## Part 1: Purely inseparable off-hyperplane surface `X_p` in every characteristic `p > 0`
For every prime `p` and every field `K` of characteristic `p` admitting `p`-th roots (for instance
every algebraically closed or perfect field of characteristic `p`), consider the irreducible
off-hyperplane surface
```
  X_p = { [[a, b], [c, a^(p-1)]] ∈ SL₂(K) : a^p - b c = 1 }
```
parametrized on the chart `(a, b) ∈ Kˣ × Kˣ` by `xpBlock p (a, b) = !![a, b; (a^p - 1)/b, a^(p-1)]`
(for `p = 2`, this is the trace-zero `SL₂` surface `[[a, b], [(a^2 - 1)/b, a]]`).

* `xpBlock_det`: every block has determinant `1`, and `xpBlock_offHyperplane`: none of the four
  entries vanishes identically (for infinite `K`).
* `xpBlock_rightRigidAt`, `xpBlock_leftRigidAt`: `X_p` is pointwise right-rigid and left-rigid
  at every point of the chart.
* `xp_local_iff`: on the explicit open domain `xpDomain p`, the local equation has a unique output
  `xpLocalMap p pthRoot q` (and by transpose symmetry `xpBlock_transpose`, `X_pᵀ = X_p`).
* `xp_paths_eq`: at every state in the path domain of `xpDomain p`, `leftPath` and `rightPath`
  agree (via `GaugeClass3.paths_eq_of_rightRigidAt`).
* `xp_gamma_not_birational`: over every infinite field of characteristic `p`, the column-direction
  map `γ(a, b) = (c/a, b/d)` is **not birational** (`a` is not a rational function of `γ(a, b)`),
  refuting the characteristic-zero assertion of `thm:coldir(ii)` (`γ` birational onto `𝔸²`) in
  every positive characteristic `p > 0`! (Here `γ` is purely inseparable of degree `p`, with
  `a^p = (1 - η σ)⁻¹`.)

## Part 2: Birational monomial hyperplane surface in characteristic 2 (`a^2 d = 1` in `{b = 0}`)
In characteristic zero, no monomial surface `a^i c^j d^k = κ` inside `{b = 0}` is birational
(since `|i k (i - k)| ≥ 2`). Over every field `K` of characteristic `2`, the surface
`A(a, c) = !![a, 0; c, a⁻²]` (`a ∈ Kˣ`, `c ∈ K`, so `b = 0` and `a^2 d = 1`) has:

* `b0_local_iff`, `b0_inverse_local_iff`: globally unique rational output `b0Map` and input
  `b0InvMap` at **every** triple of `(Kˣ × K)³`;
* `b0_not_rightRigidAt`, `b0_not_leftRigidAt`: rigid on neither side at any point;
* `b0_isTetrahedronMap`: satisfies the tetrahedron equation at **every** state of `(Kˣ × K)⁶`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP3CharP

open Matrix Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass
open IntegrableSystems.Simplex.GaugeClass3

/-! ### Part 1: Purely inseparable off-hyperplane surface `X_p` in char `p` -/

section PurelyInsepSurface

variable {K : Type*} [Field K]

/-- Helper: `a * a^(p-1) = a^p` when `1 ≤ p`. -/
private theorem mul_pow_pred {p : ℕ} (hp : 1 ≤ p) (a : K) : a * a ^ (p - 1) = a ^ p := by
  conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ, mul_comm]

/-- Helper: `a^(p-1) = a^p / a` when `1 ≤ p` and `a ≠ 0`. -/
private theorem pow_pred_eq_div {p : ℕ} (hp : 1 ≤ p) {a : K} (ha : a ≠ 0) :
    a ^ (p - 1) = a ^ p / a := by
  rw [eq_div_iff ha, mul_comm, mul_pow_pred hp]

/-- The chart block `[[a, b], [(a^p - 1)/b, a^(p-1)]]` on `Kˣ × Kˣ`. -/
def xpBlock (p : ℕ) (x : Kˣ × Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  !![(x.1 : K), (x.2 : K); ((x.1 : K) ^ p - 1) / (x.2 : K), (x.1 : K) ^ (p - 1)]

theorem xpBlock_det {p : ℕ} (hp : 1 ≤ p) (x : Kˣ × Kˣ) : (xpBlock p x).det = 1 := by
  simp only [xpBlock, Matrix.det_fin_two_of]
  have hb : (x.2 : K) ≠ 0 := x.2.ne_zero
  rw [mul_pow_pred hp]
  field_simp
  ring

theorem xpBlock_offHyperplane (K : Type*) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    [Infinite K] :
    (∃ x : Kˣ × Kˣ, xpBlock p x 0 0 ≠ 0) ∧ (∃ x : Kˣ × Kˣ, xpBlock p x 0 1 ≠ 0) ∧
      (∃ x : Kˣ × Kˣ, xpBlock p x 1 0 ≠ 0) ∧ (∃ x : Kˣ × Kˣ, xpBlock p x 1 1 ≠ 0) := by
  classical
  have hne : ∃ a : K, a ≠ 0 ∧ a ^ p ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine ⟨a, ha.1, fun h1 ↦ ha.2 ?_⟩
    exact (frobenius_inj K p) (by simpa [frobenius_def, one_pow] using h1)
  obtain ⟨a, ha0, hap⟩ := hne
  let u : Kˣ := Units.mk0 a ha0
  refine ⟨⟨(1, 1), by simp [xpBlock]⟩, ⟨(1, 1), by simp [xpBlock]⟩,
    ⟨(u, 1), ?_⟩, ⟨(1, 1), by simp [xpBlock]⟩⟩
  simp only [xpBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, Units.val_one, div_one, u,
    Units.val_mk0]
  exact sub_ne_zero.mpr hap

/-- `X_p` is pointwise right-rigid at every point of the chart in characteristic `p`. -/
theorem xpBlock_rightRigidAt {p : ℕ} [Fact p.Prime] [CharP K p] (x : Kˣ × Kˣ) :
    RightRigidAt (xpBlock p) x := by
  intro y α β h
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have hdet := congrArg Matrix.det h
  simp only [Matrix.det_mul, xpBlock_det hp, det_dg, one_mul] at hdet
  simp only [xpBlock, dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add] at h00 h11
  have hy_pow : (y.1 : K) ^ p = (x.1 : K) ^ p := by
    calc (y.1 : K) ^ p = (y.1 : K) * (y.1 : K) ^ (p - 1) := (mul_pow_pred hp _).symm
      _ = ((x.1 : K) * (α : K)) * ((x.1 : K) ^ (p - 1) * (β : K)) := congrArg₂ (· * ·) h00 h11
      _ = ((x.1 : K) * (x.1 : K) ^ (p - 1)) * ((α : K) * (β : K)) := by ring
      _ = (x.1 : K) ^ p * 1 := by rw [mul_pow_pred hp, ← hdet]
      _ = (x.1 : K) ^ p := mul_one _
  have hyx : (y.1 : K) = (x.1 : K) := frobenius_inj K p (by simpa [frobenius_def] using hy_pow)
  have hαK : (α : K) = 1 := mul_left_cancel₀ x.1.ne_zero (by rw [← h00, hyx, mul_one])
  have hβK : (β : K) = 1 := by rw [hαK, one_mul] at hdet; exact hdet.symm
  exact ⟨Units.ext hαK, Units.ext hβK⟩

/-- `X_p` is pointwise left-rigid at every point of the chart in characteristic `p`. -/
theorem xpBlock_leftRigidAt {p : ℕ} [Fact p.Prime] [CharP K p] (x : Kˣ × Kˣ) :
    LeftRigidAt (xpBlock p) x := by
  intro y α β h
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have hdet := congrArg Matrix.det h
  simp only [Matrix.det_mul, xpBlock_det hp, det_dg, mul_one] at hdet
  simp only [xpBlock, dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add] at h00 h11
  have hy_pow : (y.1 : K) ^ p = (x.1 : K) ^ p := by
    calc (y.1 : K) ^ p = (y.1 : K) * (y.1 : K) ^ (p - 1) := (mul_pow_pred hp _).symm
      _ = ((α : K) * (x.1 : K)) * ((β : K) * (x.1 : K) ^ (p - 1)) := congrArg₂ (· * ·) h00 h11
      _ = ((x.1 : K) * (x.1 : K) ^ (p - 1)) * ((α : K) * (β : K)) := by ring
      _ = (x.1 : K) ^ p * 1 := by rw [mul_pow_pred hp, ← hdet]
      _ = (x.1 : K) ^ p := mul_one _
  have hyx : (y.1 : K) = (x.1 : K) := frobenius_inj K p (by simpa [frobenius_def] using hy_pow)
  have hαK : (α : K) = 1 := mul_right_cancel₀ x.1.ne_zero (by rw [← h00, hyx, one_mul])
  have hβK : (β : K) = 1 := by rw [hαK, one_mul] at hdet; exact hdet.symm
  exact ⟨Units.ext hαK, Units.ext hβK⟩

/-! #### Column-direction transport and explicit local map for `X_p` -/

/-- Lower-left entry `c = (a^p - 1) / b` of `xpBlock`. -/
def xpC (p : ℕ) (x : Kˣ × Kˣ) : K := ((x.1 : K) ^ p - 1) / (x.2 : K)

/-- Lower-right entry `d = a^(p-1)` of `xpBlock`. -/
def xpD (p : ℕ) (x : Kˣ × Kˣ) : K := (x.1 : K) ^ (p - 1)

/-- Transported first column direction `η_u = (a_z / a_y)(c_x / a_x) + b_z c_y / a_y`. -/
def xpEtaU (p : ℕ) (q : Triple (Kˣ × Kˣ)) : K :=
  ((q.2.2.1 : K) / (q.2.1.1 : K)) * (xpC p q.1 / (q.1.1 : K)) +
    (q.2.2.2 : K) * xpC p q.2.1 / (q.2.1.1 : K)

/-- Transported second column direction `σ_u = (d_z / d_y)(b_x / d_x) - b_y c_z / d_y`. -/
def xpSigU (p : ℕ) (q : Triple (Kˣ × Kˣ)) : K :=
  (xpD p q.2.2 / xpD p q.2.1) * ((q.1.2 : K) / xpD p q.1) -
    (q.2.1.2 : K) * xpC p q.2.2 / xpD p q.2.1

/-- Transported denominator `1 - η_u σ_u = a_u⁻ᵖ`. -/
def xpDenom (p : ℕ) (q : Triple (Kˣ × Kˣ)) : K :=
  1 - xpEtaU p q * xpSigU p q

/-- Middle output lower-left entry `c_v = a_x d_z c_y + c_x c_z`. -/
def xpCv (p : ℕ) (q : Triple (Kˣ × Kˣ)) : K :=
  (q.1.1 : K) * xpD p q.2.2 * xpC p q.2.1 + xpC p q.1 * xpC p q.2.2

/-- Numerator of `c_w`: `b_x d_z c_y + d_x c_z`. -/
def xpCwNum (p : ℕ) (q : Triple (Kˣ × Kˣ)) : K :=
  (q.1.2 : K) * xpD p q.2.2 * xpC p q.2.1 + xpD p q.1 * xpC p q.2.2

/-- Explicit open domain where the output of `X_p` stays in the chart `(Kˣ × Kˣ)³`. -/
def xpDomain (p : ℕ) (q : Triple (Kˣ × Kˣ)) : Prop :=
  xpDenom p q ≠ 0 ∧ xpSigU p q ≠ 0 ∧ xpCv p q ≠ 0 ∧ xpCwNum p q ≠ 0 ∧
    (q.1.1 : K) ^ p * (q.2.1.1 : K) ^ p * xpDenom p q - 1 ≠ 0 ∧
    (q.2.2.1 : K) ^ p - (q.1.1 : K) ^ p * xpDenom p q ≠ 0

/-- Unit constructor guarded by `x ≠ 0`. -/
noncomputable def mkUnit (x : K) : Kˣ := by
  classical
  exact if h : x ≠ 0 then Units.mk0 x h else 1

@[simp]
theorem mkUnit_val {x : K} (hx : x ≠ 0) : (mkUnit x : K) = x := by
  simp [mkUnit, hx]

/-- The explicit local map `R_p` on `(Kˣ × Kˣ)³`, using a `p`-th root section `pthRoot`. -/
noncomputable def xpLocalMap (p : ℕ) (pthRoot : K → K) (q : Triple (Kˣ × Kˣ)) :
    Triple (Kˣ × Kˣ) :=
  let au := pthRoot (xpDenom p q)⁻¹
  let bu := xpSigU p q * au ^ (p - 1)
  let av := (q.1.1 : K) * (q.2.1.1 : K) / au
  let bv := (av ^ p - 1) / xpCv p q
  let aw := (q.2.2.1 : K) * au / (q.1.1 : K)
  let cw := xpCwNum p q / av ^ (p - 1)
  let bw := (aw ^ p - 1) / cw
  ((mkUnit au, mkUnit bu), (mkUnit av, mkUnit bv), (mkUnit aw, mkUnit bw))

/-- Fast SL₂ universal local identity: all 9 entries vanish whenever `det(x) = det(y) = det(z) = 1`
and `u, v, w` satisfy the explicit SL₂ transport formulas. -/
private theorem sl2_universal_local
    {ax bx cx dx ay by_ cy dy az bz cz dz au du : K}
    (hax : ax ≠ 0) (hdx : dx ≠ 0) (hay : ay ≠ 0) (hdy : dy ≠ 0) (haz : az ≠ 0) (hdz : dz ≠ 0)
    (hau : au ≠ 0) (hdu : du ≠ 0)
    (hdetX : ax * dx - bx * cx = 1) (hdetY : ay * dy - by_ * cy = 1) (hdetZ : az * dz - bz * cz = 1)
    (hden : 1 - ((az / ay) * (cx / ax) + bz * cy / ay) *
      ((dz / dy) * (bx / dx) - by_ * cz / dy) = (au * du)⁻¹)
    (hcv : ax * dz * cy + cx * cz ≠ 0)
    (hcwn : bx * dz * cy + dx * cz ≠ 0) :
    let etau := (az / ay) * (cx / ax) + bz * cy / ay
    let sigu := (dz / dy) * (bx / dx) - by_ * cz / dy
    let cu := etau * au
    let bu := sigu * du
    let av := ax * ay / au
    let dv := dx * dy / du
    let cv := ax * dz * cy + cx * cz
    let bv := (av * dv - 1) / cv
    let aw := az * au / ax
    let dw := dz * du / dx
    let cw := (bx * dz * cy + dx * cz) / dv
    let bw := (aw * dw - 1) / cw
    emb12 !![au, bu; cu, du] * emb13 !![av, bv; cv, dv] * emb23 !![aw, bw; cw, dw] =
      emb23 !![az, bz; cz, dz] * emb13 !![ay, by_; cy, dy] * emb12 !![ax, bx; cx, dx] := by
  intro etau sigu cu bu av dv cv bv aw dw cw bw
  have hdv : dv ≠ 0 := div_ne_zero (mul_ne_zero hdx hdy) hdu
  have hcw : cw ≠ 0 := div_ne_zero hcwn hdv
  have hdx_eq : dx = (1 + bx * cx) / ax := by rw [eq_div_iff hax]; linear_combination hdetX
  have hdy_eq : dy = (1 + by_ * cy) / ay := by rw [eq_div_iff hay]; linear_combination hdetY
  have hdz_eq : dz = (1 + bz * cz) / az := by rw [eq_div_iff haz]; linear_combination hdetZ
  have hetau_eq : etau * (ax * ay) = az * cx + ax * bz * cy := by
    simp only [etau]; field_simp
  have hsigu_eq : sigu * (dx * dy) = bx * dz - by_ * cz * dx := by
    simp only [sigu]; field_simp
  have hAu_eq : (1 - etau * sigu) * (au * du) = 1 := by
    rw [hden, inv_mul_cancel₀ (mul_ne_zero hau hdu)]
  set M := ax * dx * ay * dy - (az * cx + ax * bz * cy) * (bx * dz - by_ * cz * dx)
  have hM_eq : M * (au * du) = ax * ay * dx * dy := by
    have h1 : M = ax * ay * dx * dy * (1 - etau * sigu) := by
      simp only [M]
      linear_combination (bx * dz - by_ * cz * dx) * hetau_eq + etau * (ax * ay) * hsigu_eq
    calc M * (au * du) = ax * ay * dx * dy * ((1 - etau * sigu) * (au * du)) := by rw [h1]; ring
      _ = ax * ay * dx * dy := by rw [hAu_eq, mul_one]
  have hM0 : M ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hM_eq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hax hay) hdx) hdy hM_eq.symm
  have havdv : av * dv = M := by
    simp only [av, dv]
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hau hdu)]
    linear_combination -hM_eq
  have hbv_eq : bv = az * by_ * dx - bx * bz := by
    simp only [bv, havdv]
    rw [div_eq_iff hcv]
    simp only [M]
    rw [hdx_eq, hdy_eq, hdz_eq]; field_simp; ring
  have hawdw : aw * dw = az * dz * ay * dy / M := by
    simp only [aw, dw]
    rw [div_mul_div_comm, eq_div_iff hM0]
    calc az * au * (dz * du) / (ax * dx) * M
        = az * dz * (M * (au * du)) / (ax * dx) := by ring
      _ = az * dz * (ax * ay * dx * dy) / (ax * dx) := by rw [hM_eq]
      _ = az * dz * ay * dy := by field_simp
  have hbw_eq : bw = (ax * bz - az * by_ * cx) * dv / M := by
    have hnum : az * dz * ay * dy - M = (ax * bz - az * by_ * cx) * (bx * dz * cy + dx * cz) := by
      simp only [M]
      rw [hdx_eq, hdy_eq, hdz_eq]; field_simp; ring
    simp only [bw, hawdw, cw]
    have h1 : (az * dz * ay * dy / M - 1) / ((bx * dz * cy + dx * cz) / dv) =
        (az * dz * ay * dy - M) * dv / (M * (bx * dz * cy + dx * cz)) := by
      field_simp [hM0, hdv, hcwn]
    rw [h1, hnum]
    field_simp [hM0, hcwn]
  have h01_poly : (bx * dz - by_ * cz * dx) * az * ay +
      ax * ay * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) = ay * bx * M := by
    simp only [M]; rw [hdx_eq, hdy_eq, hdz_eq]; field_simp; ring
  have h02_poly : (bx * dz - by_ * cz * dx) * (ax * bz - az * by_ * cx) +
      ax * ay * dy * dz * (az * by_ * dx - bx * bz) = by_ * M := by
    simp only [M]; rw [hdx_eq, hdy_eq, hdz_eq]; field_simp; ring
  have h11_poly : az * ay * dx * dy +
      (az * cx + ax * bz * cy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) =
      (bz * cy * bx + az * dx) * M := by
    simp only [M]; rw [hdx_eq, hdy_eq, hdz_eq]; field_simp; ring
  have h12_poly : dx * dy * (ax * bz - az * by_ * cx) +
      (az * cx + ax * bz * cy) * dy * dz * (az * by_ * dx - bx * bz) = bz * dy * M := by
    simp only [M]; rw [hdx_eq, hdy_eq, hdz_eq]; field_simp; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
  · -- (0,0)
    simp only [av]; field_simp
  · -- (0,1)
    rw [hbv_eq]
    have h1 : (bu * aw + au * (az * by_ * dx - bx * bz) * cw) * M =
        (bx * dz - by_ * cz * dx) * az * ay +
          ax * ay * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
      simp only [bu, aw, cw, dv]
      have hterm1 : sigu * du * (az * au / ax) * M = (bx * dz - by_ * cz * dx) * az * ay := by
        calc sigu * du * (az * au / ax) * M
            = sigu * (M * (au * du)) * az / ax := by ring
          _ = sigu * (ax * ay * dx * dy) * az / ax := by rw [hM_eq]
          _ = (sigu * (dx * dy)) * az * ay := by field_simp
          _ = (bx * dz - by_ * cz * dx) * az * ay := by rw [hsigu_eq]
      have hterm2 : au * (az * by_ * dx - bx * bz) * ((bx * dz * cy + dx * cz) / (dx * dy / du)) * M =
          ax * ay * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
        calc au * (az * by_ * dx - bx * bz) * ((bx * dz * cy + dx * cz) / (dx * dy / du)) * M
            = (M * (au * du)) / (dx * dy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
                field_simp
          _ = (ax * ay * dx * dy) / (dx * dy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
                rw [hM_eq]
          _ = ax * ay * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by field_simp
      linear_combination hterm1 + hterm2
    exact mul_right_cancel₀ hM0 (h1.trans h01_poly)
  · -- (0,2)
    rw [hbv_eq, hbw_eq]
    have h1 : (bu * ((ax * bz - az * by_ * cx) * dv / M) + au * (az * by_ * dx - bx * bz) * dw) * M =
        (bx * dz - by_ * cz * dx) * (ax * bz - az * by_ * cx) +
          ax * ay * dy * dz * (az * by_ * dx - bx * bz) := by
      simp only [bu, dv, dw]
      have hterm1 : sigu * du * ((ax * bz - az * by_ * cx) * (dx * dy / du) / M) * M =
          (bx * dz - by_ * cz * dx) * (ax * bz - az * by_ * cx) := by
        have : sigu * du * ((ax * bz - az * by_ * cx) * (dx * dy / du) / M) * M =
            (sigu * (dx * dy)) * (ax * bz - az * by_ * cx) := by field_simp
        rw [this, hsigu_eq]
      have hterm2 : au * (az * by_ * dx - bx * bz) * (dz * du / dx) * M =
          ax * ay * dy * dz * (az * by_ * dx - bx * bz) := by
        calc au * (az * by_ * dx - bx * bz) * (dz * du / dx) * M
            = (M * (au * du)) / dx * dz * (az * by_ * dx - bx * bz) := by field_simp
          _ = (ax * ay * dx * dy) / dx * dz * (az * by_ * dx - bx * bz) := by rw [hM_eq]
          _ = ax * ay * dy * dz * (az * by_ * dx - bx * bz) := by field_simp
      linear_combination hterm1 + hterm2
    exact mul_right_cancel₀ hM0 (h1.trans h02_poly)
  · -- (1,0)
    simp only [cu, av]
    have h1 : etau * au * (ax * ay / au) = etau * (ax * ay) := by field_simp
    rw [h1, hetau_eq]; ring
  · -- (1,1)
    rw [hbv_eq]
    have h1 : (du * aw + cu * (az * by_ * dx - bx * bz) * cw) * M =
        az * ay * dx * dy +
          (az * cx + ax * bz * cy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
      simp only [aw, cu, cw, dv]
      have hterm1 : du * (az * au / ax) * M = az * ay * dx * dy := by
        calc du * (az * au / ax) * M = (M * (au * du)) * az / ax := by ring
          _ = (ax * ay * dx * dy) * az / ax := by rw [hM_eq]
          _ = az * ay * dx * dy := by field_simp
      have hterm2 : etau * au * (az * by_ * dx - bx * bz) * ((bx * dz * cy + dx * cz) / (dx * dy / du)) * M =
          (az * cx + ax * bz * cy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
        calc etau * au * (az * by_ * dx - bx * bz) * ((bx * dz * cy + dx * cz) / (dx * dy / du)) * M
            = etau * (M * (au * du)) / (dx * dy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
                field_simp
          _ = etau * (ax * ay * dx * dy) / (dx * dy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
                rw [hM_eq]
          _ = (etau * (ax * ay)) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
                field_simp
          _ = (az * cx + ax * bz * cy) * (az * by_ * dx - bx * bz) * (bx * dz * cy + dx * cz) := by
                rw [hetau_eq]
      linear_combination hterm1 + hterm2
    exact mul_right_cancel₀ hM0 (h1.trans h11_poly)
  · -- (1,2)
    rw [hbv_eq, hbw_eq]
    have h1 : (du * ((ax * bz - az * by_ * cx) * dv / M) + cu * (az * by_ * dx - bx * bz) * dw) * M =
        dx * dy * (ax * bz - az * by_ * cx) +
          (az * cx + ax * bz * cy) * dy * dz * (az * by_ * dx - bx * bz) := by
      simp only [cu, dv, dw]
      have hterm1 : du * ((ax * bz - az * by_ * cx) * (dx * dy / du) / M) * M =
          dx * dy * (ax * bz - az * by_ * cx) := by field_simp
      have hterm2 : etau * au * (az * by_ * dx - bx * bz) * (dz * du / dx) * M =
          (az * cx + ax * bz * cy) * dy * dz * (az * by_ * dx - bx * bz) := by
        calc etau * au * (az * by_ * dx - bx * bz) * (dz * du / dx) * M
            = etau * (M * (au * du)) / dx * dz * (az * by_ * dx - bx * bz) := by field_simp
          _ = etau * (ax * ay * dx * dy) / dx * dz * (az * by_ * dx - bx * bz) := by rw [hM_eq]
          _ = (etau * (ax * ay)) * dy * dz * (az * by_ * dx - bx * bz) := by field_simp
          _ = (az * cx + ax * bz * cy) * dy * dz * (az * by_ * dx - bx * bz) := by rw [hetau_eq]
      linear_combination hterm1 + hterm2
    exact mul_right_cancel₀ hM0 (h1.trans h12_poly)
  · -- (2,0)
    simp only [cv]; ring
  · -- (2,1)
    simp only [cw]; rw [mul_div_cancel₀ _ hdv]; ring
  · -- (2,2)
    simp only [dv, dw]; field_simp

/-- **Existence of the output on `xpDomain`.** -/
theorem xp_local_of_domain {p : ℕ} [Fact p.Prime] [CharP K p]
    {pthRoot : K → K} (hroot : ∀ s, pthRoot s ^ p = s)
    {q : Triple (Kˣ × Kˣ)} (hq : xpDomain p q) :
    LocalEquation (xpBlock p) q (xpLocalMap p pthRoot q) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  obtain ⟨hden, hsig, hcv, hcwn, hbvnum, hbwnum⟩ := hq
  set au := pthRoot (xpDenom p q)⁻¹
  have hau_p : au ^ p = (xpDenom p q)⁻¹ := hroot _
  have hau : au ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at hau_p
    exact inv_ne_zero hden hau_p.symm
  have hdu : au ^ (p - 1) ≠ 0 := pow_ne_zero _ hau
  have hbu : xpSigU p q * au ^ (p - 1) ≠ 0 := mul_ne_zero hsig hdu
  set av := (q.1.1 : K) * (q.2.1.1 : K) / au
  have hav : av ≠ 0 := div_ne_zero (mul_ne_zero q.1.1.ne_zero q.2.1.1.ne_zero) hau
  have hav_p : av ^ p = (q.1.1 : K) ^ p * (q.2.1.1 : K) ^ p * xpDenom p q := by
    simp only [av, div_pow, mul_pow, hau_p, div_inv_eq_mul]
  have hbv : (av ^ p - 1) / xpCv p q ≠ 0 := div_ne_zero (by rwa [hav_p]) hcv
  set aw := (q.2.2.1 : K) * au / (q.1.1 : K)
  have haw : aw ≠ 0 := div_ne_zero (mul_ne_zero q.2.2.1.ne_zero hau) q.1.1.ne_zero
  have haw_p : aw ^ p = (q.2.2.1 : K) ^ p / ((q.1.1 : K) ^ p * xpDenom p q) := by
    simp only [aw, div_pow, mul_pow, hau_p]; field_simp
  have hcw : xpCwNum p q / av ^ (p - 1) ≠ 0 := div_ne_zero hcwn (pow_ne_zero _ hav)
  have hbw_num : aw ^ p - 1 ≠ 0 := by
    rw [haw_p, sub_ne_zero]
    intro h1
    apply hbwnum
    have hmul : (q.1.1 : K) ^ p * xpDenom p q ≠ 0 := mul_ne_zero (pow_ne_zero _ q.1.1.ne_zero) hden
    rw [div_eq_one_iff_eq hmul] at h1
    exact sub_eq_zero.mpr h1
  have hbw : (aw ^ p - 1) / (xpCwNum p q / av ^ (p - 1)) ≠ 0 := div_ne_zero hbw_num hcw
  have hdet_blk (z : Kˣ × Kˣ) : (z.1 : K) * xpD p z - (z.2 : K) * xpC p z = 1 := by
    simp only [xpD, xpC, mul_pow_pred hp]; field_simp [z.2.ne_zero]; ring
  have hden_eq : 1 - ((q.2.2.1 : K) / (q.2.1.1 : K) * (xpC p q.1 / (q.1.1 : K)) +
      (q.2.2.2 : K) * xpC p q.2.1 / (q.2.1.1 : K)) *
      ((xpD p q.2.2 / xpD p q.2.1) * ((q.1.2 : K) / xpD p q.1) -
        (q.2.1.2 : K) * xpC p q.2.2 / xpD p q.2.1) = (au * au ^ (p - 1))⁻¹ := by
    rw [mul_pow_pred hp, hau_p, inv_inv]; rfl
  have huniv := sl2_universal_local
    (ax := (q.1.1 : K)) (bx := (q.1.2 : K)) (cx := xpC p q.1) (dx := xpD p q.1)
    (ay := (q.2.1.1 : K)) (by_ := (q.2.1.2 : K)) (cy := xpC p q.2.1) (dy := xpD p q.2.1)
    (az := (q.2.2.1 : K)) (bz := (q.2.2.2 : K)) (cz := xpC p q.2.2) (dz := xpD p q.2.2)
    (au := au) (du := au ^ (p - 1))
    q.1.1.ne_zero (pow_ne_zero _ q.1.1.ne_zero)
    q.2.1.1.ne_zero (pow_ne_zero _ q.2.1.1.ne_zero)
    q.2.2.1.ne_zero (pow_ne_zero _ q.2.2.1.ne_zero)
    hau hdu (hdet_blk q.1) (hdet_blk q.2.1) (hdet_blk q.2.2) hden_eq hcv hcwn
  have hdv_eq : av ^ (p - 1) = xpD p q.1 * xpD p q.2.1 / au ^ (p - 1) := by
    rw [pow_pred_eq_div hp hav, hav_p, xpD, xpD, pow_pred_eq_div hp q.1.1.ne_zero,
      pow_pred_eq_div hp q.2.1.1.ne_zero, pow_pred_eq_div hp hau, hau_p]
    simp only [av]; field_simp
  have hdw_eq : aw ^ (p - 1) = xpD p q.2.2 * au ^ (p - 1) / xpD p q.1 := by
    rw [pow_pred_eq_div hp haw, haw_p, xpD, xpD, pow_pred_eq_div hp q.1.1.ne_zero,
      pow_pred_eq_div hp q.2.2.1.ne_zero, pow_pred_eq_div hp hau, hau_p]
    simp only [aw]; field_simp
  have hcu_eq : (au ^ p - 1) / (xpSigU p q * au ^ (p - 1)) = xpEtaU p q * au := by
    rw [hau_p, pow_pred_eq_div hp hau, hau_p]
    have hden' : 1 - xpEtaU p q * xpSigU p q ≠ 0 := hden
    have h1 : (xpDenom p q)⁻¹ - 1 = xpEtaU p q * xpSigU p q * (xpDenom p q)⁻¹ := by
      simp only [xpDenom]; field_simp [hden']; ring
    rw [h1]; field_simp
  have hav_prod : av * (xpD p q.1 * xpD p q.2.1 / au ^ (p - 1)) = av ^ p := by
    rw [← hdv_eq, mul_pow_pred hp]
  have haw_prod : aw * (xpD p q.2.2 * au ^ (p - 1) / xpD p q.1) = aw ^ p := by
    rw [← hdw_eq, mul_pow_pred hp]
  have h1 : xpBlock p (xpLocalMap p pthRoot q).1 =
      !![au, xpSigU p q * au ^ (p - 1); xpEtaU p q * au, au ^ (p - 1)] := by
    dsimp only [xpLocalMap]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xpBlock, mkUnit_val hau, mkUnit_val hbu, au, hcu_eq]
  have h2 : xpBlock p (xpLocalMap p pthRoot q).2.1 =
      !![av, (av * (xpD p q.1 * xpD p q.2.1 / au ^ (p - 1)) - 1) / xpCv p q;
        xpCv p q, xpD p q.1 * xpD p q.2.1 / au ^ (p - 1)] := by
    dsimp only [xpLocalMap]
    ext i j
    have hcv' : (av ^ p - 1) / ((av ^ p - 1) / xpCv p q) = xpCv p q :=
      div_div_cancel₀ (by rwa [hav_p])
    fin_cases i <;> fin_cases j <;>
      simp [xpBlock, mkUnit_val hav, mkUnit_val hbv, au, av, hdv_eq, hcv', hav_prod]
  have h3 : xpBlock p (xpLocalMap p pthRoot q).2.2 =
      !![aw, (aw * (xpD p q.2.2 * au ^ (p - 1) / xpD p q.1) - 1) /
          (xpCwNum p q / (xpD p q.1 * xpD p q.2.1 / au ^ (p - 1)));
        xpCwNum p q / (xpD p q.1 * xpD p q.2.1 / au ^ (p - 1)),
        xpD p q.2.2 * au ^ (p - 1) / xpD p q.1] := by
    dsimp only [xpLocalMap]
    change xpBlock p (mkUnit aw, mkUnit ((aw ^ p - 1) / (xpCwNum p q / av ^ (p - 1)))) = _
    have hcw' : (aw ^ p - 1) / ((aw ^ p - 1) / (xpCwNum p q / av ^ (p - 1))) =
        xpCwNum p q / av ^ (p - 1) := div_div_cancel₀ hbw_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xpBlock]
    · exact mkUnit_val haw
    · rw [mkUnit_val hbw, hdv_eq, haw_prod]
    · rw [mkUnit_val haw, mkUnit_val hbw, hcw', hdv_eq]
    · rw [mkUnit_val haw, hdw_eq]
  unfold LocalEquation
  rw [h1, h2, h3]
  exact huniv

/-- **Uniqueness of the output on `xpDomain` in characteristic `p`.** -/
theorem xp_eq_localMap {p : ℕ} [Fact p.Prime] [CharP K p]
    {pthRoot : K → K} (hroot : ∀ s, pthRoot s ^ p = s)
    {q q' : Triple (Kˣ × Kˣ)} (hq : xpDomain p q)
    (h : LocalEquation (xpBlock p) q q') : q' = xpLocalMap p pthRoot q := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  obtain ⟨hden, hsig, hcv, hcwn, hbvnum, hbwnum⟩ := hq
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e02 := congrFun (congrFun h 0) 2
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  have e12 := congrFun (congrFun h 1) 2
  have e20 := congrFun (congrFun h 2) 0
  have e21 := congrFun (congrFun h 2) 1
  have e22 := congrFun (congrFun h 2) 2
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, xpBlock] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  -- Step 1: column direction `c_u / a_u = xpEtaU`
  have heta : xpC p u / (u.1 : K) = xpEtaU p (x, y, z) := by
    have hau := u.1.ne_zero
    have hav := v.1.ne_zero
    have hax := x.1.ne_zero
    have hay := y.1.ne_zero
    simp only [xpEtaU, xpC]
    have hmul : (((u.1 : K) ^ p - 1) / (u.2 : K)) * (v.1 : K) =
        (z.2 : K) * (((y.1 : K) ^ p - 1) / (y.2 : K)) * (x.1 : K) +
          (z.1 : K) * (((x.1 : K) ^ p - 1) / (x.2 : K)) := by linear_combination e10
    have h00 : (u.1 : K) * (v.1 : K) = (y.1 : K) * (x.1 : K) := e00
    have hclr : (((u.1 : K) ^ p - 1) / (u.2 : K)) * ((y.1 : K) * (x.1 : K)) =
        (u.1 : K) * ((z.2 : K) * (((y.1 : K) ^ p - 1) / (y.2 : K)) * (x.1 : K) +
          (z.1 : K) * (((x.1 : K) ^ p - 1) / (x.2 : K))) := by
      have : (((u.1 : K) ^ p - 1) / (u.2 : K)) * ((y.1 : K) * (x.1 : K)) * (v.1 : K) =
          (u.1 : K) * ((z.2 : K) * (((y.1 : K) ^ p - 1) / (y.2 : K)) * (x.1 : K) +
            (z.1 : K) * (((x.1 : K) ^ p - 1) / (x.2 : K))) * (v.1 : K) := by
        linear_combination (y.1 : K) * (x.1 : K) * hmul -
          ((z.2 : K) * (((y.1 : K) ^ p - 1) / (y.2 : K)) * (x.1 : K) +
            (z.1 : K) * (((x.1 : K) ^ p - 1) / (x.2 : K))) * h00
      exact mul_right_cancel₀ hav this
    have hxu := x.2.ne_zero; have hyu := y.2.ne_zero; have huu := u.2.ne_zero
    field_simp at hclr ⊢
    linear_combination hclr
  -- Step 2: column direction `b_u / d_u = xpSigU`
  have hsig_eq : (u.2 : K) / xpD p u = xpSigU p (x, y, z) := by
    have hdetW : (w.1 : K) * (w.1 : K) ^ (p - 1) - (w.2 : K) * (((w.1 : K) ^ p - 1) / (w.2 : K)) = 1 := by
      rw [mul_pow_pred hp]; field_simp [w.2.ne_zero]; ring
    have hdetY : (y.1 : K) * (y.1 : K) ^ (p - 1) - (y.2 : K) * (((y.1 : K) ^ p - 1) / (y.2 : K)) = 1 := by
      rw [mul_pow_pred hp]; field_simp [y.2.ne_zero]; ring
    have hdetZ : (z.1 : K) * (z.1 : K) ^ (p - 1) - (z.2 : K) * (((z.1 : K) ^ p - 1) / (z.2 : K)) = 1 := by
      rw [mul_pow_pred hp]; field_simp [z.2.ne_zero]; ring
    have hN : (u.2 : K) * (v.1 : K) ^ (p - 1) =
        (z.1 : K) ^ (p - 1) * (x.2 : K) - (y.2 : K) * (((z.1 : K) ^ p - 1) / (z.2 : K)) * (x.1 : K) ^ (p - 1) := by
      have h1 : (u.2 : K) * (v.1 : K) ^ (p - 1) *
          ((w.1 : K) * (w.1 : K) ^ (p - 1) - (w.2 : K) * (((w.1 : K) ^ p - 1) / (w.2 : K))) =
          ((y.1 : K) * (y.1 : K) ^ (p - 1) - (y.2 : K) * (((y.1 : K) ^ p - 1) / (y.2 : K))) *
            ((z.1 : K) ^ (p - 1) * (x.2 : K)) -
            (y.2 : K) * (((z.1 : K) ^ p - 1) / (z.2 : K)) * (x.1 : K) ^ (p - 1) := by
        linear_combination (v.1 : K) ^ (p - 1) * (w.1 : K) ^ (p - 1) * e01 -
          (v.1 : K) ^ (p - 1) * (((w.1 : K) ^ p - 1) / (w.2 : K)) * e02 +
          ((y.1 : K) * (x.2 : K)) * e22 - (y.2 : K) * e21
      rw [hdetW, hdetY, mul_one, one_mul] at h1
      exact h1
    have hD : (u.1 : K) ^ (p - 1) * (v.1 : K) ^ (p - 1) = (y.1 : K) ^ (p - 1) * (x.1 : K) ^ (p - 1) := by
      have h1 : (u.1 : K) ^ (p - 1) * (v.1 : K) ^ (p - 1) *
          ((w.1 : K) * (w.1 : K) ^ (p - 1) - (w.2 : K) * (((w.1 : K) ^ p - 1) / (w.2 : K))) =
          ((z.1 : K) * (z.1 : K) ^ (p - 1) - (z.2 : K) * (((z.1 : K) ^ p - 1) / (z.2 : K))) *
            ((y.1 : K) ^ (p - 1) * (x.1 : K) ^ (p - 1)) := by
        linear_combination (v.1 : K) ^ (p - 1) * (w.1 : K) ^ (p - 1) * e11 -
          (v.1 : K) ^ (p - 1) * (((w.1 : K) ^ p - 1) / (w.2 : K)) * e12 +
          ((z.2 : K) * (((y.1 : K) ^ p - 1) / (y.2 : K)) * (x.2 : K) + (z.1 : K) * (x.1 : K) ^ (p - 1)) * e22 -
          ((z.2 : K) * (y.1 : K) ^ (p - 1)) * e21
      rw [hdetW, hdetZ, mul_one, one_mul] at h1
      exact h1
    have hdu : (u.1 : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ u.1.ne_zero
    have hdv : (v.1 : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ v.1.ne_zero
    have hdx : (x.1 : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ x.1.ne_zero
    have hdy : (y.1 : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ y.1.ne_zero
    have hclr : (u.2 : K) * ((y.1 : K) ^ (p - 1) * (x.1 : K) ^ (p - 1)) =
        (u.1 : K) ^ (p - 1) * ((z.1 : K) ^ (p - 1) * (x.2 : K) -
          (y.2 : K) * (((z.1 : K) ^ p - 1) / (z.2 : K)) * (x.1 : K) ^ (p - 1)) := by
      have : (u.2 : K) * ((y.1 : K) ^ (p - 1) * (x.1 : K) ^ (p - 1)) * (v.1 : K) ^ (p - 1) =
          (u.1 : K) ^ (p - 1) * ((z.1 : K) ^ (p - 1) * (x.2 : K) -
            (y.2 : K) * (((z.1 : K) ^ p - 1) / (z.2 : K)) * (x.1 : K) ^ (p - 1)) * (v.1 : K) ^ (p - 1) := by
        linear_combination (y.1 : K) ^ (p - 1) * (x.1 : K) ^ (p - 1) * hN -
          ((z.1 : K) ^ (p - 1) * (x.2 : K) -
            (y.2 : K) * (((z.1 : K) ^ p - 1) / (z.2 : K)) * (x.1 : K) ^ (p - 1)) * hD
      exact mul_right_cancel₀ hdv this
    have hzu := z.2.ne_zero
    simp only [xpSigU, xpD, xpC]
    field_simp at hclr ⊢
    linear_combination hclr
  -- Step 3: `a_u^p = (xpDenom p (x, y, z))⁻¹`, hence `a_u` is unique by Frobenius injectivity!
  have hau_p : (u.1 : K) ^ p = (xpDenom p (x, y, z))⁻¹ := by
    have hprod : xpEtaU p (x, y, z) * xpSigU p (x, y, z) = 1 - ((u.1 : K) ^ p)⁻¹ := by
      rw [← heta, ← hsig_eq]
      simp only [xpC, xpD]
      have hu0 := u.1.ne_zero
      have hbu0 := u.2.ne_zero
      have hdu0 : (u.1 : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ hu0
      have hmul : (u.1 : K) * (u.1 : K) ^ (p - 1) = (u.1 : K) ^ p := mul_pow_pred hp _
      field_simp
      rw [← hmul]
      ring
    have hden_eq : xpDenom p (x, y, z) = ((u.1 : K) ^ p)⁻¹ := by
      simp only [xpDenom, hprod]; ring
    rw [hden_eq, inv_inv]
  set au := pthRoot (xpDenom p (x, y, z))⁻¹
  have hau_eq : (u.1 : K) = au :=
    frobenius_inj K p (by simpa [frobenius_def, au, hroot] using hau_p)
  have hbu_eq : (u.2 : K) = xpSigU p (x, y, z) * au ^ (p - 1) := by
    rw [← hau_eq, ← hsig_eq, xpD, div_mul_cancel₀ _ (pow_ne_zero _ u.1.ne_zero)]
  have hau0 : au ≠ 0 := hau_eq ▸ u.1.ne_zero
  have hbu0 : xpSigU p (x, y, z) * au ^ (p - 1) ≠ 0 := hbu_eq ▸ u.2.ne_zero
  -- Step 4: `v` is uniquely determined!
  set av := (x.1 : K) * (y.1 : K) / au
  have hav_eq : (v.1 : K) = av := by
    rw [eq_div_iff hau0, ← hau_eq, mul_comm]; exact e00.trans (mul_comm _ _)
  have hcv_eq : ((v.1 : K) ^ p - 1) / (v.2 : K) = xpCv p (x, y, z) := by
    simp only [xpCv, xpC, xpD]; linear_combination e20
  have hbv_eq : (v.2 : K) = (av ^ p - 1) / xpCv p (x, y, z) := by
    rw [← hav_eq, ← hcv_eq, eq_div_iff (hcv_eq.symm ▸ hcv)]
    exact mul_div_cancel₀ _ v.2.ne_zero
  have hav0 : av ≠ 0 := hav_eq ▸ v.1.ne_zero
  have hbv0 : (av ^ p - 1) / xpCv p (x, y, z) ≠ 0 := hbv_eq ▸ v.2.ne_zero
  -- Step 5: `w` is uniquely determined!
  have hcw_eq : ((w.1 : K) ^ p - 1) / (w.2 : K) = xpCwNum p (x, y, z) / av ^ (p - 1) := by
    rw [eq_div_iff (pow_ne_zero _ hav0), ← hav_eq, mul_comm]
    simp only [xpCwNum, xpC, xpD]; linear_combination e21
  have hsol := xp_local_of_domain hroot ⟨hden, hsig, hcv, hcwn, hbvnum, hbwnum⟩
  have e01' := congrFun (congrFun hsol 0) 1
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, xpBlock] at e01'
  set aw := (z.1 : K) * au / (x.1 : K)
  have haw0 : aw ≠ 0 := div_ne_zero (mul_ne_zero z.1.ne_zero hau0) x.1.ne_zero
  have hbw_ne : (aw ^ p - 1) / (xpCwNum p (x, y, z) / av ^ (p - 1)) ≠ 0 := by
    refine div_ne_zero ?_ (div_ne_zero hcwn (pow_ne_zero _ hav0))
    have haw_p : aw ^ p = (z.1 : K) ^ p / ((x.1 : K) ^ p * xpDenom p (x, y, z)) := by
      simp only [aw, div_pow, mul_pow]
      rw [show au ^ p = (xpDenom p (x, y, z))⁻¹ from hroot _]
      field_simp
    rw [haw_p, sub_ne_zero]
    intro h1
    apply hbwnum
    have hmul : (x.1 : K) ^ p * xpDenom p (x, y, z) ≠ 0 := mul_ne_zero (pow_ne_zero _ x.1.ne_zero) hden
    rw [div_eq_one_iff_eq hmul] at h1
    exact sub_eq_zero.mpr h1
  have haw_eq : (w.1 : K) = aw := by
    have hcw' : (aw ^ p - 1) / ((aw ^ p - 1) / (xpCwNum p (x, y, z) / av ^ (p - 1))) =
        xpCwNum p (x, y, z) / av ^ (p - 1) := by
      rw [div_div_cancel₀]
      intro h0
      exact hbw_ne (by rw [h0, zero_div])
    dsimp only [xpLocalMap] at e01'
    change (mkUnit (xpSigU p (x, y, z) * au ^ (p - 1)) : K) * (mkUnit aw : K) +
        (mkUnit au : K) * (mkUnit ((av ^ p - 1) / xpCv p (x, y, z)) : K) *
          (((mkUnit aw : K) ^ p - 1) / (mkUnit ((aw ^ p - 1) / (xpCwNum p (x, y, z) / av ^ (p - 1))) : K)) =
        (y.1 : K) * (x.2 : K) at e01'
    rw [mkUnit_val hau0, mkUnit_val hbu0, mkUnit_val hbv0,
      mkUnit_val haw0, mkUnit_val hbw_ne, hcw'] at e01'
    have hdiff : (u.2 : K) * ((w.1 : K) - aw) = 0 := by
      rw [← hbu_eq, ← hau_eq] at e01'
      rw [hbv_eq, hcw_eq] at e01
      linear_combination e01 - e01'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left u.2.ne_zero)
  have hbw_eq : (w.2 : K) = (aw ^ p - 1) / (xpCwNum p (x, y, z) / av ^ (p - 1)) := by
    rw [← haw_eq, ← hcw_eq, eq_div_iff (hcw_eq.symm ▸ div_ne_zero hcwn (pow_ne_zero _ hav0))]
    exact mul_div_cancel₀ _ w.2.ne_zero
  have hu_eq : u = (mkUnit au, mkUnit (xpSigU p (x, y, z) * au ^ (p - 1))) :=
    Prod.ext (Units.ext (by rw [mkUnit_val hau0]; exact hau_eq))
      (Units.ext (by rw [mkUnit_val hbu0]; exact hbu_eq))
  have hv_eq : v = (mkUnit av, mkUnit ((av ^ p - 1) / xpCv p (x, y, z))) :=
    Prod.ext (Units.ext (by rw [mkUnit_val hav0]; exact hav_eq))
      (Units.ext (by rw [mkUnit_val hbv0]; exact hbv_eq))
  have hw_eq : w = (mkUnit aw, mkUnit ((aw ^ p - 1) / (xpCwNum p (x, y, z) / av ^ (p - 1)))) :=
    Prod.ext (Units.ext (by rw [mkUnit_val haw0]; exact haw_eq))
      (Units.ext (by rw [mkUnit_val hbw_ne]; exact hbw_eq))
  exact Prod.ext hu_eq (Prod.ext hv_eq hw_eq)

/-- **Exact local iff for `X_p` on `xpDomain`.** -/
theorem xp_local_iff {p : ℕ} [Fact p.Prime] [CharP K p]
    {pthRoot : K → K} (hroot : ∀ s, pthRoot s ^ p = s)
    {q : Triple (Kˣ × Kˣ)} (hq : xpDomain p q) (q' : Triple (Kˣ × Kˣ)) :
    LocalEquation (xpBlock p) q q' ↔ q' = xpLocalMap p pthRoot q :=
  ⟨xp_eq_localMap hroot hq, fun he ↦ he ▸ xp_local_of_domain hroot hq⟩

/-- **The tetrahedron equation holds for `xpLocalMap` on the path domain.** -/
theorem xp_paths_eq {p : ℕ} [Fact p.Prime] [CharP K p]
    {pthRoot : K → K} (hroot : ∀ s, pthRoot s ^ p = s)
    (s : State (Kˣ × Kˣ))
    (hs : PathsDomain (xpLocalMap p pthRoot) (xpDomain p) s) :
    leftPath (xpLocalMap p pthRoot) s = rightPath (xpLocalMap p pthRoot) s := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine paths_eq_of_rightRigidAt (xpBlock p) (xpLocalMap p pthRoot) (xpDomain p)
    (fun q hq ↦ xp_local_iff hroot hq) s hs ?_
    (fun i ↦ by rw [xpBlock_det hp]; exact one_ne_zero)
    (fun i ↦ xpBlock_rightRigidAt _)
  refine ⟨fun i ↦ by rw [labels, xpBlock_det hp]; exact one_ne_zero,
    (leftPath (xpLocalMap p pthRoot) s 1).1.ne_zero,
    pow_ne_zero _ (leftPath (xpLocalMap p pthRoot) s 1).1.ne_zero,
    (leftPath (xpLocalMap p pthRoot) s 3).1.ne_zero,
    pow_ne_zero _ (leftPath (xpLocalMap p pthRoot) s 3).1.ne_zero,
    (leftPath (xpLocalMap p pthRoot) s 4).1.ne_zero,
    pow_ne_zero _ (leftPath (xpLocalMap p pthRoot) s 4).1.ne_zero⟩

/-- Transpose symmetry of `X_p`: swapping `b` and `c` sends `xpBlock p (a, b)` to its transpose. -/
noncomputable def xpSwap (p : ℕ) (x : Kˣ × Kˣ) : Kˣ × Kˣ :=
  (x.1, mkUnit (xpC p x))

theorem xpBlock_transpose {p : ℕ} (x : Kˣ × Kˣ) (hc : xpC p x ≠ 0) :
    (xpBlock p x)ᵀ = xpBlock p (xpSwap p x) := by
  ext i j
  have h1 : ((x.1 : K) ^ p - 1) / xpC p x = (x.2 : K) := by
    simp only [xpC] at hc ⊢
    have hnum : (x.1 : K) ^ p - 1 ≠ 0 := fun h0 ↦ hc (by rw [h0, zero_div])
    rw [div_div_cancel₀ hnum]
  fin_cases i <;> fin_cases j <;> simp [xpBlock, xpSwap, xpC]
  · exact (mkUnit_val hc).symm
  · simp only [xpC] at hc h1; rw [mkUnit_val hc]; exact h1.symm

/-! #### Refutation of `thm:coldir(ii)`: `γ` is NOT birational on `X_p` in char `p` -/

/-- The column-direction map `γ(a, b) = (c/a, b/d)` on the chart of `X_p`. -/
def xpGamma (p : ℕ) (a b : K) : Fin 2 → K :=
  ![((a ^ p - 1) / b) / a, b / a ^ (p - 1)]

/-- Fast helper: specializing the first variable of a 2-variable polynomial via `finSuccEquiv`. -/
private theorem map_finSuccEquiv_swap [Infinite K] (F : MvPolynomial (Fin 2) K) (a : K) :
    ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F)).map
        (MvPolynomial.eval (fun _ : Fin 1 ↦ a)) =
      MvPolynomial.aeval ![Polynomial.C a, Polynomial.X] F := by
  refine Polynomial.funext fun y ↦ ?_
  have h1 : Polynomial.eval y (((MvPolynomial.finSuccEquiv K 1)
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F)).map
      (MvPolynomial.eval (fun _ : Fin 1 ↦ a))) =
      MvPolynomial.eval (Fin.cons y (fun _ : Fin 1 ↦ a))
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F) :=
    (MvPolynomial.eval_eq_eval_mv_eval' (s := fun _ : Fin 1 ↦ a) (y := y) _).symm
  rw [h1, MvPolynomial.eval_rename]
  have harg : (Fin.cons y (fun _ : Fin 1 ↦ a) ∘ Equiv.swap (0 : Fin 2) 1) = ![a, y] := by
    funext i; fin_cases i <;> rfl
  rw [harg]
  have hcomp : (Polynomial.evalRingHom y).comp
      (MvPolynomial.aeval (R := K) ![Polynomial.C a, Polynomial.X]).toRingHom =
      MvPolynomial.eval ![a, y] := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
    fin_cases i <;> simp
  exact (RingHom.congr_fun hcomp F).symm

/-- **Refutation of `thm:coldir(ii)` in every positive characteristic `p > 0`.**
On the off-hyperplane irreducible surface `X_p`, the coordinate `a` is **not** a rational
function of the column-direction map `γ = (c/a, b/d)` (on any nonempty Zariski-open subset of
the chart). In particular `γ : X_p → 𝔸²` is purely inseparable of degree `p`, not birational,
even though `X_p` has a unique local output and input and is pointwise rigid on both sides. -/
theorem xp_gamma_not_birational {p : ℕ} [Fact p.Prime] [CharP K p] [Infinite K] :
    ¬ ∃ (N D E : MvPolynomial (Fin 2) K), D ≠ 0 ∧ E ≠ 0 ∧
      ∀ a b : K, a ≠ 0 → b ≠ 0 → MvPolynomial.eval ![a, b] E ≠ 0 →
        a * MvPolynomial.eval (xpGamma p a b) D = MvPolynomial.eval (xpGamma p a b) N := by
  classical
  rintro ⟨N, D, E, hD, hE, hrat⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := by omega
  have hex : ∃ η₀ : K, η₀ ≠ 0 ∧
      (MvPolynomial.aeval ![Polynomial.C η₀, Polynomial.X] D ≠ 0) ∧
      ∃ t₀ : K, t₀ ≠ 0 ∧ t₀ ^ p ≠ 1 ∧ MvPolynomial.eval ![t₀, (t₀ ^ p - 1) / (η₀ * t₀)] E ≠ 0 := by
    let Dswap := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) D
    have hDs : Dswap ≠ 0 := fun h0 ↦ hD (MvPolynomial.rename_injective _ (Equiv.swap _ _).injective
      (by rw [map_zero]; exact h0))
    let Q := MvPolynomial.finSuccEquiv K 1 Dswap
    have hQ : Q ≠ 0 := fun h0 ↦ hDs ((MvPolynomial.finSuccEquiv K 1).injective (by rw [map_zero]; exact h0))
    let lc : K[X] := MvPolynomial.aeval (fun _ ↦ Polynomial.X) Q.leadingCoeff
    have hlc : lc ≠ 0 := by
      intro h0
      apply Polynomial.leadingCoeff_ne_zero.mpr hQ
      refine MvPolynomial.funext fun v ↦ ?_
      have hv := congrArg (Polynomial.eval (v 0)) h0
      simp only [lc, Polynomial.eval_zero] at hv
      have hev : Polynomial.eval (v 0) (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) Q.leadingCoeff) =
          MvPolynomial.eval v Q.leadingCoeff := by
        have hcomp : (Polynomial.evalRingHom (v 0)).comp
            (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))).toRingHom =
            MvPolynomial.eval v :=
          MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by fin_cases i; simp)
        exact RingHom.congr_fun hcomp Q.leadingCoeff
      rw [hev] at hv
      simpa using hv
    let Eswap := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E
    have hEs : Eswap ≠ 0 := fun h0 ↦ hE (MvPolynomial.rename_injective _ (Equiv.swap _ _).injective
      (by rw [map_zero]; exact h0))
    let E' := MvPolynomial.finSuccEquiv K 1 Eswap
    have hE' : E' ≠ 0 := fun h0 ↦ hEs ((MvPolynomial.finSuccEquiv K 1).injective (by rw [map_zero]; exact h0))
    let lcE : K[X] := MvPolynomial.aeval (fun _ ↦ Polynomial.X) E'.leadingCoeff
    have hlcE : lcE ≠ 0 := by
      intro h0
      apply Polynomial.leadingCoeff_ne_zero.mpr hE'
      refine MvPolynomial.funext fun v ↦ ?_
      have hv := congrArg (Polynomial.eval (v 0)) h0
      simp only [lcE, Polynomial.eval_zero] at hv
      have hev : Polynomial.eval (v 0) (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) E'.leadingCoeff) =
          MvPolynomial.eval v E'.leadingCoeff := by
        have hcomp : (Polynomial.evalRingHom (v 0)).comp
            (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))).toRingHom =
            MvPolynomial.eval v :=
          MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by fin_cases i; simp)
        exact RingHom.congr_fun hcomp E'.leadingCoeff
      rw [hev] at hv
      simpa using hv
    obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset ({0, 1} ∪ lcE.roots.toFinset : Finset K)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset,
      Polynomial.mem_roots hlcE, not_or] at ht₀
    have ht₀0 : t₀ ≠ 0 := ht₀.1.1
    have ht₀p : t₀ ^ p ≠ 1 := fun h1 ↦ ht₀.1.2 (frobenius_inj K p (by simpa [frobenius_def, one_pow] using h1))
    let Et₀ : K[X] := MvPolynomial.aeval ![Polynomial.C t₀, Polynomial.X] E
    have hEt₀ : Et₀ ≠ 0 := by
      intro h0
      apply ht₀.2
      have hmap : E'.map (MvPolynomial.eval (fun _ : Fin 1 ↦ t₀)) = Et₀ :=
        map_finSuccEquiv_swap E t₀
      have hcoeff := congrArg (fun f ↦ f.coeff E'.natDegree) (hmap.trans h0)
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
      have hev : Polynomial.eval t₀ lcE = MvPolynomial.eval (fun _ : Fin 1 ↦ t₀) E'.leadingCoeff := by
        have hcomp : (Polynomial.evalRingHom t₀).comp
            (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))).toRingHom =
            MvPolynomial.eval (fun _ : Fin 1 ↦ t₀) :=
          MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp)
        exact RingHom.congr_fun hcomp E'.leadingCoeff
      rw [Polynomial.IsRoot.def, hev]
      exact hcoeff
    let badB : Finset K := {0} ∪ Et₀.roots.toFinset ∪
      lc.roots.toFinset.image (fun η ↦ (t₀ ^ p - 1) / (t₀ * η))
    obtain ⟨b₀, hb₀⟩ := Infinite.exists_notMem_finset badB
    simp only [badB, Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset,
      Polynomial.mem_roots hEt₀, Finset.mem_image, Polynomial.mem_roots hlc, not_or] at hb₀
    have hb₀0 : b₀ ≠ 0 := hb₀.1.1
    set η₀ : K := (t₀ ^ p - 1) / (t₀ * b₀)
    have hη₀0 : η₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht₀p) (mul_ne_zero ht₀0 hb₀0)
    have hlcη₀ : lc.eval η₀ ≠ 0 := by
      intro h0
      apply hb₀.2
      refine ⟨η₀, h0, ?_⟩
      simp only [η₀]
      field_simp [ht₀0, hb₀0, sub_ne_zero.mpr ht₀p]
    have hb₀_eq : (t₀ ^ p - 1) / (η₀ * t₀) = b₀ := by
      simp only [η₀]
      field_simp [ht₀0, hb₀0, sub_ne_zero.mpr ht₀p]
    refine ⟨η₀, hη₀0, ?_, t₀, ht₀0, ht₀p, ?_⟩
    · intro h0
      apply hlcη₀
      have hmap : Q.map (MvPolynomial.eval (fun _ : Fin 1 ↦ η₀)) =
          MvPolynomial.aeval ![Polynomial.C η₀, Polynomial.X] D :=
        map_finSuccEquiv_swap D η₀
      have hcoeff := congrArg (fun f ↦ f.coeff Q.natDegree) (hmap.trans h0)
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
      have hev : Polynomial.eval η₀ lc = MvPolynomial.eval (fun _ : Fin 1 ↦ η₀) Q.leadingCoeff := by
        have hcomp : (Polynomial.evalRingHom η₀).comp
            (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))).toRingHom =
            MvPolynomial.eval (fun _ : Fin 1 ↦ η₀) :=
          MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp)
        exact RingHom.congr_fun hcomp Q.leadingCoeff
      rw [hev]
      exact hcoeff
    · rw [hb₀_eq]
      have hev : Et₀.eval b₀ = MvPolynomial.eval ![t₀, b₀] E := by
        have hcomp : (Polynomial.evalRingHom b₀).comp
            (MvPolynomial.aeval (R := K) ![Polynomial.C t₀, Polynomial.X]).toRingHom =
            MvPolynomial.eval ![t₀, b₀] := by
          refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
          fin_cases i <;> simp
        exact RingHom.congr_fun hcomp E
      rw [← hev]
      exact hb₀.1.2
  obtain ⟨η₀, hη₀0, hP0, t₀, ht₀0, ht₀p, hEt₀⟩ := hex
  set P : K[X] := MvPolynomial.aeval ![Polynomial.C η₀, Polynomial.X] D
  set Qp : K[X] := MvPolynomial.aeval ![Polynomial.C η₀, Polynomial.X] N
  set k : ℕ := E.totalDegree
  let E_poly : K[X] :=
    ∑ d ∈ E.support, Polynomial.C (E.coeff d) * Polynomial.X ^ (d 0) *
      (Polynomial.X ^ p - 1) ^ (d 1) * (Polynomial.C η₀ * Polynomial.X) ^ (k - d 1)
  have hE_eval : ∀ t : K, t ≠ 0 →
      E_poly.eval t = (η₀ * t) ^ k * MvPolynomial.eval ![t, (t ^ p - 1) / (η₀ * t)] E := by
    intro t ht
    rw [MvPolynomial.eval_eq']
    simp only [E_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : d 1 ≤ k := by
      have h1 : d 1 ≤ d.sum (fun _ n ↦ n) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact Finset.single_le_sum (f := fun i : Fin 2 ↦ d i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 1)
      exact h1.trans (MvPolynomial.le_totalDegree hd)
    have hprod : (∏ i : Fin 2, (![t, (t ^ p - 1) / (η₀ * t)] : Fin 2 → K) i ^ d i) =
        t ^ d 0 * ((t ^ p - 1) / (η₀ * t)) ^ d 1 := by
      simp [Fin.prod_univ_two]
    rw [hprod, div_pow]
    have hpow : (η₀ * t) ^ k = (η₀ * t) ^ (k - d 1) * (η₀ * t) ^ (d 1) := by
      rw [← pow_add, Nat.sub_add_cancel hd1]
    rw [hpow]
    field_simp [mul_ne_zero hη₀0 ht]
  have hE_poly_ne : E_poly ≠ 0 := by
    intro h0
    have e := hE_eval t₀ ht₀0
    rw [h0, Polynomial.eval_zero] at e
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hη₀0 ht₀0)) hEt₀ e.symm
  have hpoly_eq : P ^ p = (1 - Polynomial.C η₀ * Polynomial.X) * Qp ^ p := by
    apply Polynomial.eq_of_infinite_eval_eq
    let badT : Finset K := {0, 1} ∪ E_poly.roots.toFinset
    have hinf : ((badT : Set K)ᶜ).Infinite := badT.finite_toSet.infinite_compl
    let σ : K → K := fun t ↦ (t ^ p - 1) / (η₀ * t ^ p)
    have hσ_inj : Set.InjOn σ (badT : Set K)ᶜ := by
      intro t₁ ht₁ t₂ ht₂ h12
      simp only [Set.mem_compl_iff, Finset.mem_coe, badT, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, not_or] at ht₁ ht₂
      have h1 : t₁ ^ p ≠ 0 := pow_ne_zero _ ht₁.1.1
      have h2 : t₂ ^ p ≠ 0 := pow_ne_zero _ ht₂.1.1
      simp only [σ] at h12
      have h12' : t₁ ^ p = t₂ ^ p := by
        field_simp [hη₀0, h1, h2] at h12
        linear_combination h12
      exact frobenius_inj K p (by simpa [frobenius_def] using h12')
    refine (hinf.image hσ_inj).mono ?_
    rintro s ⟨t, ht, rfl⟩
    simp only [Set.mem_compl_iff, Finset.mem_coe, badT, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Multiset.mem_toFinset, Polynomial.mem_roots hE_poly_ne, not_or] at ht
    have ht0 : t ≠ 0 := ht.1.1
    have htp : t ^ p ≠ 1 := fun h1 ↦ ht.1.2 (frobenius_inj K p (by simpa [frobenius_def, one_pow] using h1))
    set b := (t ^ p - 1) / (η₀ * t)
    have hb0 : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr htp) (mul_ne_zero hη₀0 ht0)
    have hEt : MvPolynomial.eval ![t, b] E ≠ 0 := by
      intro h0
      apply ht.2
      rw [Polynomial.IsRoot.def, hE_eval t ht0, h0, mul_zero]
    have hgam : xpGamma p t b = ![η₀, σ t] := by
      funext i
      fin_cases i
      · simp only [xpGamma, b]
        change ((t ^ p - 1) / ((t ^ p - 1) / (η₀ * t))) / t = η₀
        field_simp [hη₀0, ht0, sub_ne_zero.mpr htp]
      · simp only [xpGamma, b, σ]
        change ((t ^ p - 1) / (η₀ * t)) / t ^ (p - 1) = (t ^ p - 1) / (η₀ * t ^ p)
        rw [pow_pred_eq_div hp1 ht0]
        field_simp [hη₀0, ht0, pow_ne_zero p ht0]
    have hrel := hrat t b ht0 hb0 hEt
    rw [hgam] at hrel
    have hevD : MvPolynomial.eval ![η₀, σ t] D = P.eval (σ t) := by
      have hcomp : (Polynomial.evalRingHom (σ t)).comp
          (MvPolynomial.aeval (R := K) ![Polynomial.C η₀, Polynomial.X]).toRingHom =
          MvPolynomial.eval ![η₀, σ t] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
        fin_cases i <;> simp
      exact (RingHom.congr_fun hcomp D).symm
    have hevN : MvPolynomial.eval ![η₀, σ t] N = Qp.eval (σ t) := by
      have hcomp : (Polynomial.evalRingHom (σ t)).comp
          (MvPolynomial.aeval (R := K) ![Polynomial.C η₀, Polynomial.X]).toRingHom =
          MvPolynomial.eval ![η₀, σ t] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
        fin_cases i <;> simp
      exact (RingHom.congr_fun hcomp N).symm
    rw [hevD, hevN] at hrel
    have hpow := congrArg (fun x ↦ x ^ p) hrel
    rw [mul_pow] at hpow
    have h1m : 1 - η₀ * σ t = (t ^ p)⁻¹ := by
      simp only [σ]
      field_simp [hη₀0, pow_ne_zero p ht0]
      ring
    simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, h1m]
    rw [← hpow, inv_mul_cancel_left₀ (pow_ne_zero p ht0)]
  have hQ0 : Qp ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero] at hpoly_eq
    exact pow_ne_zero p hP0 hpoly_eq
  have hlin : (1 - Polynomial.C η₀ * Polynomial.X).natDegree = 1 := by
    have heq : (1 - Polynomial.C η₀ * Polynomial.X : K[X]) =
        Polynomial.C (-η₀) * Polynomial.X + Polynomial.C 1 := by
      simp [sub_eq_add_neg, add_comm]
    rw [heq, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul (neg_ne_zero.mpr hη₀0),
      Polynomial.natDegree_X]
  have hlin_ne : (1 - Polynomial.C η₀ * Polynomial.X : K[X]) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hlin; omega
  have hdeg := congrArg Polynomial.natDegree hpoly_eq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hlin_ne (pow_ne_zero p hQ0),
    hlin, Polynomial.natDegree_pow] at hdeg
  have hmod := congrArg (· % p) hdeg
  simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.one_mod_eq_one.mpr (by omega : p ≠ 1)] at hmod
  exact zero_ne_one hmod

end PurelyInsepSurface

/-! ### Part 2: Birational monomial hyperplane surface `a^2 d = 1` in `{b = 0}` in char 2 -/

section MonomialB0Char2

variable {K : Type*} [Field K]

/-- The monomial hyperplane family `A(a, c) = [[a, 0], [c, a⁻²]]` (`b = 0`, `a^2 d = 1`). -/
def b0Block (x : Kˣ × K) : Matrix (Fin 2) (Fin 2) K :=
  !![(x.1 : K), 0; x.2, ((x.1 : K) ^ 2)⁻¹]

/-- The explicit rational local map in characteristic 2. -/
def b0Map (q : Triple (Kˣ × K)) : Triple (Kˣ × K) :=
  ((q.1.1, (q.2.2.1 : K) * q.1.2 / (q.2.1.1 : K)),
   (q.2.1.1, (q.1.1 : K) * q.2.1.2 / (q.2.2.1 : K) ^ 2 + q.1.2 * q.2.2.2),
   (q.2.2.1, (q.2.1.1 : K) ^ 2 * q.2.2.2 / (q.1.1 : K) ^ 2))

/-- The explicit rational inverse local map in characteristic 2. -/
def b0InvMap (q : Triple (Kˣ × K)) : Triple (Kˣ × K) :=
  ((q.1.1, (q.2.1.1 : K) * q.1.2 / (q.2.2.1 : K)),
   (q.2.1.1, (q.2.2.1 : K) ^ 2 * (q.2.1.2 - ((q.2.1.1 : K) * q.1.2 / (q.2.2.1 : K)) *
      ((q.1.1 : K) ^ 2 * q.2.2.2 / (q.2.1.1 : K) ^ 2)) / (q.1.1 : K)),
   (q.2.2.1, (q.1.1 : K) ^ 2 * q.2.2.2 / (q.2.1.1 : K) ^ 2))

theorem b0_local_entries (q q' : Triple (Kˣ × K)) :
    LocalEquation (b0Block (K := K)) q q' ↔
      (q'.1.1 : K) * (q'.2.1.1 : K) = (q.2.1.1 : K) * (q.1.1 : K) ∧
      q'.1.2 * (q'.2.1.1 : K) = (q.2.2.1 : K) * q.1.2 ∧
      ((q'.1.1 : K) ^ 2)⁻¹ * (q'.2.2.1 : K) = (q.2.2.1 : K) * ((q.1.1 : K) ^ 2)⁻¹ ∧
      q'.2.1.2 = ((q.2.2.1 : K) ^ 2)⁻¹ * q.2.1.2 * (q.1.1 : K) + q.2.2.2 * q.1.2 ∧
      ((q'.2.1.1 : K) ^ 2)⁻¹ * q'.2.2.2 = q.2.2.2 * ((q.1.1 : K) ^ 2)⁻¹ ∧
      ((q'.2.1.1 : K) ^ 2)⁻¹ * ((q'.2.2.1 : K) ^ 2)⁻¹ =
        ((q.2.2.1 : K) ^ 2)⁻¹ * ((q.2.1.1 : K) ^ 2)⁻¹ := by
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    have e20 := congrFun (congrFun h 2) 0
    have e21 := congrFun (congrFun h 2) 1
    have e22 := congrFun (congrFun h 2) 2
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, b0Block] at e00 e10 e11 e20 e21 e22
    exact ⟨e00, by linear_combination e10, by linear_combination e11, by linear_combination e20,
      by linear_combination e21, by linear_combination e22⟩
  · rintro ⟨e00, e10, e11, e20, e21, e22⟩
    unfold LocalEquation
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, b0Block] <;>
      first
        | linear_combination e00
        | linear_combination e10
        | linear_combination e11
        | linear_combination e20
        | linear_combination e21
        | linear_combination e22

/-- **Globally unique output in characteristic 2.** -/
theorem b0_local_iff [CharP K 2] (q q' : Triple (Kˣ × K)) :
    LocalEquation (b0Block (K := K)) q q' ↔ q' = b0Map q := by
  rw [b0_local_entries]
  obtain ⟨⟨ax, cx⟩, ⟨ay, cy⟩, ⟨az, cz⟩⟩ := q
  obtain ⟨⟨au, cu⟩, ⟨av, cv⟩, ⟨aw, cw⟩⟩ := q'
  simp only [b0Map, Prod.mk.injEq]
  constructor
  · rintro ⟨e00, e10, e11, e20, e21, e22⟩
    have h2 : ((av : K) * (aw : K)) ^ 2 = ((ay : K) * (az : K)) ^ 2 := by
      have hinv : (((av : K) * (aw : K)) ^ 2)⁻¹ = (((ay : K) * (az : K)) ^ 2)⁻¹ := by
        simp only [mul_pow, mul_inv]
        linear_combination e22
      exact inv_injective hinv
    have hvw : (av : K) * (aw : K) = (ay : K) * (az : K) :=
      frobenius_inj K 2 (by simpa [frobenius_def] using h2)
    have hau : (au : K) = (ax : K) := by
      have hau0 := au.ne_zero
      have hav0 := av.ne_zero
      have hax0 := ax.ne_zero
      have hay0 := ay.ne_zero
      have haz0 := az.ne_zero
      have hprod : (au : K) * (av : K) * ((au : K) ^ 2)⁻¹ * (aw : K) =
          (ay : K) * (ax : K) * (az : K) * ((ax : K) ^ 2)⁻¹ := by
        calc (au : K) * (av : K) * ((au : K) ^ 2)⁻¹ * (aw : K)
            = ((au : K) * (av : K)) * (((au : K) ^ 2)⁻¹ * (aw : K)) := by ring
          _ = ((ay : K) * (ax : K)) * ((az : K) * ((ax : K) ^ 2)⁻¹) := by rw [e00, e11]
          _ = (ay : K) * (ax : K) * (az : K) * ((ax : K) ^ 2)⁻¹ := by ring
      have hprod' : ((av : K) * (aw : K)) / (au : K) = ((ay : K) * (az : K)) / (ax : K) := by
        field_simp at hprod ⊢
        linear_combination hprod
      rw [hvw] at hprod'
      have hyz : (ay : K) * (az : K) ≠ 0 := mul_ne_zero hay0 haz0
      have hinv : (au : K)⁻¹ = (ax : K)⁻¹ := mul_left_cancel₀ hyz (by simpa [div_eq_mul_inv] using hprod')
      exact inv_injective hinv
    have hav : (av : K) = (ay : K) := by
      rw [hau] at e00
      exact mul_left_cancel₀ ax.ne_zero (e00.trans (mul_comm _ _))
    have haw : (aw : K) = (az : K) := by
      rw [hav] at hvw
      exact mul_left_cancel₀ ay.ne_zero hvw
    refine ⟨⟨Units.ext hau, ?_⟩, ⟨Units.ext hav, ?_⟩, ⟨Units.ext haw, ?_⟩⟩
    · rw [hav] at e10
      rw [eq_div_iff ay.ne_zero]
      exact e10
    · rw [e20]; field_simp [az.ne_zero]
    · rw [hav] at e21
      rw [eq_div_iff (pow_ne_zero 2 ax.ne_zero)]
      field_simp [ay.ne_zero, ax.ne_zero] at e21 ⊢
      exact e21
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    refine ⟨by ring, ?_, by ring, ?_, ?_, by ring⟩
    · field_simp [Units.ne_zero]
    · field_simp [Units.ne_zero]
    · field_simp [Units.ne_zero]

/-- **Globally unique input in characteristic 2.** -/
theorem b0_inverse_local_iff [CharP K 2] (q q' : Triple (Kˣ × K)) :
    LocalEquation (b0Block (K := K)) q q' ↔ q = b0InvMap q' := by
  rw [b0_local_iff]
  obtain ⟨⟨ax, cx⟩, ⟨ay, cy⟩, ⟨az, cz⟩⟩ := q
  obtain ⟨⟨au, cu⟩, ⟨av, cv⟩, ⟨aw, cw⟩⟩ := q'
  simp only [b0Map, b0InvMap, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · field_simp [Units.ne_zero]
    · field_simp [Units.ne_zero]; ring
    · field_simp [Units.ne_zero]
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · field_simp [Units.ne_zero]
    · field_simp [Units.ne_zero]; ring
    · field_simp [Units.ne_zero]

/-- `b0Block` is non-rigid on both sides at every point (when `K` has an element `≠ 0, 1`). -/
theorem b0_not_rightRigidAt {l : K} (hl0 : l ≠ 0) (hl1 : l ≠ 1) (x : Kˣ × K) :
    ¬ RightRigidAt (b0Block (K := K)) x := by
  intro hrig
  let u : Kˣ := Units.mk0 l hl0
  have h := hrig (x.1 * u, x.2 * l) u (u ^ 2)⁻¹ (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [b0Block, dg, u, mul_pow]; try ring))
  exact hl1 (congrArg Units.val h.1)

theorem b0_not_leftRigidAt {l : K} (hl0 : l ≠ 0) (hl1 : l ≠ 1) (x : Kˣ × K) :
    ¬ LeftRigidAt (b0Block (K := K)) x := by
  intro hrig
  let u : Kˣ := Units.mk0 l hl0
  have h := hrig (x.1 * u, x.2 * (l ^ 2)⁻¹) u (u ^ 2)⁻¹ (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [b0Block, dg, u, mul_pow]; try ring))
  exact hl1 (congrArg Units.val h.1)

/-- Fast algebraic helper for `b0_isTetrahedronMap`: compute `b0Map` on explicit tuples. -/
private theorem b0_te_eq (a0 a1 a2 a3 a4 a5 : K) (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0)
    (h3 : a3 ≠ 0) (h4 : a4 ≠ 0) (h5 : a5 ≠ 0) (c0 c1 c2 c3 c4 c5 : K) :
    -- Left path intermediate values
    let c0L1 := a2 * c0 / a1
    let c1L1 := a0 * c1 / a2 ^ 2 + c0 * c2
    let c2L1 := a1 ^ 2 * c2 / a0 ^ 2
    let c0L2 := a4 * c0L1 / a3
    let c3L2 := a0 * c3 / a4 ^ 2 + c0L1 * c4
    let c4L2 := a3 ^ 2 * c4 / a0 ^ 2
    let c1L3 := a5 * c1L1 / a3
    let c3L3 := a1 * c3L2 / a5 ^ 2 + c1L1 * c5
    let c5L3 := a3 ^ 2 * c5 / a1 ^ 2
    let c2L4 := a5 * c2L1 / a4
    let c4L4 := a2 * c4L2 / a5 ^ 2 + c2L1 * c5L3
    let c5L4 := a4 ^ 2 * c5L3 / a2 ^ 2
    -- Right path intermediate values
    let c2R1 := a5 * c2 / a4
    let c4R1 := a2 * c4 / a5 ^ 2 + c2 * c5
    let c5R1 := a4 ^ 2 * c5 / a2 ^ 2
    let c1R2 := a5 * c1 / a3
    let c3R2 := a1 * c3 / a5 ^ 2 + c1 * c5R1
    let c5R2 := a3 ^ 2 * c5R1 / a1 ^ 2
    let c0R3 := a4 * c0 / a3
    let c3R3 := a0 * c3R2 / a4 ^ 2 + c0 * c4R1
    let c4R3 := a3 ^ 2 * c4R1 / a0 ^ 2
    let c0R4 := a2 * c0R3 / a1
    let c1R4 := a0 * c1R2 / a2 ^ 2 + c0R3 * c2R1
    let c2R4 := a1 ^ 2 * c2R1 / a0 ^ 2
    c0L2 = c0R4 ∧ c1L3 = c1R4 ∧ c2L4 = c2R4 ∧ c3L3 = c3R3 ∧ c4L4 = c4R3 ∧ c5L4 = c5R2 := by
  intro c0L1 c1L1 c2L1 c0L2 c3L2 c4L2 c1L3 c3L3 c5L3 c2L4 c4L4 c5L4
    c2R1 c4R1 c5R1 c1R2 c3R2 c5R2 c0R3 c3R3 c4R3 c0R4 c1R4 c2R4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [c0L1, c1L1, c2L1, c0L2, c3L2, c4L2, c1L3, c3L3, c5L3, c2L4, c4L4, c5L4,
      c2R1, c4R1, c5R1, c1R2, c3R2, c5R2, c0R3, c3R3, c4R3, c0R4, c1R4, c2R4];
     field_simp; try ring)

/-- **The monomial hyperplane surface `a^2 d = 1` in `{b = 0}` satisfies the tetrahedron equation
at every state in characteristic 2.** -/
theorem b0_isTetrahedronMap : IsTetrahedronMap (b0Map (K := K)) := by
  intro s
  have h := b0_te_eq ((s 0).1 : K) ((s 1).1 : K) ((s 2).1 : K) ((s 3).1 : K) ((s 4).1 : K) ((s 5).1 : K)
    (s 0).1.ne_zero (s 1).1.ne_zero (s 2).1.ne_zero (s 3).1.ne_zero (s 4).1.ne_zero (s 5).1.ne_zero
    (s 0).2 (s 1).2 (s 2).2 (s 3).2 (s 4).2 (s 5).2
  funext i
  fin_cases i
  · exact Prod.ext rfl h.1
  · exact Prod.ext rfl h.2.1
  · exact Prod.ext rfl h.2.2.1
  · exact Prod.ext rfl h.2.2.2.1
  · exact Prod.ext rfl h.2.2.2.2.1
  · exact Prod.ext rfl h.2.2.2.2.2

end MonomialB0Char2

end IntegrableSystems.Simplex.OP3CharP
