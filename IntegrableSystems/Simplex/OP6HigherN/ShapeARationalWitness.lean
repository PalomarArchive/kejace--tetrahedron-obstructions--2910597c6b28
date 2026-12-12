module

public import IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure
public import IntegrableSystems.Simplex.FourSimplex

/-!
# Sharp Rational Boundary Witness in `ShapeA` at `N = 4`

`ShapeAArbitraryDeg.lean` proved that NO polynomial `e(c, d) ∈ K[c, d]` makes
`A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]` two-sided birational (and in fact any
`d`-dependent polynomial fails forward uniqueness, with forward degree `≥ 2`).

This file formalizes the **sharp rational boundary example** of degree `-1`:

    A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, (c + d)⁻¹]],

over every field `K` of characteristic zero (`[Field K] [CharZero K]`):

1. **Exact generic forward uniqueness (`local_iff`, `localMapRat_det_ne_zero`):**
   on the explicit principal open domain `Domain`, `LocalEquation4 ratBlock q q'` (with
   `q'` having all `c + d ≠ 0`) holds **if and only if** `q' = localMapRat q`, where `localMapRat`
   is an explicit rational map! Thus lowering `e` from polynomial to degree `-1` rational
   achieves exact forward degree `1` where every `d`-dependent polynomial has degree `≥ 2`.
2. **Genuine 4-label coupling in both directions (`genuine_four_label_coupling`):**
   - the 4th input `t` nontrivially changes BOTH `v` and `w`;
   - each of the first three inputs `x`, `y`, `z` nontrivially changes `r`.
3. **Exact reverse degree 2 / non-birationality (`two_distinct_inputs_witness`,
   `not_two_sided_birational`):**
   at the invertible output `((1, 2), (3, 2), (1, 1), (1, 1))`, there are **two distinct explicit
   rational inputs** (`z_d = 1 / 3` vs `z_d = 4`, both with all blocks invertible and all
   `c + d ≠ 0`), showing that even this sharp rational boundary family has reverse degree `2`
   and is NOT two-sided birational.
4. **Explicit 4-simplex failure (`fourSimplex_fails`):**
   on the explicit rational 10-state `witnessState` (`![(1,2),(1,2),(1,2),(1,2),(1,2),(1,1),(1,1),(1,1),(1,1),(1,1)]`),
   all 10 local calls along both paths lie in `Domain` (`witnessState_pathsRegular`), yet
   `FourSimplex.leftPath localMapRat witnessState ≠ FourSimplex.rightPath localMapRat witnessState`
   (at slot `4`, the second coordinate is `125 / 11` on the left path vs `193 / 19` on the right!).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN.ShapeARationalWitness

open Matrix
open IntegrableSystems.Simplex
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4)
open IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure (a1LowerTriBlock
  a1LowerTri_localEquation4_iff)

section Definitions

variable {K : Type*} [Field K]

/-- The sharp rational boundary block `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, (c + d)⁻¹]]`. -/
def ratBlock (l : K × K) : Matrix (Fin 3) (Fin 3) K :=
  a1LowerTriBlock (fun p ↦ (p.1 + p.2)⁻¹) l

/-- Regularity predicate on a single label: `d ≠ 0` and `c + d ≠ 0` (so `det A = d / (c + d) ≠ 0`). -/
def LabelRegular (l : K × K) : Prop :=
  l.2 ≠ 0 ∧ l.1 + l.2 ≠ 0

theorem ratBlock_det (l : K × K) : (ratBlock l).det = l.2 * (l.1 + l.2)⁻¹ := by
  simp [ratBlock, a1LowerTriBlock, Matrix.det_fin_three]

theorem ratBlock_det_ne_zero {l : K × K} (h : LabelRegular l) : (ratBlock l).det ≠ 0 := by
  rw [ratBlock_det]
  exact mul_ne_zero h.1 (inv_ne_zero h.2)

/-- `vc = x.1 * z.1 + y.1 * z.2`. -/
def vcVal (q : Quadruple (K × K)) : K :=
  q.1.1 * q.2.2.1.1 + q.2.1.1 * q.2.2.1.2

/-- `P = x.2 * z.1 + y.2 * z.2`. -/
def pVal (q : Quadruple (K × K)) : K :=
  q.1.2 * q.2.2.1.1 + q.2.1.2 * q.2.2.1.2

/-- `A = (x.2 * z.1 + y.2 * z.2) * (t.1 / (x.1 + x.2) + t.2 / (y.1 + y.2))`. -/
def aVal (q : Quadruple (K × K)) : K :=
  pVal q * (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2))

/-- `B = (z.1 + z.2) * (t.1 + t.2)`. -/
def bVal (q : Quadruple (K × K)) : K :=
  (q.2.2.1.1 + q.2.2.1.2) * (q.2.2.2.1 + q.2.2.2.2)

/-- Explicit rational forward map `localMapRat` for `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, (c + d)⁻¹]]`. -/
def localMapRat (q : Quadruple (K × K)) : Quadruple (K × K) :=
  let vc := vcVal q
  let A := aVal q
  let B := bVal q
  let vd := A * vc / (B - A)
  let wc := q.1.2 * q.2.2.1.1 / vd
  let wd := q.2.1.2 * q.2.2.1.2 / vd
  let rc := (vc + vd) / (q.1.1 + q.1.2) * q.2.2.2.1
  let rd := (vc + vd) / (q.2.1.1 + q.2.1.2) * q.2.2.2.2
  (q.1, (vc, vd), (wc, wd), (rc, rd))

/-- Explicit open regularity domain of `localMapRat`. -/
def Domain (q : Quadruple (K × K)) : Prop :=
  LabelRegular q.1 ∧ LabelRegular q.2.1 ∧ LabelRegular q.2.2.1 ∧ LabelRegular q.2.2.2 ∧
  vcVal q ≠ 0 ∧ pVal q ≠ 0 ∧ aVal q ≠ 0 ∧ bVal q - aVal q ≠ 0

/-- All four output labels of `localMapRat q` are regular whenever `q ∈ Domain`. -/
theorem localMapRat_regular {q : Quadruple (K × K)} (hq : Domain q) :
    LabelRegular (localMapRat q).1 ∧ LabelRegular (localMapRat q).2.1 ∧
    LabelRegular (localMapRat q).2.2.1 ∧ LabelRegular (localMapRat q).2.2.2 := by
  obtain ⟨hx, hy, hz, ht, hvc, hp, hA, hBA⟩ := hq
  have hB : bVal q ≠ 0 := mul_ne_zero hz.2 ht.2
  have hvd : aVal q * vcVal q / (bVal q - aVal q) ≠ 0 :=
    div_ne_zero (mul_ne_zero hA hvc) hBA
  have hvsum : vcVal q + aVal q * vcVal q / (bVal q - aVal q) =
      bVal q * vcVal q / (bVal q - aVal q) := by
    field_simp [hBA]; ring
  have hvsum_ne : vcVal q + aVal q * vcVal q / (bVal q - aVal q) ≠ 0 := by
    rw [hvsum]; exact div_ne_zero (mul_ne_zero hB hvc) hBA
  have hwsum : q.1.2 * q.2.2.1.1 / (aVal q * vcVal q / (bVal q - aVal q)) +
      q.2.1.2 * q.2.2.1.2 / (aVal q * vcVal q / (bVal q - aVal q)) =
      pVal q / (aVal q * vcVal q / (bVal q - aVal q)) := by
    simp only [pVal]; ring
  have htr : q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2) ≠ 0 :=
    right_ne_zero_of_mul hA
  have hrsum : (vcVal q + aVal q * vcVal q / (bVal q - aVal q)) / (q.1.1 + q.1.2) * q.2.2.2.1 +
      (vcVal q + aVal q * vcVal q / (bVal q - aVal q)) / (q.2.1.1 + q.2.1.2) * q.2.2.2.2 =
      (vcVal q + aVal q * vcVal q / (bVal q - aVal q)) *
        (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2)) := by
    ring
  refine ⟨hx, ⟨hvd, hvsum_ne⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact div_ne_zero (mul_ne_zero hy.1 hz.1) hvd
  · simp only [localMapRat]; rw [hwsum]; exact div_ne_zero hp hvd
  · exact mul_ne_zero (div_ne_zero hvsum_ne hy.2) ht.1
  · simp only [localMapRat]; rw [hrsum]; exact mul_ne_zero hvsum_ne htr

/-- **Exact generic forward uniqueness (`local_iff`):**
on `Domain`, a candidate output `q'` with all `c + d ≠ 0` solves `LocalEquation4 ratBlock q q'`
**if and only if** `q' = localMapRat q`. -/
theorem local_iff (q : Quadruple (K × K)) (hq : Domain q) (q' : Quadruple (K × K))
    (hreg' : q'.1.1 + q'.1.2 ≠ 0 ∧ q'.2.1.1 + q'.2.1.2 ≠ 0 ∧
             q'.2.2.1.1 + q'.2.2.1.2 ≠ 0 ∧ q'.2.2.2.1 + q'.2.2.2.2 ≠ 0) :
    LocalEquation4 ratBlock q q' ↔ q' = localMapRat q := by
  obtain ⟨hx, hy, hz, ht, hvc, hp, hA, hBA⟩ := hq
  obtain ⟨hu_s, hv_s, hw_s, hr_s⟩ := hreg'
  rw [show ratBlock = a1LowerTriBlock (fun p : K × K ↦ (p.1 + p.2)⁻¹) from rfl,
    a1LowerTri_localEquation4_iff]
  constructor
  · rintro ⟨hu, hv1, hvw1, hvw2, hr1, hr2, hwr⟩
    have hvd_ne : q'.2.1.2 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hvw2
      exact mul_ne_zero hy.1 hz.1 hvw2.symm
    have hwc : q'.2.2.1.1 = q.1.2 * q.2.2.1.1 / q'.2.1.2 := by
      exact eq_div_of_mul_eq hvd_ne (by linear_combination hvw1)
    have hwd : q'.2.2.1.2 = q.2.1.2 * q.2.2.1.2 / q'.2.1.2 := by
      exact eq_div_of_mul_eq hvd_ne (by linear_combination hvw2)
    have hrc : q'.2.2.2.1 = (q'.2.1.1 + q'.2.1.2) / (q.1.1 + q.1.2) * q.2.2.2.1 := by
      have h1 := congrArg (fun t ↦ (q'.2.1.1 + q'.2.1.2) * t) hr1
      simp only [← mul_assoc, mul_inv_cancel₀ hv_s, one_mul] at h1
      rw [h1]; field_simp [hx.2]
    have hrd : q'.2.2.2.2 = (q'.2.1.1 + q'.2.1.2) / (q.2.1.1 + q.2.1.2) * q.2.2.2.2 := by
      have h1 := congrArg (fun t ↦ (q'.2.1.1 + q'.2.1.2) * t) hr2
      simp only [← mul_assoc, mul_inv_cancel₀ hv_s, one_mul] at h1
      rw [h1]; field_simp [hy.2]
    -- Invert hwr: (w.1 + w.2) * (r.1 + r.2) = (z.1 + z.2) * (t.1 + t.2) = bVal q
    have hwr_inv : (q'.2.2.1.1 + q'.2.2.1.2) * (q'.2.2.2.1 + q'.2.2.2.2) = bVal q := by
      have h1 := congrArg Inv.inv hwr
      simp only [mul_inv, inv_inv] at h1
      exact h1
    have hwsum : q'.2.2.1.1 + q'.2.2.1.2 = pVal q / q'.2.1.2 := by
      rw [hwc, hwd, pVal]; ring
    have hrsum : q'.2.2.2.1 + q'.2.2.2.2 =
        (vcVal q + q'.2.1.2) * (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2)) := by
      rw [hrc, hrd, hv1, vcVal]; ring
    rw [hwsum, hrsum] at hwr_inv
    have hlin : (bVal q - aVal q) * q'.2.1.2 = aVal q * vcVal q := by
      have h1 : pVal q * ((vcVal q + q'.2.1.2) *
          (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2))) = bVal q * q'.2.1.2 := by
        field_simp [hvd_ne] at hwr_inv
        linear_combination hwr_inv
      simp only [aVal] at h1 ⊢
      linear_combination -h1
    have hvd_eq : q'.2.1.2 = aVal q * vcVal q / (bVal q - aVal q) :=
      eq_div_of_mul_eq hBA (by linear_combination hlin)
    rcases q' with ⟨u, ⟨vc', vd'⟩, ⟨wc', wd'⟩, ⟨rc', rd'⟩⟩
    simp only at hu hv1 hwc hwd hrc hrd hvd_eq
    simp only [localMapRat, Prod.mk.injEq]
    refine ⟨hu, ⟨by simpa [vcVal] using hv1, hvd_eq⟩,
      ⟨by rw [hwc, hvd_eq], by rw [hwd, hvd_eq]⟩,
      ⟨by rw [hrc, hv1, hvd_eq]; rfl, by rw [hrd, hv1, hvd_eq]; rfl⟩⟩
  · intro hq'
    subst hq'
    have hB : bVal q ≠ 0 := mul_ne_zero hz.2 ht.2
    have hvd_ne : aVal q * vcVal q / (bVal q - aVal q) ≠ 0 :=
      div_ne_zero (mul_ne_zero hA hvc) hBA
    have hvsum_ne : vcVal q + aVal q * vcVal q / (bVal q - aVal q) ≠ 0 := by
      have : vcVal q + aVal q * vcVal q / (bVal q - aVal q) = bVal q * vcVal q / (bVal q - aVal q) := by
        field_simp [hBA]; ring
      rw [this]; exact div_ne_zero (mul_ne_zero hB hvc) hBA
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact mul_div_cancel₀ _ hvd_ne
    · exact mul_div_cancel₀ _ hvd_ne
    · set S := vcVal q + aVal q * vcVal q / (bVal q - aVal q)
      change S⁻¹ * (S / (q.1.1 + q.1.2) * q.2.2.2.1) = (q.1.1 + q.1.2)⁻¹ * q.2.2.2.1
      rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hvsum_ne, one_mul]
    · set S := vcVal q + aVal q * vcVal q / (bVal q - aVal q)
      change S⁻¹ * (S / (q.2.1.1 + q.2.1.2) * q.2.2.2.2) = (q.2.1.1 + q.2.1.2)⁻¹ * q.2.2.2.2
      rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hvsum_ne, one_mul]
    · have hnum : (q.1.2 * q.2.2.1.1 / (aVal q * vcVal q / (bVal q - aVal q)) +
          q.2.1.2 * q.2.2.1.2 / (aVal q * vcVal q / (bVal q - aVal q))) *
          ((vcVal q + aVal q * vcVal q / (bVal q - aVal q)) / (q.1.1 + q.1.2) * q.2.2.2.1 +
           (vcVal q + aVal q * vcVal q / (bVal q - aVal q)) / (q.2.1.1 + q.2.1.2) * q.2.2.2.2) =
          bVal q := by
        have h1 : q.1.2 * q.2.2.1.1 / (aVal q * vcVal q / (bVal q - aVal q)) +
            q.2.1.2 * q.2.2.1.2 / (aVal q * vcVal q / (bVal q - aVal q)) =
            pVal q / (aVal q * vcVal q / (bVal q - aVal q)) := by
          simp only [pVal]; ring
        have h2 : (vcVal q + aVal q * vcVal q / (bVal q - aVal q)) / (q.1.1 + q.1.2) * q.2.2.2.1 +
            (vcVal q + aVal q * vcVal q / (bVal q - aVal q)) / (q.2.1.1 + q.2.1.2) * q.2.2.2.2 =
            (bVal q * vcVal q / (bVal q - aVal q)) *
              (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2)) := by
          have hs : vcVal q + aVal q * vcVal q / (bVal q - aVal q) = bVal q * vcVal q / (bVal q - aVal q) := by
            field_simp [hBA]; ring
          rw [hs]; ring
        rw [h1, h2]
        have hmul : pVal q * (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2)) = aVal q := rfl
        calc pVal q / (aVal q * vcVal q / (bVal q - aVal q)) *
              (bVal q * vcVal q / (bVal q - aVal q) *
                (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2)))
            = (pVal q * (q.2.2.2.1 / (q.1.1 + q.1.2) + q.2.2.2.2 / (q.2.1.1 + q.2.1.2))) *
                (bVal q * vcVal q / (bVal q - aVal q)) / (aVal q * vcVal q / (bVal q - aVal q)) := by ring
          _ = aVal q * (bVal q * vcVal q / (bVal q - aVal q)) / (aVal q * vcVal q / (bVal q - aVal q)) := by
                rw [hmul]
          _ = bVal q := by field_simp [hA, hvc, hBA]
      dsimp only [localMapRat]
      rw [← mul_inv, ← mul_inv, hnum]; rfl

end Definitions

/-! ### Genuine 4-Label Coupling, Reverse Degree 2, and 4-Simplex Failure -/

section Witnesses

variable {K : Type*} [Field K] [CharZero K]

/-- **Genuine 4-label coupling in both directions:**
- changing `t` from `(1, 1)` to `(1, 2)` nontrivially changes BOTH `v` and `w`;
- changing each of `x`, `y`, `z` individually nontrivially changes `r`. -/
theorem genuine_four_label_coupling :
    let base : Quadruple (K × K) := ((1, 2), (1, 1), (1, 1), (1, 1))
    let q_t : Quadruple (K × K) := ((1, 2), (1, 1), (1, 1), (1, 2))
    let q_x : Quadruple (K × K) := ((2, 2), (1, 1), (1, 1), (1, 1))
    let q_y : Quadruple (K × K) := ((1, 2), (2, 1), (1, 1), (1, 1))
    let q_z : Quadruple (K × K) := ((1, 2), (1, 1), (2, 1), (1, 1))
    Domain base ∧ Domain q_t ∧ Domain q_x ∧ Domain q_y ∧ Domain q_z ∧
    (localMapRat base).2.1 ≠ (localMapRat q_t).2.1 ∧
    (localMapRat base).2.2.1 ≠ (localMapRat q_t).2.2.1 ∧
    (localMapRat base).2.2.2 ≠ (localMapRat q_x).2.2.2 ∧
    (localMapRat base).2.2.2 ≠ (localMapRat q_y).2.2.2 ∧
    (localMapRat base).2.2.2 ≠ (localMapRat q_z).2.2.2 := by
  intro base q_t q_x q_y q_z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Domain, LabelRegular, vcVal, pVal, aVal, bVal, base]; norm_num
  · simp [Domain, LabelRegular, vcVal, pVal, aVal, bVal, q_t]; norm_num
  · simp [Domain, LabelRegular, vcVal, pVal, aVal, bVal, q_x]; norm_num
  · simp [Domain, LabelRegular, vcVal, pVal, aVal, bVal, q_y]; norm_num
  · simp [Domain, LabelRegular, vcVal, pVal, aVal, bVal, q_z]; norm_num
  · intro h; have := congrArg Prod.snd h
    simp [localMapRat, vcVal, pVal, aVal, bVal, base, q_t] at this; norm_num at this
  · intro h; have := congrArg Prod.fst h
    simp [localMapRat, vcVal, pVal, aVal, bVal, base, q_t] at this; norm_num at this
  · intro h; have := congrArg Prod.fst h
    simp [localMapRat, vcVal, pVal, aVal, bVal, base, q_x] at this; norm_num at this
  · intro h; have := congrArg Prod.fst h
    simp [localMapRat, vcVal, pVal, aVal, bVal, base, q_y] at this; norm_num at this
  · intro h; have := congrArg Prod.fst h
    simp [localMapRat, vcVal, pVal, aVal, bVal, base, q_z] at this; norm_num at this

/-- **Sharp reverse degree-2 witness (refuting two-sided birationality):**
at the regular invertible output `q_out = ((1, 2), (3, 2), (1, 1), (1, 1))`, there are **two
distinct explicit rational inputs** `q₁ ≠ q₂` (with `z_d = 1 / 3` vs `z_d = 4`, both in `Domain`
with all blocks invertible) mapping to `q_out` under `LocalEquation4 ratBlock`! -/
theorem two_distinct_inputs_witness :
    let q_out : Quadruple (K × K) := ((1, 2), (3, 2), (1, 1), (1, 1))
    let q₁ : Quadruple (K × K) := ((1, 2), (6, 6), (1, (1 : K) / 3), ((3 : K) / 5, (12 : K) / 5))
    let q₂ : Quadruple (K × K) := ((1, 2), ((1 : K) / 2, (1 : K) / 2), (1, 4), ((3 : K) / 5, (1 : K) / 5))
    q₁ ≠ q₂ ∧
    Domain q₁ ∧ Domain q₂ ∧
    LocalEquation4 ratBlock q₁ q_out ∧
    LocalEquation4 ratBlock q₂ q_out ∧
    localMapRat q₁ = q_out ∧
    localMapRat q₂ = q_out := by
  intro q_out q₁ q₂
  have hne : q₁ ≠ q₂ := by
    intro h
    have := congrArg (fun t : Quadruple (K × K) ↦ t.2.2.1.2) h
    simp only [q₁, q₂] at this
    norm_num at this
  have hd1 : Domain q₁ := by
    simp [Domain, LabelRegular, vcVal, pVal, aVal, bVal, q₁]; norm_num
  have hd2 : Domain q₂ := by
    simp [Domain, LabelRegular, vcVal, pVal, aVal, bVal, q₂]; norm_num
  have hm1 : localMapRat q₁ = q_out := by
    simp [localMapRat, vcVal, pVal, aVal, bVal, q₁, q_out]; norm_num
  have hm2 : localMapRat q₂ = q_out := by
    simp [localMapRat, vcVal, pVal, aVal, bVal, q₂, q_out]; norm_num
  have hreg_out : q_out.1.1 + q_out.1.2 ≠ 0 ∧ q_out.2.1.1 + q_out.2.1.2 ≠ 0 ∧
      q_out.2.2.1.1 + q_out.2.2.1.2 ≠ 0 ∧ q_out.2.2.2.1 + q_out.2.2.2.2 ≠ 0 := by
    simp [q_out]; norm_num
  refine ⟨hne, hd1, hd2, (local_iff q₁ hd1 q_out hreg_out).mpr hm1.symm,
    (local_iff q₂ hd2 q_out hreg_out).mpr hm2.symm, hm1, hm2⟩

/-- Explicit 10-state witness for 4-simplex failure of `localMapRat`:
slots `0..4` equal `(1, 2)` and slots `5..9` equal `(1, 1)`. -/
def witnessState (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]

/-- Explicit left-path states for `witnessState`. -/
private def sL1 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6), (1, 2),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]

private def sL2 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6), (2, 4),
    ((1 : K) / 2, (1 : K) / 2), (2, 2), (1, 1), (1, 1), (1, 1)]

private def sL3 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6), (5, (125 : K) / 11),
    ((1 : K) / 2, (1 : K) / 2), (2, 2), ((66 : K) / 125, (44 : K) / 125),
    ((20 : K) / 11, (30 : K) / 11), (1, 1)]

private def sL4 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6), (5, (125 : K) / 11),
    ((44 : K) / 125, (66 : K) / 125), (2, 2), ((2 : K) / 3, (1 : K) / 3),
    ((20 : K) / 11, (30 : K) / 11), ((22 : K) / 25, (22 : K) / 25)]

private def sL5 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6), (5, (125 : K) / 11),
    ((44 : K) / 125, (66 : K) / 125), ((120 : K) / 11, (1560 : K) / 77), ((2 : K) / 3, (1 : K) / 3),
    ((7 : K) / 13, (7 : K) / 26), ((64 : K) / 21, (48 : K) / 7)]

/-- Explicit right-path states for `witnessState`. -/
private def sR1 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
    (1, 1), (2, (10 : K) / 3), (1, 1), ((3 : K) / 5, (3 : K) / 10), ((16 : K) / 9, (8 : K) / 3)]

private def sR2 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
    (2, (26 : K) / 7), (2, (10 : K) / 3), ((7 : K) / 13, (7 : K) / 26),
    ((3 : K) / 5, (3 : K) / 10), ((640 : K) / 189, (160 : K) / 21)]

private def sR3 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (1, 2), (1, 2), (1, 2), ((21 : K) / 26, (21 : K) / 13),
    (2, (26 : K) / 7), (2, (10 : K) / 3), ((2 : K) / 3, (1 : K) / 3),
    ((63 : K) / 130, (63 : K) / 260), ((640 : K) / 189, (160 : K) / 21)]

private def sR4 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (1, 2), (1, 2), (1, 2), (5, (193 : K) / 19),
    ((76 : K) / 193, (114 : K) / 193), ((192 : K) / 19, (8320 : K) / 399),
    ((2 : K) / 3, (1 : K) / 3), ((63 : K) / 130, (63 : K) / 260), ((640 : K) / 189, (160 : K) / 21)]

private def sR5 (K : Type*) [Field K] : FourSimplex.State (K × K) :=
  ![(1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6), (5, (193 : K) / 19),
    ((76 : K) / 193, (114 : K) / 193), ((192 : K) / 19, (8320 : K) / 399),
    ((2 : K) / 3, (1 : K) / 3), ((63 : K) / 130, (63 : K) / 260), ((640 : K) / 189, (160 : K) / 21)]

private theorem step_l1 : FourSimplex.stepA localMapRat (witnessState K) = sL1 K := by
  have hm : localMapRat (readQuadruple (witnessState K) 0 1 2 3) =
      ((1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6)) := by
    simp [readQuadruple, witnessState, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepA, onQuadruple, hm]
  funext i; fin_cases i <;> simp [witnessState, sL1]

private theorem step_l2 : FourSimplex.stepB localMapRat (sL1 K) = sL2 K := by
  have hm : localMapRat (readQuadruple (sL1 K) 0 4 5 6) =
      ((1, 2), (2, 4), ((1 : K) / 2, (1 : K) / 2), (2, 2)) := by
    simp [readQuadruple, sL1, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepB, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sL1, sL2]

private theorem step_l3 : FourSimplex.stepC localMapRat (sL2 K) = sL3 K := by
  have hm : localMapRat (readQuadruple (sL2 K) 1 4 7 8) =
      ((3, 6), (5, (125 : K) / 11), ((66 : K) / 125, (44 : K) / 125),
       ((20 : K) / 11, (30 : K) / 11)) := by
    simp [readQuadruple, sL2, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepC, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sL2, sL3]

private theorem step_l4 : FourSimplex.stepD localMapRat (sL3 K) = sL4 K := by
  have hm : localMapRat (readQuadruple (sL3 K) 2 5 7 9) =
      (((1 : K) / 3, (2 : K) / 3), ((44 : K) / 125, (66 : K) / 125),
       ((2 : K) / 3, (1 : K) / 3), ((22 : K) / 25, (22 : K) / 25)) := by
    simp [readQuadruple, sL3, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepD, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sL3, sL4]

private theorem step_l5 : FourSimplex.stepE localMapRat (sL4 K) = sL5 K := by
  have hm : localMapRat (readQuadruple (sL4 K) 3 6 8 9) =
      ((3, 6), ((120 : K) / 11, (1560 : K) / 77),
       ((7 : K) / 13, (7 : K) / 26), ((64 : K) / 21, (48 : K) / 7)) := by
    simp [readQuadruple, sL4, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepE, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sL4, sL5]

private theorem step_r1 : FourSimplex.stepE localMapRat (witnessState K) = sR1 K := by
  have hm : localMapRat (readQuadruple (witnessState K) 3 6 8 9) =
      ((1, 2), (2, (10 : K) / 3), ((3 : K) / 5, (3 : K) / 10), ((16 : K) / 9, (8 : K) / 3)) := by
    simp [readQuadruple, witnessState, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepE, onQuadruple, hm]
  funext i; fin_cases i <;> simp [witnessState, sR1]

private theorem step_r2 : FourSimplex.stepD localMapRat (sR1 K) = sR2 K := by
  have hm : localMapRat (readQuadruple (sR1 K) 2 5 7 9) =
      ((1, 2), (2, (26 : K) / 7), ((7 : K) / 13, (7 : K) / 26),
       ((640 : K) / 189, (160 : K) / 21)) := by
    simp [readQuadruple, sR1, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepD, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sR1, sR2]

private theorem step_r3 : FourSimplex.stepC localMapRat (sR2 K) = sR3 K := by
  have hm : localMapRat (readQuadruple (sR2 K) 1 4 7 8) =
      ((1, 2), ((21 : K) / 26, (21 : K) / 13), ((2 : K) / 3, (1 : K) / 3),
       ((63 : K) / 130, (63 : K) / 260)) := by
    simp [readQuadruple, sR2, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepC, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sR2, sR3]

private theorem step_r4 : FourSimplex.stepB localMapRat (sR3 K) = sR4 K := by
  have hm : localMapRat (readQuadruple (sR3 K) 0 4 5 6) =
      ((1, 2), (5, (193 : K) / 19), ((76 : K) / 193, (114 : K) / 193),
       ((192 : K) / 19, (8320 : K) / 399)) := by
    simp [readQuadruple, sR3, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepB, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sR3, sR4]

private theorem step_r5 : FourSimplex.stepA localMapRat (sR4 K) = sR5 K := by
  have hm : localMapRat (readQuadruple (sR4 K) 0 1 2 3) =
      ((1, 2), (3, 6), ((1 : K) / 3, (2 : K) / 3), (3, 6)) := by
    simp [readQuadruple, sR4, localMapRat, vcVal, pVal, aVal, bVal]; norm_num
  simp only [FourSimplex.stepA, onQuadruple, hm]
  funext i; fin_cases i <;> simp [sR4, sR5]

/-- All 10 local calls of `localMapRat` along both 4-simplex paths at `witnessState` lie in
`Domain` (every intermediate block is invertible and uniquely determined by `LocalEquation4`). -/
theorem witnessState_pathsRegular :
    FourSimplex.PathsRegular (localMapRat (K := K)) Domain (witnessState K) := by
  simp only [FourSimplex.PathsRegular, step_l1, step_l2, step_l3, step_l4,
    step_r1, step_r2, step_r3, step_r4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [Domain, LabelRegular, readQuadruple, vcVal, pVal, aVal, bVal,
      witnessState, sL1, sL2, sL3, sL4, sR1, sR2, sR3, sR4]; norm_num)

/-- **Explicit 4-simplex failure for `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, (c + d)⁻¹]]`:**
all 10 calls along both paths lie in `Domain`, yet slot `4` ends at `(5, 125 / 11)` on the left
path versus `(5, 193 / 19)` on the right path! -/
theorem fourSimplex_fails :
    FourSimplex.leftPath (localMapRat (K := K)) (witnessState K) ≠
      FourSimplex.rightPath (localMapRat (K := K)) (witnessState K) := by
  have hL : FourSimplex.leftPath (localMapRat (K := K)) (witnessState K) = sL5 K := by
    simp only [FourSimplex.leftPath, step_l1, step_l2, step_l3, step_l4, step_l5]
  have hR : FourSimplex.rightPath (localMapRat (K := K)) (witnessState K) = sR5 K := by
    simp only [FourSimplex.rightPath, step_r1, step_r2, step_r3, step_r4, step_r5]
  rw [hL, hR]
  intro h
  have h4 := congrArg (fun f : FourSimplex.State (K × K) ↦ (f 4).2) h
  simp only [sL5, sR5, Matrix.cons_val] at h4
  norm_num at h4

end Witnesses

end IntegrableSystems.Simplex.OP6HigherN.ShapeARationalWitness
