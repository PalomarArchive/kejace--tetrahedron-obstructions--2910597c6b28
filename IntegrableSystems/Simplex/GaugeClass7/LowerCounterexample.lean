module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid

/-!
# The lower-triangular surface `a d = d + g c − (1 + g) c d` is rigid on neither side

For `g ∈ K` let `X_g = {[[a, 0], [c, d]] : a d = d + g c − (1 + g) c d}` (inside the hyperplane
`{b = 0}`; for `g ≠ 0, −1` an irreducible surface with Newton polytope `B1`). By computation
(`scripts/cas/gauge_class7`, `docs/conjectures/s-rigid-hyperplanes.md`) its local map is birational
and satisfies the tetrahedron equation (exactly over `ℚ(g)` at random states). This file proves the
other half of the counterexample to S-RIGID in the kernel: the family is neither right- nor
left-rigid at any label with `c, d ≠ 0` (plus one nondegeneracy condition), for every field and
every `g ≠ 0`:

* `rel_right`: `M · diag(α, 2) ∈ X_g` for `α = 2d / (2d + g c)`;
* `not_rightRigidAt`: hence `RightRigidAt` fails (as `α ≠ 1`);
* `rel_left`, `not_leftRigidAt`: `diag(2, β) · M ∈ X_g` for
  `β = 2 − (d + g c) / ((1 + g) c d)`, which is `≠ 1` unless `d + g c = (1 + g) c d`.

The tetrahedron equation for this family is NOT kernel-checked.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7

open Matrix GaugeClass GaugeClass3

variable {K : Type*} [Field K] [CharZero K]

/-- Points `(a, c, d)` of the surface `a d = d + g c − (1 + g) c d`. -/
abbrev LowerPt (g : K) : Type _ :=
  {p : K × K × K // p.1 * p.2.2 = p.2.2 + g * p.2.1 - (1 + g) * p.2.1 * p.2.2}

/-- The block `[[a, 0], [c, d]]` of a point. -/
def lowerBlk {g : K} (p : LowerPt g) : Matrix (Fin 2) (Fin 2) K :=
  !![p.1.1, 0; p.1.2.1, p.1.2.2]

variable {g : K}

/-- The right relation `M · diag(α, 2)`, `α = 2 d / (2 d + g c)`, stays on the surface. -/
theorem rel_right (x : LowerPt g) (hd : x.1.2.2 ≠ 0) (h2 : 2 * x.1.2.2 + g * x.1.2.1 ≠ 0) :
    let α := 2 * x.1.2.2 / (2 * x.1.2.2 + g * x.1.2.1)
    α * x.1.1 * (2 * x.1.2.2) =
      2 * x.1.2.2 + g * (α * x.1.2.1) - (1 + g) * (α * x.1.2.1) * (2 * x.1.2.2) := by
  intro α
  obtain ⟨⟨a, c, d⟩, hx⟩ := x
  simp only at hx hd h2 ⊢
  simp only [α]
  have ha : a = (d + g * c - (1 + g) * c * d) / d := by
    field_simp
    linear_combination hx
  rw [ha]
  field_simp
  ring

theorem not_rightRigidAt (x : LowerPt g) (hg : g ≠ 0) (hc : x.1.2.1 ≠ 0) (hd : x.1.2.2 ≠ 0)
    (h2 : 2 * x.1.2.2 + g * x.1.2.1 ≠ 0) : ¬ RightRigidAt lowerBlk x := by
  intro h
  set α := 2 * x.1.2.2 / (2 * x.1.2.2 + g * x.1.2.1) with hα
  have hα0 : α ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hd) h2
  let y : LowerPt g := ⟨(α * x.1.1, α * x.1.2.1, 2 * x.1.2.2), rel_right x hd h2⟩
  have hy : lowerBlk y = lowerBlk x * dg ((Units.mk0 α hα0 : Kˣ) : K) ((Units.mk0 2 two_ne_zero : Kˣ) : K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerBlk, y, dg, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]
  have h1 := congrArg Units.val (h y _ _ hy).1
  simp only [Units.val_mk0, Units.val_one] at h1
  rw [hα, div_eq_one_iff_eq h2] at h1
  exact mul_ne_zero hg hc (by linear_combination -h1)

omit [CharZero K] in
/-- The left relation `diag(2, β) · M`, `β = 2 − (d + g c) / ((1 + g) c d)`, stays on the
surface. -/
theorem rel_left (x : LowerPt g) (hg1 : 1 + g ≠ 0) (hc : x.1.2.1 ≠ 0) (hd : x.1.2.2 ≠ 0) :
    let β := 2 - (x.1.2.2 + g * x.1.2.1) / ((1 + g) * x.1.2.1 * x.1.2.2)
    2 * x.1.1 * (β * x.1.2.2) =
      β * x.1.2.2 + g * (β * x.1.2.1) - (1 + g) * (β * x.1.2.1) * (β * x.1.2.2) := by
  intro β
  obtain ⟨⟨a, c, d⟩, hx⟩ := x
  simp only at hx hc hd ⊢
  simp only [β]
  have ha : a = (d + g * c - (1 + g) * c * d) / d := by
    field_simp
    linear_combination hx
  rw [ha]
  field_simp
  ring

theorem not_leftRigidAt (x : LowerPt g) (hg1 : 1 + g ≠ 0) (hc : x.1.2.1 ≠ 0)
    (hd : x.1.2.2 ≠ 0) (hβ0 : 2 * ((1 + g) * x.1.2.1 * x.1.2.2) ≠ x.1.2.2 + g * x.1.2.1)
    (hβ1 : (1 + g) * x.1.2.1 * x.1.2.2 ≠ x.1.2.2 + g * x.1.2.1) :
    ¬ LeftRigidAt lowerBlk x := by
  intro h
  set β := 2 - (x.1.2.2 + g * x.1.2.1) / ((1 + g) * x.1.2.1 * x.1.2.2) with hβ
  have hden : (1 + g) * x.1.2.1 * x.1.2.2 ≠ 0 := mul_ne_zero (mul_ne_zero hg1 hc) hd
  have hβne : β ≠ 0 := by
    rw [hβ, sub_ne_zero, ne_comm, Ne, div_eq_iff hden]
    exact fun e ↦ hβ0 (by linear_combination -e)
  let y : LowerPt g := ⟨(2 * x.1.1, β * x.1.2.1, β * x.1.2.2), rel_left x hg1 hc hd⟩
  have hy : lowerBlk y = dg ((Units.mk0 2 two_ne_zero : Kˣ) : K) ((Units.mk0 β hβne : Kˣ) : K) * lowerBlk x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerBlk, y, dg, Matrix.mul_apply, Fin.sum_univ_succ]
  have h1 := congrArg Units.val (h y _ _ hy).2
  simp only [Units.val_mk0, Units.val_one] at h1
  have hq : (x.1.2.2 + g * x.1.2.1) / ((1 + g) * x.1.2.1 * x.1.2.2) = 1 := by
    rw [hβ] at h1
    linear_combination -h1
  rw [div_eq_one_iff_eq hden] at hq
  exact hβ1 hq.symm

end IntegrableSystems.Simplex.GaugeClass7
