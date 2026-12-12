module

public import IntegrableSystems.Simplex.TrackT.InvertibleLax
public import Mathlib.Tactic

/-!
# Twisted triangular families: the local Lax iff without the tetrahedron equation

Let `G` be a subgroup of the units of a field `K` without elements of order two, and let
`τ ∈ G`. The labels are pairs `(g, b)` with `g ∈ G` and `b ∈ K`, and the block of a label is

    [[g, b], [0, g * σ(b)²]],     σ(0) = 1,  σ(b) = τ for b ≠ 0.

Every block is invertible and upper triangular, and distinct labels have distinct blocks.
`local_iff_map` proves the original all-input/all-output local Lax iff for this family, with an
explicit output map. The lower-right entry of each output depends on which off-diagonal entries
vanish, so the diagonal parts of the three blocks are rescaled by the unique square root in `G`
of a quotient of twists. `not_isTetrahedronMap` shows that for `τ ≠ 1` the two tetrahedron paths
differ on one explicit state. No finiteness is used here; `FiniteField.lean` specializes to
finite fields, where the label set is finite.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2Finite

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge

variable {K : Type*} [Field K]

/-! ### Upper-triangular blocks -/

/-- An upper-triangular two-by-two block. -/
def tri (a b d : K) : Matrix (Fin 2) (Fin 2) K := !![a, b; 0, d]

/-- The determinant of an upper-triangular block. -/
theorem tri_det (a b d : K) : (tri a b d).det = a * d := by
  simp [tri, Matrix.det_fin_two]

/-- The increasing (output) product of three embedded upper-triangular blocks. -/
theorem tri_forward (a₁ b₁ d₁ a₂ b₂ d₂ a₃ b₃ d₃ : K) :
    emb12 (tri a₁ b₁ d₁) * emb13 (tri a₂ b₂ d₂) * emb23 (tri a₃ b₃ d₃) =
      !![a₁ * a₂, b₁ * a₃, b₁ * b₃ + a₁ * b₂ * d₃; 0, d₁ * a₃, d₁ * b₃; 0, 0, d₂ * d₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The decreasing (input) product of three embedded upper-triangular blocks. -/
theorem tri_reverse (a₁ b₁ d₁ a₂ b₂ d₂ a₃ b₃ d₃ : K) :
    emb23 (tri a₃ b₃ d₃) * emb13 (tri a₂ b₂ d₂) * emb12 (tri a₁ b₁ d₁) =
      !![a₁ * a₂, a₂ * b₁, b₂; 0, a₃ * d₁, b₃ * d₂; 0, 0, d₂ * d₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

/-- The literal local Lax equation between upper-triangular blocks is six scalar equations.
Capital letters are the output blocks. -/
theorem tri_local_iff (a₁ b₁ d₁ a₂ b₂ d₂ a₃ b₃ d₃ A₁ B₁ D₁ A₂ B₂ D₂ A₃ B₃ D₃ : K) :
    emb12 (tri A₁ B₁ D₁) * emb13 (tri A₂ B₂ D₂) * emb23 (tri A₃ B₃ D₃) =
        emb23 (tri a₃ b₃ d₃) * emb13 (tri a₂ b₂ d₂) * emb12 (tri a₁ b₁ d₁) ↔
      A₁ * A₂ = a₁ * a₂ ∧ B₁ * A₃ = a₂ * b₁ ∧ B₁ * B₃ + A₁ * B₂ * D₃ = b₂ ∧
        D₁ * A₃ = a₃ * d₁ ∧ D₁ * B₃ = b₃ * d₂ ∧ D₂ * D₃ = d₂ * d₃ := by
  rw [tri_forward, tri_reverse]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 0 0) h, congrArg (fun M ↦ M 0 1) h, congrArg (fun M ↦ M 0 2) h,
      congrArg (fun M ↦ M 1 1) h, congrArg (fun M ↦ M 1 2) h, congrArg (fun M ↦ M 2 2) h⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

/-! ### The field value of a group element -/

section Coefficient

variable {G : Subgroup Kˣ}

/-- The field element of a member of the subgroup. -/
def cf (g : G) : K := ((g : Kˣ) : K)

@[simp] theorem cf_one : cf (1 : G) = 1 := rfl

@[simp] theorem cf_mul (g h : G) : cf (g * h) = cf g * cf h := rfl

@[simp] theorem cf_inv (g : G) : cf g⁻¹ = (cf g)⁻¹ := by
  simp [cf]

@[simp] theorem cf_div (g h : G) : cf (g / h) = cf g / cf h := by
  simp [cf, div_eq_mul_inv]

@[simp] theorem cf_pow (g : G) (n : ℕ) : cf (g ^ n) = cf g ^ n := by
  simp [cf]

theorem cf_ne_zero (g : G) : cf g ≠ 0 := Units.ne_zero _

theorem cf_injective : Function.Injective (cf : G → K) := fun _ _ h ↦
  Subtype.ext (Units.ext h)

end Coefficient

/-! ### The twisted family -/

section Twisted

variable (G : Subgroup Kˣ) (τ : G)

open Classical in
/-- The twist: trivial at zero and `τ` at every nonzero off-diagonal entry. -/
def sigma (b : K) : G := if b = 0 then 1 else τ

theorem sigma_zero : sigma G τ 0 = 1 := by simp [sigma]

theorem sigma_of_eq_zero {b : K} (hb : b = 0) : sigma G τ b = 1 := by simp [sigma, hb]

theorem sigma_of_ne_zero {b : K} (hb : b ≠ 0) : sigma G τ b = τ := by simp [sigma, hb]

/-- The twist only depends on whether the entry vanishes. -/
theorem sigma_congr {b b' : K} (h : b = 0 ↔ b' = 0) : sigma G τ b = sigma G τ b' := by
  by_cases hb : b = 0
  · rw [sigma_of_eq_zero G τ hb, sigma_of_eq_zero G τ (h.mp hb)]
  · rw [sigma_of_ne_zero G τ hb, sigma_of_ne_zero G τ (fun h' ↦ hb (h.mpr h'))]

/-- The block of a label: `[[g, b], [0, g * σ(b)²]]`. -/
def block (x : G × K) : Matrix (Fin 2) (Fin 2) K :=
  tri (cf x.1) x.2 (cf x.1 * cf (sigma G τ x.2) ^ 2)

/-- Every block is invertible. -/
theorem block_det_ne_zero (x : G × K) : (block G τ x).det ≠ 0 := by
  rw [block, tri_det]
  exact mul_ne_zero (cf_ne_zero _) (mul_ne_zero (cf_ne_zero _) (pow_ne_zero 2 (cf_ne_zero _)))

/-- Distinct labels have distinct blocks. -/
theorem block_injective : Function.Injective (block G τ) := by
  intro x y h
  have h0 : cf x.1 = cf y.1 := congrArg (fun M ↦ M 0 0) h
  have h1 : x.2 = y.2 := congrArg (fun M ↦ M 0 1) h
  exact Prod.ext (cf_injective h0) h1

/-- The product of the two outer output off-diagonal entries; it depends only on the input. -/
def starOf (x y z : G × K) : K :=
  cf (y.1 ^ 2 * sigma G τ y.2 ^ 2 / (x.1 * z.1 * sigma G τ x.2 ^ 2)) * x.2 * z.2

/-- The unnormalized middle output off-diagonal entry. -/
def rawOf (x y z : G × K) : K := y.2 - starOf G τ x y z

/-- The rescaling of the diagonal parts: the square root in `G` of the quotient of the
output and input middle twists. -/
def scaleOf (x y z : G × K) : G := sigma G τ (rawOf G τ x y z) / sigma G τ y.2

/-- The explicit local output map of the twisted family. -/
def map (q : Triple (G × K)) : Triple (G × K) :=
  ((q.1.1 * scaleOf G τ q.1 q.2.1 q.2.2,
      cf (scaleOf G τ q.1 q.2.1 q.2.2 * q.2.1.1 / q.2.2.1) * q.1.2),
    (q.2.1.1 / scaleOf G τ q.1 q.2.1 q.2.2,
      rawOf G τ q.1 q.2.1 q.2.2 / cf (q.1.1 * q.2.2.1 * sigma G τ q.2.2.2 ^ 2)),
    (q.2.2.1 / scaleOf G τ q.1 q.2.1 q.2.2,
      q.2.2.2 * cf (q.2.1.1 * sigma G τ q.2.1.2 ^ 2 /
        (scaleOf G τ q.1 q.2.1 q.2.2 * q.1.1 * sigma G τ q.1.2 ^ 2))))

/-- The six scalar equations of the literal local equation for the twisted family. -/
theorem local_iff_scalar (q q' : Triple (G × K)) :
    LocalEquation (block G τ) q q' ↔
      cf q'.1.1 * cf q'.2.1.1 = cf q.1.1 * cf q.2.1.1 ∧
      q'.1.2 * cf q'.2.2.1 = cf q.2.1.1 * q.1.2 ∧
      q'.1.2 * q'.2.2.2 + cf q'.1.1 * q'.2.1.2 *
          (cf q'.2.2.1 * cf (sigma G τ q'.2.2.2) ^ 2) = q.2.1.2 ∧
      cf q'.1.1 * cf (sigma G τ q'.1.2) ^ 2 * cf q'.2.2.1 =
          cf q.2.2.1 * (cf q.1.1 * cf (sigma G τ q.1.2) ^ 2) ∧
      cf q'.1.1 * cf (sigma G τ q'.1.2) ^ 2 * q'.2.2.2 =
          q.2.2.2 * (cf q.2.1.1 * cf (sigma G τ q.2.1.2) ^ 2) ∧
      cf q'.2.1.1 * cf (sigma G τ q'.2.1.2) ^ 2 *
          (cf q'.2.2.1 * cf (sigma G τ q'.2.2.2) ^ 2) =
        cf q.2.1.1 * cf (sigma G τ q.2.1.2) ^ 2 *
          (cf q.2.2.1 * cf (sigma G τ q.2.2.2) ^ 2) := by
  rw [LocalEquation]
  exact tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem eq_zero_iff_of_mul_eq {B b p r : K} (hp : p ≠ 0) (hr : r ≠ 0)
    (h : B * p = r * b) : B = 0 ↔ b = 0 := by
  constructor
  · rintro rfl
    rw [zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr
  · rintro rfl
    rw [mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hp

/-- The explicit map solves the literal local equation at every input. -/
theorem local_map (q : Triple (G × K)) : LocalEquation (block G τ) q (map G τ q) := by
  obtain ⟨⟨lx, b1⟩, ⟨ly, b2⟩, ⟨lz, b3⟩⟩ := q
  rw [local_iff_scalar]
  have hx := cf_ne_zero lx
  have hy := cf_ne_zero ly
  have hz := cf_ne_zero lz
  have h1 := cf_ne_zero (sigma G τ b1)
  have h2 := cf_ne_zero (sigma G τ b2)
  have h3 := cf_ne_zero (sigma G τ b3)
  have hr := cf_ne_zero (sigma G τ (rawOf G τ (lx, b1) (ly, b2) (lz, b3)))
  have ht := cf_ne_zero (scaleOf G τ (lx, b1) (ly, b2) (lz, b3))
  -- the twists of the three output off-diagonal entries
  have s1 : sigma G τ (cf (scaleOf G τ (lx, b1) (ly, b2) (lz, b3) * ly / lz) * b1) =
      sigma G τ b1 := sigma_congr G τ (by simp [cf_ne_zero])
  have s2 : sigma G τ (rawOf G τ (lx, b1) (ly, b2) (lz, b3) /
      cf (lx * lz * sigma G τ b3 ^ 2)) = sigma G τ (rawOf G τ (lx, b1) (ly, b2) (lz, b3)) :=
    sigma_congr G τ (by simp [cf_ne_zero])
  have s3 : sigma G τ (b3 * cf (ly * sigma G τ b2 ^ 2 /
      (scaleOf G τ (lx, b1) (ly, b2) (lz, b3) * lx * sigma G τ b1 ^ 2))) = sigma G τ b3 :=
    sigma_congr G τ (by simp [cf_ne_zero])
  have hscale : cf (scaleOf G τ (lx, b1) (ly, b2) (lz, b3)) =
      cf (sigma G τ (rawOf G τ (lx, b1) (ly, b2) (lz, b3))) / cf (sigma G τ b2) := by
    rw [scaleOf, cf_div]
  have hraw : rawOf G τ (lx, b1) (ly, b2) (lz, b3) =
      b2 - cf ly ^ 2 * cf (sigma G τ b2) ^ 2 /
        (cf lx * cf lz * cf (sigma G τ b1) ^ 2) * b1 * b3 := by
    simp [rawOf, starOf]
  dsimp only [map]
  rw [s1, s2, s3]
  simp only [cf_mul, cf_div, cf_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [hraw]
    field_simp
    ring
  · field_simp
  · field_simp
  · rw [hscale]
    field_simp

/-- The original all-input/all-output local iff of the twisted family. The only hypothesis
is that `G` has no element of order two; it gives uniqueness of the diagonal rescaling. -/
theorem local_iff_map (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (q q' : Triple (G × K)) :
    LocalEquation (block G τ) q q' ↔ q' = map G τ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ local_map G τ q⟩
  obtain ⟨⟨lx, b1⟩, ⟨ly, b2⟩, ⟨lz, b3⟩⟩ := q
  obtain ⟨⟨lu, B1⟩, ⟨lv, B2⟩, ⟨lw, B3⟩⟩ := q'
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (local_iff_scalar G τ _ _).mp h
  dsimp only at e1 e2 e3 e4 e5 e6
  have hx := cf_ne_zero lx
  have hy := cf_ne_zero ly
  have hz := cf_ne_zero lz
  have hu := cf_ne_zero lu
  have hv := cf_ne_zero lv
  have hw := cf_ne_zero lw
  have h1 := cf_ne_zero (sigma G τ b1)
  have h2 := cf_ne_zero (sigma G τ b2)
  have h3 := cf_ne_zero (sigma G τ b3)
  -- the outer output entries vanish exactly when the outer input entries do
  have t1 : sigma G τ B1 = sigma G τ b1 :=
    sigma_congr G τ (eq_zero_iff_of_mul_eq hw hy e2)
  rw [t1] at e4 e5
  have t3 : sigma G τ B3 = sigma G τ b3 := by
    refine sigma_congr G τ (eq_zero_iff_of_mul_eq (p := cf lu * cf (sigma G τ b1) ^ 2)
      (r := cf ly * cf (sigma G τ b2) ^ 2) (mul_ne_zero hu (pow_ne_zero 2 h1))
      (mul_ne_zero hy (pow_ne_zero 2 h2)) ?_)
    linear_combination e5
  rw [t3] at e3 e6
  have e4' : cf lu * cf lw = cf lx * cf lz := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h1)
    linear_combination e4
  -- the product of the outer output entries is the input quantity `starOf`
  have hBB : B1 * B3 * (cf lx * cf lz * cf (sigma G τ b1) ^ 2) =
      cf ly ^ 2 * cf (sigma G τ b2) ^ 2 * b1 * b3 := by
    linear_combination (-(B1 * B3 * cf (sigma G τ b1) ^ 2)) * e4' +
      (cf lu * cf (sigma G τ b1) ^ 2 * B3) * e2 + (cf ly * b1) * e5
  have hstar : starOf G τ (lx, b1) (ly, b2) (lz, b3) = B1 * B3 := by
    simp only [starOf, cf_mul, cf_div, cf_pow]
    field_simp
    linear_combination -hBB
  have hraw : rawOf G τ (lx, b1) (ly, b2) (lz, b3) =
      B2 * (cf lx * cf lz * cf (sigma G τ b3) ^ 2) := by
    rw [rawOf, hstar]
    linear_combination (-1 : K) * e3 + B2 * cf (sigma G τ b3) ^ 2 * e4'
  have t2 : sigma G τ B2 = sigma G τ (rawOf G τ (lx, b1) (ly, b2) (lz, b3)) := by
    refine sigma_congr G τ ?_
    rw [hraw]
    simp [hx, hz, h3]
  rw [t2] at e6
  set r := rawOf G τ (lx, b1) (ly, b2) (lz, b3) with hr
  have hsr := cf_ne_zero (sigma G τ r)
  have e6' : cf lv * cf (sigma G τ r) ^ 2 * cf lw = cf ly * cf (sigma G τ b2) ^ 2 * cf lz := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h3)
    linear_combination e6
  -- the squares of the diagonal rescalings agree, hence the rescalings agree
  have e7 : cf lu ^ 2 * cf (sigma G τ b2) ^ 2 = cf lx ^ 2 * cf (sigma G τ r) ^ 2 := by
    apply mul_right_cancel₀ (mul_ne_zero hy hz)
    linear_combination (-(cf lu ^ 2)) * e6' +
      cf (sigma G τ r) ^ 2 * (cf lu * cf lw) * e1 +
      cf (sigma G τ r) ^ 2 * (cf lx * cf ly) * e4'
  have hg : (lu * sigma G τ b2 / (lx * sigma G τ r)) ^ 2 = 1 := by
    apply cf_injective
    simp only [cf_mul, cf_div, cf_pow, cf_one]
    field_simp
    linear_combination e7
  have hscale : scaleOf G τ (lx, b1) (ly, b2) (lz, b3) = sigma G τ r / sigma G τ b2 := rfl
  have hlu : cf lu = cf lx * cf (scaleOf G τ (lx, b1) (ly, b2) (lz, b3)) := by
    have hone := congrArg cf (hsq _ hg)
    simp only [cf_mul, cf_div, cf_one] at hone
    rw [hscale, cf_div]
    field_simp at hone ⊢
    linear_combination hone
  have ht := cf_ne_zero (scaleOf G τ (lx, b1) (ly, b2) (lz, b3))
  have hlv : cf lv = cf ly / cf (scaleOf G τ (lx, b1) (ly, b2) (lz, b3)) := by
    rw [hlu] at e1
    field_simp
    apply mul_left_cancel₀ hx
    linear_combination e1
  have hlw : cf lw = cf lz / cf (scaleOf G τ (lx, b1) (ly, b2) (lz, b3)) := by
    rw [hlu] at e4'
    field_simp
    apply mul_left_cancel₀ hx
    linear_combination e4'
  have hB1 : B1 = cf (scaleOf G τ (lx, b1) (ly, b2) (lz, b3) * ly / lz) * b1 := by
    rw [hlw] at e2
    simp only [cf_mul, cf_div]
    field_simp at e2 ⊢
    linear_combination e2
  have hB2 : B2 = r / cf (lx * lz * sigma G τ b3 ^ 2) := by
    simp only [cf_mul, cf_pow]
    field_simp
    linear_combination -hraw
  have hB3 : B3 = b3 * cf (ly * sigma G τ b2 ^ 2 /
      (scaleOf G τ (lx, b1) (ly, b2) (lz, b3) * lx * sigma G τ b1 ^ 2)) := by
    rw [hlu] at e5
    simp only [cf_mul, cf_div, cf_pow]
    field_simp
    linear_combination e5
  refine Prod.ext (Prod.ext (cf_injective ?_) hB1)
    (Prod.ext (Prod.ext (cf_injective ?_) hB2) (Prod.ext (cf_injective ?_) hB3))
  · simpa only [map, cf_mul] using hlu
  · simpa only [map, cf_div] using hlv
  · simpa only [map, cf_div] using hlw

/-! ### The two tetrahedron paths -/

variable {G τ}

private theorem rawOf_eq_zero_iff {x y z : G × K} (hy : y.2 = 0) :
    rawOf G τ x y z = 0 ↔ x.2 = 0 ∨ z.2 = 0 := by
  simp [rawOf, starOf, hy, cf_ne_zero]

private theorem scaleOf_of_ne {x y z : G × K} (hy : y.2 = 0) (hx : x.2 ≠ 0) (hz : z.2 ≠ 0) :
    scaleOf G τ x y z = τ := by
  have hr : rawOf G τ x y z ≠ 0 := fun h ↦ ((rawOf_eq_zero_iff hy).mp h).elim hx hz
  rw [scaleOf, sigma_of_ne_zero G τ hr, sigma_of_eq_zero G τ hy, div_one]

private theorem scaleOf_of_right {x y z : G × K} (hy : y.2 = 0) (hz : z.2 = 0) :
    scaleOf G τ x y z = 1 := by
  rw [scaleOf, sigma_of_eq_zero G τ ((rawOf_eq_zero_iff hy).mpr (Or.inr hz)),
    sigma_of_eq_zero G τ hy, div_one]

private theorem map_first_snd_eq_zero_iff (q : Triple (G × K)) :
    (map G τ q).1.2 = 0 ↔ q.1.2 = 0 := by
  simp [map, cf_ne_zero]

private theorem map_middle_snd_eq_zero_iff (q : Triple (G × K)) :
    (map G τ q).2.1.2 = 0 ↔ rawOf G τ q.1 q.2.1 q.2.2 = 0 := by
  simp [map, cf_ne_zero]

/-- Coordinate zero of the left path only involves the first two face updates. -/
theorem leftPath_zero {X : Type*} (R : Triple X → Triple X) (s : State X) :
    leftPath R s 0 = (R ((R (s 0, s 1, s 2)).1, s 3, s 4)).1 := by
  simp [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update]

/-- Coordinate zero of the right path involves all four face updates. -/
theorem rightPath_zero {X : Type*} (R : Triple X → Triple X) (s : State X) :
    rightPath R s 0 =
      (R ((R (s 0, (R (s 1, s 3, (R (s 2, s 4, s 5)).2.2)).2.1, (R (s 2, s 4, s 5)).2.1)).1,
        (R (s 1, s 3, (R (s 2, s 4, s 5)).2.2)).1, (R (s 2, s 4, s 5)).1)).1 := by
  simp [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update]

variable (G τ)

/-- The witness state: off-diagonal entries `(1,0,1,0,0,1)` over the identity diagonal. -/
def witness : State (G × K) := ![(1, 1), (1, 0), (1, 1), (1, 0), (1, 0), (1, 1)]

/-- On the witness state the first coordinate of the left path has diagonal label `τ`. -/
theorem leftPath_witness : (leftPath (map G τ) (witness G) 0).1 = τ := by
  rw [leftPath_zero]
  have e0 : witness G 0 = (1, 1) := rfl
  have e1 : witness G 1 = (1, 0) := rfl
  have e2 : witness G 2 = (1, 1) := rfl
  have e3 : witness G 3 = (1, 0) := rfl
  have e4 : witness G 4 = (1, 0) := rfl
  rw [e0, e1, e2, e3, e4]
  change (map G τ ((1, 1), (1, 0), (1, 1))).1.1 * scaleOf G τ _ _ _ = τ
  rw [scaleOf_of_right rfl rfl, mul_one]
  change (1 : G) * scaleOf G τ _ _ _ = τ
  rw [scaleOf_of_ne rfl one_ne_zero one_ne_zero, one_mul]

/-- On the witness state the first coordinate of the right path has diagonal label `τ²`. -/
theorem rightPath_witness : (rightPath (map G τ) (witness G) 0).1 = τ * τ := by
  rw [rightPath_zero]
  have e0 : witness G 0 = (1, 1) := rfl
  have e1 : witness G 1 = (1, 0) := rfl
  have e2 : witness G 2 = (1, 1) := rfl
  have e3 : witness G 3 = (1, 0) := rfl
  have e4 : witness G 4 = (1, 0) := rfl
  have e5 : witness G 5 = (1, 1) := rfl
  rw [e0, e1, e2, e3, e4, e5]
  set r1 := map G τ (((1 : G), (1 : K)), (1, 0), (1, 1)) with hr1
  set r2 := map G τ (((1 : G), (0 : K)), (1, 0), r1.2.2) with hr2
  set r3 := map G τ (((1 : G), (1 : K)), r2.2.1, r1.2.1) with hr3
  -- vanishing pattern of the off-diagonal entries along the path
  have r1a : r1.1.2 ≠ 0 := fun h ↦ one_ne_zero ((map_first_snd_eq_zero_iff _).mp h)
  have r1b : r1.2.1.2 ≠ 0 := fun h ↦
    ((rawOf_eq_zero_iff (x := ((1 : G), (1 : K))) (y := (1, 0)) (z := (1, 1)) rfl).mp
      ((map_middle_snd_eq_zero_iff _).mp h)).elim one_ne_zero one_ne_zero
  have r2a : r2.1.2 = 0 := (map_first_snd_eq_zero_iff _).mpr rfl
  have r2b : r2.2.1.2 = 0 :=
    (map_middle_snd_eq_zero_iff _).mpr ((rawOf_eq_zero_iff rfl).mpr (Or.inl rfl))
  have r3a : r3.1.2 ≠ 0 := fun h ↦ one_ne_zero ((map_first_snd_eq_zero_iff _).mp h)
  have r3l : r3.1.1 = τ := by
    change (1 : G) * scaleOf G τ _ _ _ = τ
    rw [scaleOf_of_ne r2b one_ne_zero r1b, one_mul]
  change r3.1.1 * scaleOf G τ r3.1 r2.1 r1.1 = τ * τ
  rw [scaleOf_of_ne r2a r3a r1a, r3l]

/-- The explicit map is not a tetrahedron map when the twist is nontrivial. -/
theorem not_isTetrahedronMap (hτ : τ ≠ 1) : ¬ IsTetrahedronMap (map G τ) := by
  intro h
  have he := congrArg Prod.fst (congrFun (h (witness G)) 0)
  rw [leftPath_witness, rightPath_witness] at he
  exact hτ (mul_left_cancel (a := τ) (by rw [mul_one]; exact he.symm))

/-- The literal invertible shared-family claim fails on the twisted carrier: every block is
invertible, the original local iff holds for every input and candidate output, and the
actual tetrahedron paths differ. -/
theorem not_claim (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (hτ : τ ≠ 1) :
    ¬ InvertibleLax.Claim K (G × K) := fun h ↦
  not_isTetrahedronMap G τ hτ
    (h (block G τ) (map G τ) (block_det_ne_zero G τ) (local_iff_map G τ hsq))

/-- The inclusion-family form of the same failure, on the set of blocks itself. -/
theorem not_inclusionClaim (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) (hτ : τ ≠ 1) :
    ¬ InvertibleLax.InclusionClaim K := fun h ↦
  not_claim G τ hsq hτ (InvertibleLax.claim_of_inclusion h (G × K))

end Twisted

end IntegrableSystems.Simplex.TGL2Finite
