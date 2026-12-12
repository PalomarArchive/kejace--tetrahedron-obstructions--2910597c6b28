module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import IntegrableSystems.Simplex.TrackT.FirstCompanionEntwining
public import Mathlib.Tactic

/-!
# Literal local equations with both diagonal entries varying

Both off-diagonal entries are fixed. The exact entry equations and coordinate reflection
retain arbitrary diagonal labels, including all singular and empty-carrier cases.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FixedOffDiagonalLaxLocal

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K X : Type*} [Field K]

/-- Two varying diagonal entries and two fixed off-diagonal constants. -/
def matrix (b c s t : K) : Matrix (Fin 2) (Fin 2) K := !![s, b; c, t]

/-- The original literal local Lax equation for the two diagonal label maps. -/
def LocalEquation (b c : K) (a d : X → K) (q q' : Triple X) : Prop :=
  LaxEmbeddingBridge.LocalEquation (fun x ↦ matrix b c (a x) (d x)) q q'

private theorem forward_product (b c au du av dv aw dw : K) :
    emb12 (matrix b c au du) * emb13 (matrix b c av dv) * emb23 (matrix b c aw dw) =
      !![au * av, b * (aw + c * au), b ^ 2 + b * au * dw;
        c * av, du * aw + b * c ^ 2, b * (du + c * dw);
        c, c * dv, dv * dw] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem reverse_product (b c ax dx ay dy az dz : K) :
    emb23 (matrix b c az dz) * emb13 (matrix b c ay dy) * emb12 (matrix b c ax dx) =
      !![ax * ay, b * ay, b;
        c * (b * ax + az), b ^ 2 * c + az * dx, b * dy;
        c * (dz * ax + c), c * (b * dz + dx), dz * dy] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- All nine actual entry constraints of the original matrix relation. -/
theorem local_iff (b c : K) (a d : X → K) (q q' : Triple X) :
    LocalEquation b c a d q q' ↔
      a q'.1 * a q'.2.1 = a q.1 * a q.2.1 ∧
      b * (a q'.2.2 + c * a q'.1) = b * a q.2.1 ∧
      b ^ 2 + b * a q'.1 * d q'.2.2 = b ∧
      c * a q'.2.1 = c * (b * a q.1 + a q.2.2) ∧
      d q'.1 * a q'.2.2 + b * c ^ 2 = b ^ 2 * c + a q.2.2 * d q.1 ∧
      b * (d q'.1 + c * d q'.2.2) = b * d q.2.1 ∧
      c = c * (d q.2.2 * a q.1 + c) ∧
      c * d q'.2.1 = c * (b * d q.2.2 + d q.1) ∧
      d q'.2.1 * d q'.2.2 = d q.2.2 * d q.2.1 := by
  rw [LocalEquation, LaxEmbeddingBridge.LocalEquation, forward_product, reverse_product]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 0 0) h, congrArg (fun M ↦ M 0 1) h,
      congrArg (fun M ↦ M 0 2) h, congrArg (fun M ↦ M 1 0) h,
      congrArg (fun M ↦ M 1 1) h, congrArg (fun M ↦ M 1 2) h,
      congrArg (fun M ↦ M 2 0) h, congrArg (fun M ↦ M 2 1) h,
      congrArg (fun M ↦ M 2 2) h⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact h1
      | exact h2
      | exact h3
      | exact h4
      | exact h5
      | exact h6
      | exact h7
      | exact h8
      | exact h9

/-- Transposition followed by coordinate reversal exchanges the two diagonal label maps.
The local triple is reflected on both sides; no inverse of a local map is involved. -/
theorem local_reflection_iff (b c : K) (a d : X → K) (q q' : Triple X) :
    LocalEquation b c a d q q' ↔ LocalEquation b c d a
      (FirstCompanionEntwining.reverseTriple q) (FirstCompanionEntwining.reverseTriple q') := by
  simp only [local_iff, FirstCompanionEntwining.reverseTriple]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  all_goals
    refine ⟨?_, h6, ?_, h8, ?_, h2, ?_, h4, ?_⟩
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h9
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h3
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h5
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h7
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h1

/-- With nonzero lower off-diagonal constant, the actual input-only entry fixes every
cross product of the two diagonal labels. Global existence is sufficient. -/
theorem cross_products_of_lower_ne_zero (b c : K) (a d : X → K) (hc : c ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation b c a d q q') (x z : X) :
    a x * d z = 1 - c := by
  obtain ⟨q', hq'⟩ := hs (x, x, z)
  have he := ((local_iff b c a d (x, x, z) q').mp hq').2.2.2.2.2.2.1
  apply mul_left_cancel₀ hc
  linear_combination -he

private theorem upper_input_cross (b : K) (a d : X → K) (hb : b ≠ 0)
    (q q' : Triple X) (h : LocalEquation b 0 a d q q') :
    a q.2.2 * d q.1 = a q.2.1 * d q.2.1 := by
  obtain ⟨_, h2, _, _, h5, h6, _, _, _⟩ := (local_iff b 0 a d q q').mp h
  simp only [zero_mul, add_zero] at h2 h6
  have hw := mul_left_cancel₀ hb h2
  have hu := mul_left_cancel₀ hb h6
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] at h5
  rw [hw, hu] at h5
  exact h5.symm.trans (mul_comm _ _)

/-- With zero lower and nonzero upper off-diagonal constant, global existence again fixes
every diagonal cross product. The constant is identified at an actual local output. -/
theorem cross_products_of_upper_ne_zero (b : K) (a d : X → K) (hb : b ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation b 0 a d q q') (x z : X) :
    a x * d z = 1 - b := by
  have hcross (r y s : X) : a r * d s = a y * d y := by
    obtain ⟨q', hq'⟩ := hs (s, y, r)
    exact upper_input_cross b a d hb (s, y, r) q' hq'
  obtain ⟨q', hq'⟩ := hs (x, x, z)
  have he := ((local_iff b 0 a d (x, x, z) q').mp hq').2.2.1
  have hout : a q'.1 * d q'.2.2 = 1 - b := by
    apply mul_left_cancel₀ hb
    linear_combination he
  exact (hcross x x z).trans ((hcross q'.1 x q'.2.2).symm.trans hout)

private theorem structure_of_cross (a d : X → K) (κ : K)
    (h : ∀ x z, a x * d z = κ) :
    ((∀ x y, a x = a y) ∧ (∀ x y, d x = d y)) ∨ (∀ x, a x = 0) ∨ (∀ x, d x = 0) := by
  by_cases hκ : κ = 0
  · by_cases ha : ∀ x, a x = 0
    · exact Or.inr (Or.inl ha)
    · push Not at ha
      obtain ⟨x, hx⟩ := ha
      exact Or.inr (Or.inr (fun z ↦ (mul_eq_zero.mp ((h x z).trans hκ)).resolve_left hx))
  · refine Or.inl ⟨?_, ?_⟩
    · intro x y
      apply mul_right_cancel₀ (right_ne_zero_of_mul ((h x x).trans_ne hκ))
      exact (h x x).trans (h y x).symm
    · intro x y
      apply mul_left_cancel₀ (left_ne_zero_of_mul ((h x x).trans_ne hκ))
      exact (h x x).trans (h x y).symm

/-- Global existence classifies every fixed-off-diagonal family into commuting diagonal
matrices, two constant diagonal labels, or one identically zero diagonal label.
No uniqueness, invertibility, characteristic or nonempty-carrier hypothesis is used. -/
theorem structure_of_solvable (b c : K) (a d : X → K)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation b c a d q q') :
    (b = 0 ∧ c = 0) ∨ ((∀ x y, a x = a y) ∧ (∀ x y, d x = d y)) ∨
      (∀ x, a x = 0) ∨ (∀ x, d x = 0) := by
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · exact Or.inl ⟨hb, rfl⟩
    · exact Or.inr (structure_of_cross a d (1 - b)
        (cross_products_of_upper_ne_zero b a d hb hs))
  · exact Or.inr (structure_of_cross a d (1 - c)
      (cross_products_of_lower_ne_zero b c a d hc hs))

end IntegrableSystems.Simplex.TrackT.FixedOffDiagonalLaxLocal
