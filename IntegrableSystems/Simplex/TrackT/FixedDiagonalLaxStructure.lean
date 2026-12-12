module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# Rigidity of globally solvable fixed-diagonal Lax families

With both fixed diagonal entries nonzero, global solvability of the literal local equation
forces every matrix into a single triangular orientation. Both off-diagonal labels may vary
initially. The argument retains characteristic two and uses actual local output identities.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxStructure

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K X : Type*} [Field K]

/-- The two independent off-diagonal labels in a fixed-diagonal family. -/
def matrix (a d b c : K) : Matrix (Fin 2) (Fin 2) K := !![a, b; c, d]

/-- Exactly the original increasing-output, decreasing-input local Lax equation. -/
def LocalEquation (a d : K) (b c : X → K) (q q' : Triple X) : Prop :=
  LaxEmbeddingBridge.LocalEquation (fun x ↦ matrix a d (b x) (c x)) q q'

private theorem forward_product (a d x y z p q r : K) :
    emb12 (matrix a d x p) * emb13 (matrix a d y q) * emb23 (matrix a d z r) =
      !![a ^ 2, a * (x + y * r), x * z + a * d * y;
        a * p, a * d + p * y * r, d * (z + p * y);
        q, d * r, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem reverse_product (a d x y z p q r : K) :
    emb23 (matrix a d z r) * emb13 (matrix a d y q) * emb12 (matrix a d x p) =
      !![a ^ 2, a * x, y;
        a * (p + z * q), a * d + x * z * q, d * z;
        a * d * q + p * r, d * (r + x * q), d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- All seven nonconstant entry equations of the actual local matrix relation. -/
theorem local_iff (a d : K) (b c : X → K) (q q' : Triple X) :
    LocalEquation a d b c q q' ↔
      a * (b q'.1 + b q'.2.1 * c q'.2.2) = a * b q.1 ∧
      b q'.1 * b q'.2.2 + a * d * b q'.2.1 = b q.2.1 ∧
      a * c q'.1 = a * (c q.1 + b q.2.2 * c q.2.1) ∧
      c q'.1 * b q'.2.1 * c q'.2.2 = b q.1 * b q.2.2 * c q.2.1 ∧
      d * (b q'.2.2 + c q'.1 * b q'.2.1) = d * b q.2.2 ∧
      c q'.2.1 = a * d * c q.2.1 + c q.1 * c q.2.2 ∧
      d * c q'.2.2 = d * (c q.2.2 + b q.1 * c q.2.1) := by
  rw [LocalEquation, LaxEmbeddingBridge.LocalEquation, forward_product, reverse_product]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 0 1) h, congrArg (fun M ↦ M 0 2) h,
      congrArg (fun M ↦ M 1 0) h, add_left_cancel (congrArg (fun M ↦ M 1 1) h),
      congrArg (fun M ↦ M 1 2) h, congrArg (fun M ↦ M 2 0) h,
      congrArg (fun M ↦ M 2 1) h⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact h1
      | exact h2
      | exact h3
      | exact h5
      | exact h6
      | exact h7
      | exact congrArg (a * d + ·) h4
      | rfl

/-- The products of the two labels at each outer output equal those at the corresponding
outer input, on the regular diagonal chart. -/
theorem outer_products_of_local (a d : K) (b c : X → K) (ha : a ≠ 0) (hd : d ≠ 0)
    (q q' : Triple X) (h : LocalEquation a d b c q q') :
    b q'.1 * c q'.1 = b q.1 * c q.1 ∧ b q'.2.2 * c q'.2.2 = b q.2.2 * c q.2.2 := by
  obtain ⟨h1, _, h3, h4, h5, _, h7⟩ := (local_iff a d b c q q').mp h
  have h1' := mul_left_cancel₀ ha h1
  have h3' := mul_left_cancel₀ ha h3
  have h5' := mul_left_cancel₀ hd h5
  have h7' := mul_left_cancel₀ hd h7
  constructor
  · linear_combination c q'.1 * h1' - h4 + b q.1 * h3'
  · linear_combination c q'.2.2 * h5' - h4 + b q.2.2 * h7'

/-- A necessary identity involving only the original three input labels. No output
regularity or division by an off-diagonal label is assumed. -/
theorem input_identity_of_local (a d : K) (b c : X → K) (ha : a ≠ 0) (hd : d ≠ 0)
    (q q' : Triple X) (h : LocalEquation a d b c q q') :
    b q.2.1 * (c q.1 + b q.2.2 * c q.2.1) * (c q.2.2 + b q.1 * c q.2.1) =
      b q.1 * b q.2.2 * (c q.1 * c q.2.2 + a * d * c q.2.1) := by
  obtain ⟨_, h2, h3, h4, _, _, h7⟩ := (local_iff a d b c q q').mp h
  have h3' := mul_left_cancel₀ ha h3
  have h7' := mul_left_cancel₀ hd h7
  obtain ⟨hu, hw⟩ := outer_products_of_local a d b c ha hd q q' h
  rw [← h3', ← h7']
  linear_combination -(c q'.1 * c q'.2.2) * h2 + (a * d) * h4 +
    (b q'.2.2 * c q'.2.2) * hu + (b q.1 * c q.1) * hw

private theorem diagonal_constraint (B C t : K) (hB : B ≠ 0) (hC : C ≠ 0)
    (h : B * (C + B * C) * (C + B * C) = B * B * (C * C + t * C)) :
    C * (1 + B + B ^ 2) = B * t := by
  apply mul_left_cancel₀ (mul_ne_zero hB hC)
  linear_combination h

private theorem nonzero_labels_impossible (B C t U V : K) (hB : B ≠ 0) (hC : C ≠ 0)
    (hUV : U * V = B * C) (hV : V = C * (1 + B))
    (hD0 : C * (1 + B + B ^ 2) = B * t)
    (hD1 : V * (1 + U + U ^ 2) = U * t)
    (hE : B * (V + U * C) * (V + U * C) = U * U * (V * V + t * C)) : False := by
  have hV0 : V ≠ 0 := right_ne_zero_of_mul (hUV.trans_ne (mul_ne_zero hB hC))
  have hS : 1 + B ≠ 0 := right_ne_zero_of_mul (hV.symm.trans_ne hV0)
  have hU : U = B / (1 + B) := by
    apply (eq_div_iff hS).mpr
    apply mul_right_cancel₀ hC
    rw [hV] at hUV
    linear_combination hUV
  have hD1' : C * (1 + 3 * B + 3 * B ^ 2) = B * t := by
    calc
      _ = (1 + B) * (V * (1 + U + U ^ 2)) := by
        rw [hV, hU]
        field_simp [hS]
        ring
      _ = (1 + B) * (U * t) := congrArg ((1 + B) * ·) hD1
      _ = B * t := by rw [hU]; field_simp [hS]
  have htwo : (2 : K) = 0 := by
    apply (mul_eq_zero.mp (show (2 : K) * (C * B * (1 + B)) = 0 from ?_)).resolve_right
      (mul_ne_zero (mul_ne_zero hC hB) hS)
    linear_combination hD1' - hD0
  have hE' : B * C ^ 2 * ((1 + B) ^ 2 + B) ^ 2 =
      B ^ 2 * C ^ 2 * (1 + B) ^ 2 + B ^ 2 * t * C := by
    calc
      _ = (1 + B) ^ 2 * (B * (V + U * C) * (V + U * C)) := by
        rw [hV, hU]
        field_simp [hS]
      _ = (1 + B) ^ 2 * (U * U * (V * V + t * C)) :=
        congrArg ((1 + B) ^ 2 * ·) hE
      _ = _ := by rw [hV, hU]; field_simp [hS]
  have hP : ((1 + B) ^ 2 + B) ^ 2 - B * (1 + B) ^ 2 - (1 + B + B ^ 2) = 0 := by
    apply (mul_eq_zero.mp (show B * C ^ 2 *
      (((1 + B) ^ 2 + B) ^ 2 - B * (1 + B) ^ 2 - (1 + B + B ^ 2)) = 0 from ?_)).resolve_left
      (mul_ne_zero hB (pow_ne_zero 2 hC))
    linear_combination hE' - (B * C) * hD0
  apply (mul_ne_zero (pow_ne_zero 3 hB) hS)
  linear_combination hP - (2 * B + 4 * B ^ 2 + 2 * B ^ 3) * htwo

/-- Global local solvability on the nonzero diagonal chart forces at least one off-diagonal
entry to vanish at every point, including in characteristic two. Uniqueness is not used. -/
theorem pointwise_product_zero_of_solvable (a d : K) (b c : X → K) (had : a * d ≠ 0)
    (h : ∀ q : Triple X, ∃ q', LocalEquation a d b c q q') (x : X) : b x * c x = 0 := by
  have ha := left_ne_zero_of_mul had
  have hd := right_ne_zero_of_mul had
  have hI (x y z : X) :
      b y * (c x + b z * c y) * (c z + b x * c y) =
        b x * b z * (c x * c z + a * d * c y) := by
    obtain ⟨q', hq'⟩ := h (x, y, z)
    exact input_identity_of_local a d b c ha hd (x, y, z) q' hq'
  by_contra hbc
  have hB := left_ne_zero_of_mul hbc
  have hC := right_ne_zero_of_mul hbc
  obtain ⟨q', hq'⟩ := h (x, x, x)
  have hUV : b q'.1 * c q'.1 = b x * c x :=
    (outer_products_of_local a d b c ha hd (x, x, x) q' hq').1
  have hV : c q'.1 = c x * (1 + b x) := by
    have he := mul_left_cancel₀ ha ((local_iff a d b c (x, x, x) q').mp hq').2.2.1
    linear_combination he
  have hU0 := left_ne_zero_of_mul (hUV.trans_ne hbc)
  have hV0 := right_ne_zero_of_mul (hUV.trans_ne hbc)
  exact nonzero_labels_impossible (b x) (c x) (a * d) (b q'.1) (c q'.1) hB hC hUV hV
    (diagonal_constraint _ _ _ hB hC (hI x x x))
    (diagonal_constraint _ _ _ hU0 hV0 (hI q'.1 q'.1 q'.1)) (hI q'.1 x q'.1)

/-- A globally solvable family with nonzero fixed diagonal product lies in one common
triangular orientation. Arbitrary carriers and every field characteristic are included.
The hypothesis is existence for every original local input, without uniqueness. -/
theorem axis_dichotomy_of_solvable (a d : K) (b c : X → K) (had : a * d ≠ 0)
    (h : ∀ q : Triple X, ∃ q', LocalEquation a d b c q q') :
    (∀ x, b x = 0) ∨ (∀ x, c x = 0) := by
  by_cases hb : ∀ x, b x = 0
  · exact Or.inl hb
  · push Not at hb
    obtain ⟨x, hx⟩ := hb
    refine Or.inr (fun y ↦ ?_)
    by_contra hy
    have hc := (mul_eq_zero.mp (pointwise_product_zero_of_solvable a d b c had h x)).resolve_left hx
    have hb :=
      (mul_eq_zero.mp (pointwise_product_zero_of_solvable a d b c had h y)).resolve_right hy
    obtain ⟨q', hq'⟩ := h (x, y, x)
    have he := input_identity_of_local a d b c (left_ne_zero_of_mul had)
      (right_ne_zero_of_mul had) (x, y, x) q' hq'
    simp only [hb, hc, zero_mul, mul_zero, zero_add] at he
    exact (mul_ne_zero (mul_ne_zero hx hx) (mul_ne_zero had hy)) he.symm

/-- A genuinely two-label scalar family fails the original local existence premise:
`[[1,x],[x,1]]` has no output at the input `(1,1,1)`, over every field. -/
theorem symmetric_no_local_output (q' : Triple K) :
    ¬ LocalEquation 1 1 id id (1, 1, 1) q' := by
  intro h
  have hi := input_identity_of_local 1 1 id id one_ne_zero one_ne_zero (1, 1, 1) q' h
  have htwo : (2 : K) = 0 := by
    dsimp at hi
    linear_combination hi
  have hu : q'.1 = 0 := by
    have he := ((local_iff 1 1 id id (1, 1, 1) q').mp h).2.2.1
    dsimp at he
    linear_combination he + htwo
  have hp := (outer_products_of_local 1 1 id id one_ne_zero one_ne_zero (1, 1, 1) q' h).1
  simp [hu] at hp

end IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxStructure
