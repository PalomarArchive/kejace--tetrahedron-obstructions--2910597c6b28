module

public import IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxStructure
public import IntegrableSystems.Simplex.TrackT.LaxOutputSeparation
public import IntegrableSystems.Simplex.TrackT.FirstCompanionEntwining

/-!
# The singular fixed-diagonal Lax family with constant nonzero label product

For `[[0,b(x)],[c(x),d]]`, with nonzero `d` and constant nonzero `b(x)*c(x)`,
the actual canonical six-factor product recovers all six matrix labels. Original local
uniqueness separates labels at actual outputs, without a global injective-label premise.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ReciprocalLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple FixedDiagonalLaxStructure

variable {K X : Type*} [Field K]

set_option maxHeartbeats 1000000 in
/-- The actual six-factor product for the zero first-diagonal family, before imposing
any relation between the two off-diagonal labels. -/
theorem canonical_product_formula (d : K) (b c : X → K) (s : State X) :
    canonicalProduct (LaxEmbeddingBridge.factor (fun x ↦ matrix 0 d (b x) (c x))) s =
      !![0, 0, 0, b (s 0) * b (s 2) * b (s 5);
        0, 0, c (s 0) * (b (s 1) * c (s 2) * b (s 4) * c (s 5)),
          d * (b (s 2) * b (s 5) + c (s 0) * b (s 1) * b (s 5) +
            c (s 0) * b (s 1) * c (s 2) * b (s 4));
        0, c (s 4) * b (s 3) * c (s 1),
          d * c (s 5) * (b (s 4) * c (s 2) + b (s 3) * c (s 1)),
          d ^ 2 * (b (s 5) + b (s 4) * c (s 2) + b (s 3) * c (s 1));
        c (s 3), d * c (s 4), d ^ 2 * c (s 5), d ^ 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [canonicalProduct, word, LaxEmbeddingBridge.factor, LaxEmbeddingBridge.planeFactor,
      matrix, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf
  simp only [true_or]

private theorem upper_eq_of_lower_eq (κ : K) (b c : X → K) (hκ : κ ≠ 0)
    (hp : ∀ x, b x * c x = κ) (x y : X) (he : c x = c y) : b x = b y := by
  apply mul_right_cancel₀ (right_ne_zero_of_mul ((hp y).trans_ne hκ))
  rw [← he]
  exact (hp x).trans (by rw [he, hp])

/-- The actual canonical product recovers every matrix label on the nonzero constant-product
slice. This does not assume that carrier points are determined by their matrix labels. -/
theorem canonical_matrix_recovery (d κ : K) (b c : X → K) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (hp : ∀ x, b x * c x = κ) (s t : State X)
    (he : canonicalProduct (LaxEmbeddingBridge.factor (fun x ↦ matrix 0 d (b x) (c x))) s =
      canonicalProduct (LaxEmbeddingBridge.factor (fun x ↦ matrix 0 d (b x) (c x))) t) :
    ∀ i, matrix 0 d (b (s i)) (c (s i)) = matrix 0 d (b (t i)) (c (t i)) := by
  have hb (x : X) := left_ne_zero_of_mul ((hp x).trans_ne hκ)
  have hc (x : X) := right_ne_zero_of_mul ((hp x).trans_ne hκ)
  rw [canonical_product_formula, canonical_product_formula] at he
  have e3 : c (s 3) = c (t 3) := congrArg (fun M ↦ M 3 0) he
  have h4 : d * c (s 4) = d * c (t 4) := congrArg (fun M ↦ M 3 1) he
  have e4 := mul_left_cancel₀ hd h4
  have h5 : d ^ 2 * c (s 5) = d ^ 2 * c (t 5) := congrArg (fun M ↦ M 3 2) he
  have e5 := mul_left_cancel₀ (pow_ne_zero 2 hd) h5
  have b3 := upper_eq_of_lower_eq κ b c hκ hp _ _ e3
  have b4 := upper_eq_of_lower_eq κ b c hκ hp _ _ e4
  have h1 : c (s 4) * b (s 3) * c (s 1) = c (t 4) * b (t 3) * c (t 1) :=
    congrArg (fun M ↦ M 2 1) he
  rw [e4, b3] at h1
  have e1 := mul_left_cancel₀ (mul_ne_zero (hc _) (hb _)) h1
  have b1 := upper_eq_of_lower_eq κ b c hκ hp _ _ e1
  have h2 : d * c (s 5) * (b (s 4) * c (s 2) + b (s 3) * c (s 1)) =
      d * c (t 5) * (b (t 4) * c (t 2) + b (t 3) * c (t 1)) :=
    congrArg (fun M ↦ M 2 2) he
  rw [e5, b4, b3, e1] at h2
  have e2 := mul_left_cancel₀ (hb _)
    (add_right_cancel (mul_left_cancel₀ (mul_ne_zero hd (hc _)) h2))
  have h0 : c (s 0) * (b (s 1) * c (s 2) * b (s 4) * c (s 5)) =
      c (t 0) * (b (t 1) * c (t 2) * b (t 4) * c (t 5)) :=
    congrArg (fun M ↦ M 1 2) he
  rw [b1, e2, b4, e5] at h0
  have e0 := mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hb _) (hc _)) (hb _)) (hc _)) h0
  have ec (i : Fin 6) : c (s i) = c (t i) := by fin_cases i <;> assumption
  intro i
  rw [upper_eq_of_lower_eq κ b c hκ hp _ _ (ec i), ec i]

/-- The original literal Lax implication for the singular first diagonal and nonzero
constant off-diagonal product. Arbitrary carriers and duplicate labels are permitted;
only the original local iff separates labels at actual path outputs. -/
theorem zeroFirstDiagonal_constantProduct (d κ : K) (b c : X → K)
    (R : Triple X → Triple X) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (hp : ∀ x, b x * c x = κ)
    (h : ∀ q q' : Triple X,
      emb12 (matrix 0 d (b q'.1) (c q'.1)) * emb13 (matrix 0 d (b q'.2.1) (c q'.2.1)) *
          emb23 (matrix 0 d (b q'.2.2) (c q'.2.2)) =
        emb23 (matrix 0 d (b q.2.2) (c q.2.2)) * emb13 (matrix 0 d (b q.2.1) (c q.2.1)) *
          emb12 (matrix 0 d (b q.1) (c q.1)) ↔ q' = R q) : IsTetrahedronMap R :=
  LaxOutputSeparation.tetrahedron_of_local_iff_of_matrix_recovery
    (fun x ↦ matrix 0 d (b x) (c x)) R h
    (canonical_matrix_recovery d κ b c hd hκ hp)

/-- The scalar formula forced on the lower labels by the literal singular local equation. -/
def scalarMap (κ : K) (q : Triple K) : Triple K :=
  (κ * q.1 * q.2.1 / (q.1 * q.2.2 + κ * q.2.1), q.1 * q.2.2,
    (q.1 * q.2.2 + κ * q.2.1) / q.1)

/-- Every actual local solution forces its rational denominator to be nonzero and gives
the stated lower-label formula. No extra chart assumption is imposed on an actual input. -/
theorem local_label_formula (d κ : K) (b c : X → K) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (hp : ∀ x, b x * c x = κ) (q q' : Triple X)
    (h : LocalEquation 0 d b c q q') :
    c q.1 * c q.2.2 + κ * c q.2.1 ≠ 0 ∧
      (c q'.1, c q'.2.1, c q'.2.2) = scalarMap κ (c q.1, c q.2.1, c q.2.2) := by
  have hc (x : X) := right_ne_zero_of_mul ((hp x).trans_ne hκ)
  obtain ⟨_, h2, _, _, _, h6, h7⟩ := (local_iff 0 d b c q q').mp h
  simp only [zero_mul, add_zero, zero_add] at h2 h6
  have hw := mul_left_cancel₀ hd h7
  have hs : c q.1 * c q'.2.2 = c q.1 * c q.2.2 + κ * c q.2.1 := by
    linear_combination c q.1 * hw + c q.2.1 * hp q.1
  have hs0 := hs.symm.trans_ne (mul_ne_zero (hc _) (hc _))
  have hup : c q'.1 * c q'.2.2 = κ * c q.2.1 := by
    apply mul_left_cancel₀ hκ
    linear_combination -(c q'.1 * c q'.2.2 * c q.2.1) * h2 +
      (b q'.2.2 * c q'.2.2 * c q.2.1) * hp q'.1 + κ * c q.2.1 * hp q'.2.2 -
      (c q'.1 * c q'.2.2) * hp q.2.1
  refine ⟨hs0, Prod.ext ?_ (Prod.ext h6 ?_)⟩
  · apply (eq_div_iff hs0).mpr
    linear_combination -c q'.1 * hs + c q.1 * hup
  · apply (eq_div_iff (hc q.1)).mpr
    linear_combination hs

/-- Reversing both triples exchanges the two fixed diagonals in the literal local equation.
This is the entry-level transpose-and-coordinate-reversal identity; no inverse map is used. -/
theorem local_reflection_iff (a d : K) (b c : X → K) (q q' : Triple X) :
    LocalEquation a d b c q q' ↔ LocalEquation d a b c
      (FirstCompanionEntwining.reverseTriple q) (FirstCompanionEntwining.reverseTriple q') := by
  simp only [local_iff, FirstCompanionEntwining.reverseTriple]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h5
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h2
    · exact h7
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h4
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h1
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using h6
    · exact h3

/-- The opposite single-zero diagonal follows by actual coordinate reflection, retaining
the original global local iff and without assuming that the local map is invertible. -/
theorem zeroSecondDiagonal_constantProduct (a κ : K) (b c : X → K)
    (R : Triple X → Triple X) (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hp : ∀ x, b x * c x = κ)
    (h : ∀ q q' : Triple X,
      emb12 (matrix a 0 (b q'.1) (c q'.1)) * emb13 (matrix a 0 (b q'.2.1) (c q'.2.1)) *
          emb23 (matrix a 0 (b q'.2.2) (c q'.2.2)) =
        emb23 (matrix a 0 (b q.2.2) (c q.2.2)) * emb13 (matrix a 0 (b q.2.1) (c q.2.1)) *
          emb12 (matrix a 0 (b q.1) (c q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  have hl : ∀ q q', LocalEquation a 0 b c q q' ↔ q' = R q := h
  have hr : ∀ q q', LocalEquation 0 a b c q q' ↔
      q' = FirstCompanionEntwining.reflect R q := by
    intro q q'
    rw [local_reflection_iff, hl]
    constructor <;> intro he
    all_goals
      simpa only [FirstCompanionEntwining.reverseTriple, FirstCompanionEntwining.reflect,
        Function.comp_apply] using congrArg FirstCompanionEntwining.reverseTriple he
  have ht := zeroFirstDiagonal_constantProduct a κ b c
    (FirstCompanionEntwining.reflect R) ha hκ hp hr
  simpa only [FirstCompanionEntwining.reflect_reflect] using
    FirstCompanionEntwining.reflect_tetrahedron (FirstCompanionEntwining.reflect R) ht

end IntegrableSystems.Simplex.TrackT.ReciprocalLaxFolklore
