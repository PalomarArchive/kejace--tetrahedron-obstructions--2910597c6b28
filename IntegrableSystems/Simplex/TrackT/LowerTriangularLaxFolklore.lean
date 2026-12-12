module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import IntegrableSystems.Simplex.TrackT.SergeevAlpha
public import Mathlib.Tactic

/-!
# The lower-triangular boundary of the fixed-diagonal Lax problem

The original local equation determines the label map `(x, a*d*y+x*z, z)`.
Original uniqueness supplies label injectivity on the regular diagonal stratum;
on a singular diagonal, a free outer output forces the carrier to be subsingleton.
This supplies the lower axis for the two-label fixed-diagonal classification.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LowerTriangularLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K X : Type*} [Field K]

/-- A fixed-diagonal lower-triangular family. -/
def matrix (a d t : K) : Matrix (Fin 2) (Fin 2) K := !![a, 0; t, d]

/-- The literal equation in the original folklore orientation. -/
def LocalEquation (a d : K) (c : X → K) (q q' : Triple X) : Prop :=
  LaxEmbeddingBridge.LocalEquation (fun x ↦ matrix a d (c x)) q q'

private theorem forward_product (a d u v w : K) :
    emb12 (matrix a d u) * emb13 (matrix a d v) * emb23 (matrix a d w) =
      !![a ^ 2, 0, 0; a * u, a * d, 0; v, d * w, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem reverse_product (a d x y z : K) :
    emb23 (matrix a d z) * emb13 (matrix a d y) * emb12 (matrix a d x) =
      !![a ^ 2, 0, 0; a * x, a * d, 0; a * d * y + x * z, d * z, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The exact scalar equations retain the original increasing-output orientation. -/
theorem local_iff (a d : K) (c : X → K) (q q' : Triple X) :
    LocalEquation a d c q q' ↔
      a * c q'.1 = a * c q.1 ∧
      c q'.2.1 = a * d * c q.2.1 + c q.1 * c q.2.2 ∧
      d * c q'.2.2 = d * c q.2.2 := by
  rw [LocalEquation, LaxEmbeddingBridge.LocalEquation, forward_product, reverse_product]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 1 0) h, congrArg (fun M ↦ M 2 0) h,
      congrArg (fun M ↦ M 2 1) h⟩
  · rintro ⟨h1, h2, h3⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h1 | exact h2 | exact h3 | rfl

/-- If a diagonal entry vanishes, the corresponding outer output is free. Original
global uniqueness therefore forces the carrier to be subsingleton. -/
theorem subsingleton_of_singular (a d : K) (c : X → K) (R : Triple X → Triple X)
    (had : a * d = 0)
    (h : ∀ q q', LocalEquation a d c q q' ↔ q' = R q) : Subsingleton X := by
  constructor
  intro x y
  let q : Triple X := (x, x, x)
  have he := (local_iff a d c q (R q)).mp ((h q (R q)).mpr rfl)
  rcases mul_eq_zero.mp had with ha | hd
  · have hx : LocalEquation a d c q (x, (R q).2.1, (R q).2.2) := by
      rw [local_iff]
      simpa only [ha, zero_mul] using he
    have hy : LocalEquation a d c q (y, (R q).2.1, (R q).2.2) := by
      rw [local_iff]
      simpa only [ha, zero_mul] using he
    exact congrArg (fun t : Triple X ↦ t.1)
      (((h q _).mp hx).trans ((h q _).mp hy).symm)
  · have hx : LocalEquation a d c q ((R q).1, (R q).2.1, x) := by
      rw [local_iff]
      simpa only [hd, mul_zero, zero_mul] using he
    have hy : LocalEquation a d c q ((R q).1, (R q).2.1, y) := by
      rw [local_iff]
      simpa only [hd, mul_zero, zero_mul] using he
    exact congrArg (fun t : Triple X ↦ t.2.2)
      (((h q _).mp hx).trans ((h q _).mp hy).symm)

/-- Nonzero first diagonal and original local uniqueness force label injectivity. -/
theorem label_injective (a d : K) (c : X → K) (R : Triple X → Triple X) (ha : a ≠ 0)
    (h : ∀ q q', LocalEquation a d c q q' ↔ q' = R q) : Function.Injective c := by
  intro x y hxy
  let q : Triple X := (x, x, x)
  have he := (local_iff a d c q (R q)).mp ((h q (R q)).mpr rfl)
  have hu : c (R q).1 = c x := mul_left_cancel₀ ha he.1
  have hx : LocalEquation a d c q (x, (R q).2.1, (R q).2.2) := by
    rw [local_iff]
    simpa only [hu] using he
  have hy : LocalEquation a d c q (y, (R q).2.1, (R q).2.2) := by
    rw [local_iff]
    simpa only [hu, ← hxy] using he
  exact congrArg (fun t : Triple X ↦ t.1)
    (((h q _).mp hx).trans ((h q _).mp hy).symm)

/-- Apply a label function to the three components. -/
def labelTriple {Y : Type*} (c : X → Y) (q : Triple X) : Triple Y :=
  (c q.1, c q.2.1, c q.2.2)

/-- The original lower-triangular local equation gives the proved scalar tetrahedron
map on labels, with parameter exactly the diagonal product. -/
theorem label_semiconj (a d : K) (c : X → K) (R : Triple X → Triple X)
    (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ q, LocalEquation a d c q (R q)) (q : Triple X) :
    labelTriple c (R q) = SergeevAlpha.map (a * d) (labelTriple c q) := by
  have he := (local_iff a d c q (R q)).mp (h q)
  exact Prod.ext (mul_left_cancel₀ ha he.1)
    (Prod.ext he.2.1 (mul_left_cancel₀ hd he.2.2))

/-- The tetrahedron identity transports through an injective component label whenever the triple
updates commute with that label. No surjectivity or inverse label is required. -/
theorem tetrahedron_of_injective_label {Y : Type*} (c : X → Y)
    (R : Triple X → Triple X) (T : Triple Y → Triple Y) (hc : Function.Injective c)
    (h : ∀ q, labelTriple c (R q) = T (labelTriple c q)) (hT : IsTetrahedronMap T) :
    IsTetrahedronMap R := by
  have hs (i j k : Fin 6) (s : State X) :
      c ∘ onTriple R i j k s = onTriple T i j k (c ∘ s) := by
    have he := h (readTriple s i j k)
    have h1 := congrArg (fun q : Triple Y ↦ q.1) he
    have h2 := congrArg (fun q : Triple Y ↦ q.2.1) he
    have h3 := congrArg (fun q : Triple Y ↦ q.2.2) he
    funext l
    by_cases hk : l = k
    · subst l
      simpa [onTriple, Function.update, labelTriple, readTriple, Function.comp_def] using h3
    · by_cases hj : l = j
      · subst l
        simpa [onTriple, Function.update, hk, labelTriple, readTriple,
          Function.comp_def] using h2
      · by_cases hi : l = i
        · subst l
          simpa [onTriple, Function.update, hk, hj, labelTriple, readTriple,
            Function.comp_def] using h1
        · simp [onTriple, Function.update, hk, hj, hi, Function.comp_def]
  intro s
  have hl : c ∘ leftPath R s = leftPath T (c ∘ s) := by
    simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, hs]
  have hr : c ∘ rightPath R s = rightPath T (c ∘ s) := by
    simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, hs]
  funext i
  apply hc
  exact congrFun ((hl.trans (hT (c ∘ s))).trans hr.symm) i

/-- The full original folklore implication for arbitrary fixed-diagonal lower-triangular
families. Singular diagonals, duplicate labels and empty carriers are included. -/
theorem fixedDiagonalLowerTriangular (a d : K) (c : X → K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (matrix a d (c q'.1)) * emb13 (matrix a d (c q'.2.1)) *
          emb23 (matrix a d (c q'.2.2)) =
        emb23 (matrix a d (c q.2.2)) * emb13 (matrix a d (c q.2.1)) *
          emb12 (matrix a d (c q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  by_cases had : a * d = 0
  · have hs := subsingleton_of_singular a d c R had h
    intro s
    funext i
    exact hs.elim _ _
  · exact tetrahedron_of_injective_label c R (SergeevAlpha.map (a * d))
      (label_injective a d c R (left_ne_zero_of_mul had) h)
      (label_semiconj a d c R (left_ne_zero_of_mul had) (right_ne_zero_of_mul had)
        (fun q ↦ (h q (R q)).mpr rfl))
      (SergeevAlpha.isTetrahedronMap (a * d))

end IntegrableSystems.Simplex.TrackT.LowerTriangularLaxFolklore
