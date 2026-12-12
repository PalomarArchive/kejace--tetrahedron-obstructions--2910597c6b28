module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# Three-factor fibres of the local Yang–Baxter product are torus orbits

For `2 × 2` blocks `A, B, C`, the product `A₁₂ B₁₃ C₂₃ = emb12 A * emb13 B * emb23 C` is a
`3 × 3` matrix. The three-dimensional torus `(λ, μ, ν)` acts by

    A ↦ A diag(λ, μ),   B ↦ diag(1/λ, 1) B diag(1, ν),   C ↦ diag(1/μ, 1/ν) C

and preserves the product (`prod3_gauge3`). Conversely (`exists_gauge3_of_prod3_eq`), if two
triples have equal products, the first and last blocks of both triples are invertible, and the
middle block `B` of one of them has nonzero diagonal entries, then the other triple is the image
of `(A, B, C)` under exactly one torus element (`existsUnique_gauge3_of_prod3_eq`). The torus
acts freely on triples with invertible outer blocks (`gauge3_injective`).

The middle-diagonal condition is a condition on the product alone
(`midDiag_iff_prod3`): `B₀₀ ≠ 0` iff the first column of the product has a nonzero entry in
rows `0, 1`, and `B₁₁ ≠ 0` iff row `2` has a nonzero entry in columns `1, 2`. So the open set
is a union of fibres. This is the uniqueness of factorizing the product of three matrices up to
gauge used by Kashaev–Korepanov–Sergeev (solv-int/9801015, §2.1).

`localEquation_outputs_gauge` applies this to the output side of the original local equation
of a shared family: any two outputs of the same input differ by the torus.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge

variable {K : Type*} [Field K]

/-- The diagonal block `diag(a, b)`. -/
def dg (a b : K) : Matrix (Fin 2) (Fin 2) K := !![a, 0; 0, b]

@[simp] theorem mul_dg_apply_zero (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (i : Fin 2) :
    (M * dg a b) i 0 = M i 0 * a := by
  simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem mul_dg_apply_one (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (i : Fin 2) :
    (M * dg a b) i 1 = M i 1 * b := by
  simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem dg_mul_apply_zero (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (j : Fin 2) :
    (dg a b * M) 0 j = a * M 0 j := by
  simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem dg_mul_apply_one (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (j : Fin 2) :
    (dg a b * M) 1 j = b * M 1 j := by
  simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_dg_apply (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (i j : Fin 2) :
    (M * dg a b) i j = M i j * ![a, b] j := by
  fin_cases j <;> simp

theorem dg_mul_apply (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (i j : Fin 2) :
    (dg a b * M) i j = ![a, b] i * M i j := by
  fin_cases i <;> simp

theorem dg_one_one : dg (1 : K) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg]

theorem dg_mul_dg (a b c d : K) : dg a b * dg c d = dg (a * c) (b * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg]

theorem det_dg (a b : K) : (dg a b).det = a * b := by
  simp [dg, Matrix.det_fin_two]

/-- A triple of blocks. -/
abbrev Blocks3 (K : Type*) := Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K ×
  Matrix (Fin 2) (Fin 2) K

/-- The three-factor product `A₁₂ B₁₃ C₂₃`, the output side of `LocalEquation`. -/
def prod3 (T : Blocks3 K) : Matrix (Fin 3) (Fin 3) K :=
  emb12 T.1 * emb13 T.2.1 * emb23 T.2.2

/-- The three-dimensional gauge torus of three-factor products. -/
abbrev Torus3 (K : Type*) [Field K] := Kˣ × Kˣ × Kˣ

/-- The torus action `A ↦ A diag(λ, μ)`, `B ↦ diag(1/λ, 1) B diag(1, ν)`,
`C ↦ diag(1/μ, 1/ν) C`. -/
def gauge3 (t : Torus3 K) (T : Blocks3 K) : Blocks3 K :=
  (T.1 * dg (t.1 : K) t.2.1, dg ((t.1⁻¹ : Kˣ) : K) 1 * T.2.1 * dg 1 (t.2.2 : K),
    dg ((t.2.1⁻¹ : Kˣ) : K) ((t.2.2⁻¹ : Kˣ) : K) * T.2.2)

/-- The middle block has nonzero diagonal entries. -/
def MidDiag (T : Blocks3 K) : Prop := T.2.1 0 0 ≠ 0 ∧ T.2.1 1 1 ≠ 0

theorem emb12_mul (M N : Matrix (Fin 2) (Fin 2) K) : emb12 (M * N) = emb12 M * emb12 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb12, Matrix.mul_apply, Fin.sum_univ_succ]

theorem emb23_mul (M N : Matrix (Fin 2) (Fin 2) K) : emb23 (M * N) = emb23 M * emb23 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb23, Matrix.mul_apply, Fin.sum_univ_succ]

theorem det_emb12 (M : Matrix (Fin 2) (Fin 2) K) : (emb12 M).det = M.det := by
  simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]

theorem det_emb23 (M : Matrix (Fin 2) (Fin 2) K) : (emb23 M).det = M.det := by
  simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]

theorem prod3_eq (A B C : Matrix (Fin 2) (Fin 2) K) :
    prod3 (A, B, C) =
      !![A 0 0 * B 0 0, A 0 1 * C 0 0 + A 0 0 * B 0 1 * C 1 0,
          A 0 1 * C 0 1 + A 0 0 * B 0 1 * C 1 1;
        A 1 0 * B 0 0, A 1 1 * C 0 0 + A 1 0 * B 0 1 * C 1 0,
          A 1 1 * C 0 1 + A 1 0 * B 0 1 * C 1 1;
        B 1 0, B 1 1 * C 1 0, B 1 1 * C 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prod3, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The torus preserves the three-factor product. -/
theorem prod3_gauge3 (t : Torus3 K) (T : Blocks3 K) : prod3 (gauge3 t T) = prod3 T := by
  obtain ⟨A, B, C⟩ := T
  obtain ⟨l, m, n⟩ := t
  have hl := l.ne_zero
  have hm := m.ne_zero
  have hn := n.ne_zero
  simp only [gauge3]
  rw [prod3_eq, prod3_eq]
  simp only [mul_dg_apply_zero, mul_dg_apply_one, dg_mul_apply_zero, dg_mul_apply_one,
    Units.val_inv_eq_inv_val]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals (try simp) <;> (try field_simp)

private theorem emb12_mul_emb13 (X B : Matrix (Fin 2) (Fin 2) K) :
    emb12 X * emb13 B =
      !![X 0 0 * B 0 0, X 0 1, X 0 0 * B 0 1; X 1 0 * B 0 0, X 1 1, X 1 0 * B 0 1;
        B 1 0, 0, B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb12, emb13, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem emb13_mul_emb23 (B Z : Matrix (Fin 2) (Fin 2) K) :
    emb13 B * emb23 Z =
      !![B 0 0, B 0 1 * Z 1 0, B 0 1 * Z 1 1; 0, Z 0 0, Z 0 1;
        B 1 0, B 1 1 * Z 1 0, B 1 1 * Z 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Equal three-factor products on the open set `MidDiag` differ by a torus element.
Only the outer blocks need to be invertible; the middle-diagonal condition is imposed on
one triple only. -/
theorem exists_gauge3_of_prod3_eq {A B C A' B' C' : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) (hC : C.det ≠ 0) (hA' : A'.det ≠ 0) (hC' : C'.det ≠ 0)
    (hB : MidDiag (A, B, C)) (h : prod3 (A', B', C') = prod3 (A, B, C)) :
    ∃ t : Torus3 K, (A', B', C') = gauge3 t (A, B, C) := by
  obtain ⟨hB0, hB1⟩ : B 0 0 ≠ 0 ∧ B 1 1 ≠ 0 := hB
  set X := A'⁻¹ * A with hXdef
  set Z := C' * C⁻¹ with hZdef
  have hX : A' * X = A :=
    Matrix.mul_nonsing_inv_cancel_left (A := A') A (isUnit_iff_ne_zero.mpr hA')
  have hZ : Z * C = C' :=
    Matrix.nonsing_inv_mul_cancel_right (A := C) C' (isUnit_iff_ne_zero.mpr hC)
  have hXdet : X.det ≠ 0 := by
    rw [hXdef, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hA') hA
  have hZdet : Z.det ≠ 0 := by
    rw [hZdef, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero hC' (inv_ne_zero hC)
  have hu : IsUnit (emb12 A') :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_emb12]; exact isUnit_iff_ne_zero.mpr hA')
  have hv : IsUnit (emb23 C) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_emb23]; exact isUnit_iff_ne_zero.mpr hC)
  have key : emb12 X * emb13 B = emb13 B' * emb23 Z := by
    apply hv.mul_right_cancel
    apply hu.mul_left_cancel
    have h' := h
    rw [prod3, prod3, ← hX, ← hZ, emb12_mul, emb23_mul] at h'
    simpa only [mul_assoc] using h'.symm
  rw [emb12_mul_emb13, emb13_mul_emb23] at key
  have e00 : X 0 0 * B 0 0 = B' 0 0 := by simpa using congrFun (congrFun key 0) 0
  have e01 : X 0 1 = B' 0 1 * Z 1 0 := by simpa using congrFun (congrFun key 0) 1
  have e02 : X 0 0 * B 0 1 = B' 0 1 * Z 1 1 := by simpa using congrFun (congrFun key 0) 2
  have e10 : X 1 0 * B 0 0 = 0 := by simpa using congrFun (congrFun key 1) 0
  have e11 : X 1 1 = Z 0 0 := by simpa using congrFun (congrFun key 1) 1
  have e12 : X 1 0 * B 0 1 = Z 0 1 := by simpa using congrFun (congrFun key 1) 2
  have e20 : B 1 0 = B' 1 0 := by simpa using congrFun (congrFun key 2) 0
  have e21 : (0 : K) = B' 1 1 * Z 1 0 := by simpa using congrFun (congrFun key 2) 1
  have e22 : B 1 1 = B' 1 1 * Z 1 1 := by simpa using congrFun (congrFun key 2) 2
  have x10 : X 1 0 = 0 := (mul_eq_zero.mp e10).resolve_right hB0
  have z01 : Z 0 1 = 0 := by rw [← e12, x10, zero_mul]
  have hZd : Z 0 0 * Z 1 1 ≠ 0 := by
    rw [Matrix.det_fin_two, z01, zero_mul, sub_zero] at hZdet
    exact hZdet
  have z11 : Z 1 1 ≠ 0 := right_ne_zero_of_mul hZd
  have b11' : B' 1 1 ≠ 0 := by
    intro h0
    apply hB1
    rw [e22, h0, zero_mul]
  have z10 : Z 1 0 = 0 := (mul_eq_zero.mp e21.symm).resolve_left b11'
  have x01 : X 0 1 = 0 := by rw [e01, z10, mul_zero]
  have hXd : X 0 0 * X 1 1 ≠ 0 := by
    rw [Matrix.det_fin_two, x01, zero_mul, sub_zero] at hXdet
    exact hXdet
  have x00 : X 0 0 ≠ 0 := left_ne_zero_of_mul hXd
  have x11 : X 1 1 ≠ 0 := right_ne_zero_of_mul hXd
  refine ⟨(Units.mk0 (X 0 0)⁻¹ (inv_ne_zero x00), Units.mk0 (X 1 1)⁻¹ (inv_ne_zero x11),
    Units.mk0 (Z 1 1)⁻¹ (inv_ne_zero z11)), ?_⟩
  simp only [gauge3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [← hX]
    fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, x10, x01, x00, dg]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, x10, x01, x11, dg]
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [← e00]
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, mul_dg_apply_one, dg_mul_apply_zero]
      field_simp
      linear_combination -e02
    · simp [e20]
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Fin.mk_one, Fin.isValue,
        mul_dg_apply_one, dg_mul_apply_one, one_mul]
      field_simp
      linear_combination -e22
  · ext i j
    rw [← hZ]
    fin_cases i
    · simp [Matrix.mul_apply, Fin.sum_univ_two, z01, e11, dg]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, z10, dg]

/-- The torus acts freely on triples whose outer blocks are invertible. -/
theorem gauge3_injective {A B C : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) (hC : C.det ≠ 0)
    {t t' : Torus3 K} (h : gauge3 t (A, B, C) = gauge3 t' (A, B, C)) : t = t' := by
  obtain ⟨l, m, n⟩ := t
  obtain ⟨l', m', n'⟩ := t'
  simp only [gauge3, Prod.mk.injEq] at h
  obtain ⟨h1, -, h3⟩ := h
  have hA' : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  have hC' : IsUnit C := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hC)
  have d1 := hA'.mul_left_cancel h1
  have d3 := hC'.mul_right_cancel h3
  have el : (l : K) = l' := by simpa [dg] using congrFun (congrFun d1 0) 0
  have em : (m : K) = m' := by simpa [dg] using congrFun (congrFun d1 1) 1
  have en : ((n⁻¹ : Kˣ) : K) = ((n'⁻¹ : Kˣ) : K) := by
    simpa [dg] using congrFun (congrFun d3 1) 1
  have en' : n = n' := inv_injective (Units.ext en)
  rw [Units.ext el, Units.ext em, en']

/-- On the open set `MidDiag`, equal three-factor products differ by exactly one torus
element. -/
theorem existsUnique_gauge3_of_prod3_eq {A B C A' B' C' : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) (hC : C.det ≠ 0) (hA' : A'.det ≠ 0) (hC' : C'.det ≠ 0)
    (hB : MidDiag (A, B, C)) (h : prod3 (A', B', C') = prod3 (A, B, C)) :
    ∃! t : Torus3 K, (A', B', C') = gauge3 t (A, B, C) := by
  obtain ⟨t, ht⟩ := exists_gauge3_of_prod3_eq hA hC hA' hC' hB h
  exact ⟨t, ht, fun t' ht' ↦ gauge3_injective hA hC (ht'.symm.trans ht)⟩

/-- The two directions together: on `MidDiag` with invertible outer blocks, two triples have
the same three-factor product iff they lie in the same torus orbit. -/
theorem prod3_eq_iff_gauge3 {A B C A' B' C' : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) (hC : C.det ≠ 0) (hA' : A'.det ≠ 0) (hC' : C'.det ≠ 0)
    (hB : MidDiag (A, B, C)) :
    prod3 (A', B', C') = prod3 (A, B, C) ↔ ∃ t : Torus3 K, (A', B', C') = gauge3 t (A, B, C) :=
  ⟨exists_gauge3_of_prod3_eq hA hC hA' hC' hB, fun ⟨t, ht⟩ ↦ ht ▸ prod3_gauge3 t _⟩

/-- `MidDiag` is a condition on the product: the first column has a nonzero entry in rows
`0, 1`, and the last row has a nonzero entry in columns `1, 2`. -/
theorem midDiag_iff_prod3 {A B C : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0)
    (hC : C.det ≠ 0) :
    MidDiag (A, B, C) ↔
      (prod3 (A, B, C) 0 0 ≠ 0 ∨ prod3 (A, B, C) 1 0 ≠ 0) ∧
        (prod3 (A, B, C) 2 1 ≠ 0 ∨ prod3 (A, B, C) 2 2 ≠ 0) := by
  rw [prod3_eq]
  simp only [MidDiag, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons]
  rw [Matrix.det_fin_two] at hA hC
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      push Not at hc
      apply hA
      have a0 : A 0 0 = 0 := (mul_eq_zero.mp hc.1).resolve_right h0
      have a1 : A 1 0 = 0 := (mul_eq_zero.mp hc.2).resolve_right h0
      rw [a0, a1]
      ring
    · by_contra hc
      push Not at hc
      apply hC
      have c0 : C 1 0 = 0 := (mul_eq_zero.mp hc.1).resolve_left h1
      have c1 : C 1 1 = 0 := (mul_eq_zero.mp hc.2).resolve_left h1
      rw [c0, c1]
      ring
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · intro hb
      rcases h0 with h0 | h0 <;> exact h0 (by rw [hb, mul_zero])
    · intro hb
      rcases h1 with h1 | h1 <;> exact h1 (by rw [hb, zero_mul])

/-- For a shared family, two outputs of the same input of the original local equation have
torus-related blocks, as soon as the outer blocks are invertible and the middle block of one
output has nonzero diagonal entries. -/
theorem localEquation_outputs_gauge {X : Type*} (A : X → Matrix (Fin 2) (Fin 2) K)
    (q q₁ q₂ : Triple X) (h₁ : LocalEquation A q q₁) (h₂ : LocalEquation A q q₂)
    (hdet : ∀ x, (A x).det ≠ 0) (hmid : MidDiag (A q₁.1, A q₁.2.1, A q₁.2.2)) :
    ∃! t : Torus3 K, (A q₂.1, A q₂.2.1, A q₂.2.2) = gauge3 t (A q₁.1, A q₁.2.1, A q₁.2.2) :=
  existsUnique_gauge3_of_prod3_eq (hdet _) (hdet _) (hdet _) (hdet _) hmid
    (by simp only [prod3]; rw [h₁, h₂])

end IntegrableSystems.Simplex.GaugeClass
