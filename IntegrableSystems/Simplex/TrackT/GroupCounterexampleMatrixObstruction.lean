module

public import IntegrableSystems.Simplex.TrackT.ExponentThreeGroupCounterexample
public import IntegrableSystems.Simplex.TrackT.InvertibleLax
public import IntegrableSystems.Simplex.TrackT.FixedOffDiagonalLaxFolklore

/-!
# The exponent-three group counterexample has no shared two-by-two matrix realization

This checks the actual prescribed two-by-two plane embeddings. It is not an
assumption that abstract group factors arise from one shared matrix family.
Existence forces both off-diagonal entries to be constant, so the previously
proved fixed-off-diagonal theorem excludes the original local iff, even for
singular matrices. With invertibility, existence alone forces every entry
to be constant.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.GroupCounterexampleMatrixObstruction

open Matrix GroupTetrahedronMaps LaxEmbeddingBridge LaxOutputSeparation
open ExponentThreeGroupCounterexample (map)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module (ZMod 3) V]

/-- A shared block written in its four coordinate functions. -/
def matrix (a b c d : V → K) (x : V) : Matrix (Fin 2) (Fin 2) K :=
  !![a x, b x; c x, d x]

omit [Module (ZMod 3) V] in
/-- Six entries of the literal local equation for the actual group-counterexample rule. -/
theorem local_entries (a b c d : V → K)
    (h : ∀ q, LocalEquation (matrix a b c d) q (map q)) (x y z : V) :
    a (-x-z) * a (-y+z) = a y * a x ∧
    a (-x-z) * b (-y+z) * c z + b (-x-z) * a z = a y * b x ∧
    a (-x-z) * b (-y+z) * d z + b (-x-z) * b z = b y ∧
    c (-x-z) * b (-y+z) * d z + d (-x-z) * b z = b z * d y ∧
    c (-y+z) = c z * c x + d z * c y * a x ∧
    d (-y+z) * d z = d z * d y := by
  have he := h (x, y, z)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [LocalEquation, matrix, ExponentThreeGroupCounterexample.map, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ] using congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 0) he
  · simpa [LocalEquation, matrix, ExponentThreeGroupCounterexample.map, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ, add_comm] using congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 1) he
  · simpa [LocalEquation, matrix, ExponentThreeGroupCounterexample.map, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ, add_comm] using congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 2) he
  · simpa [LocalEquation, matrix, ExponentThreeGroupCounterexample.map, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ, add_comm] using congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 1 2) he
  · simpa [LocalEquation, matrix, ExponentThreeGroupCounterexample.map, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ, add_comm, mul_assoc] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 0) he
  · simpa [LocalEquation, matrix, ExponentThreeGroupCounterexample.map, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ] using congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 2) he

/-- Existence for this rule already forces the upper-left entry to be constant. -/
theorem upper_left_constant (a b c d : V → K)
    (h : ∀ q, LocalEquation (matrix a b c d) q (map q)) (x : V) : a x = a 0 := by
  have hx3 : -x - x = x := by
    module_nf with ZMod 3
    norm_num
    simp [show (2 : ZMod 3) = -1 by decide]
  have hsq : a x * a 0 = a x * a x := by
    simpa [hx3] using (local_entries a b c d h x x x).1
  have hp : a (-x) * a x = a 0 * a 0 := by
    simpa using (local_entries a b c d h 0 0 x).1
  by_cases hx : a x = 0
  · have h0 : a 0 = 0 := mul_self_eq_zero.mp (by simpa [hx] using hp.symm)
    exact hx.trans h0.symm
  · exact (mul_left_cancel₀ hx hsq).symm

/-- The lower-left entry is also forced constant by existence alone. -/
theorem lower_left_constant (a b c d : V → K)
    (h : ∀ q, LocalEquation (matrix a b c d) q (map q)) (x : V) : c x = c 0 := by
  classical
  have ha := upper_left_constant a b c d h
  by_cases hc : ∀ z, c z = 0
  · simp only [hc]
  · push Not at hc
    obtain ⟨z, hz⟩ := hc
    have he (t : V) : c z = c z * c t + d z * c 0 * a 0 := by
      simpa only [neg_zero, zero_add, ha] using (local_entries a b c d h t 0 z).2.2.2.2.1
    exact mul_left_cancel₀ hz (add_right_cancel ((he x).symm.trans (he 0)))

/-- Even without invertibility, existence forces the upper-right entry constant. -/
theorem upper_right_constant (a b c d : V → K)
    (h : ∀ q, LocalEquation (matrix a b c d) q (map q)) (x : V) : b x = b 0 := by
  have ha := upper_left_constant a b c d h
  have hc := lower_left_constant a b c d h
  by_cases ha0 : a 0 = 0
  · have he (x : V) : b 0 * b 0 = b x := by
      simpa [ha, ha0] using (local_entries a b c d h 0 x 0).2.2.1
    exact (he x).symm.trans (he 0)
  · have he (x y z : V) : b (-x-z) + b (-y+z) * c 0 = b x := by
      have hh := (local_entries a b c d h x y z).2.1
      simp only [ha, hc] at hh
      apply mul_left_cancel₀ ha0
      linear_combination hh
    have hp : b 0 * c 0 = 0 :=
      add_eq_left.mp (show b 0 + b 0 * c 0 = b 0 from by simpa using he 0 0 0)
    by_cases hc0 : c 0 = 0
    · simpa [hc0] using he 0 0 (-x)
    · have hx : b x * c 0 = 0 :=
        add_eq_left.mp (show b 0 + b x * c 0 = b 0 from by simpa using he 0 (-x) 0)
      exact mul_right_cancel₀ hc0 (hx.trans hp.symm)

/-- Nonzero determinants force the remaining entry to be constant as well. -/
theorem right_entries_constant (a b c d : V → K)
    (h : ∀ q, LocalEquation (matrix a b c d) q (map q))
    (hdet : ∀ x, a x * d x - b x * c x ≠ 0) :
    (∀ x, b x = b 0) ∧ (∀ x, d x = d 0) := by
  have hb := upper_right_constant a b c d h
  refine ⟨hb, ?_⟩
  by_cases hb0 : b 0 = 0
  · have hd0 (x : V) : d x ≠ 0 := by
      intro hz
      exact hdet x (by simp [hb, hb0, hz])
    intro x
    apply mul_left_cancel₀ (hd0 x)
    simpa using (local_entries a b c d h 0 0 x).2.2.2.2.2
  · have hd (x : V) : c 0 * b 0 * d 0 + d 0 * b 0 = b 0 * d x := by
      simpa [hb] using (local_entries a b c d h 0 x 0).2.2.2.1
    exact fun x ↦ mul_left_cancel₀ hb0 ((hd x).symm.trans (hd 0))

/-- The fixed-off-diagonal theorem excludes uniqueness even without any
invertibility assumption on this matrix realization of the group rule. -/
theorem not_local_iff [Nontrivial V] (a b c d : V → K) :
    ¬ ∀ q q', LocalEquation (matrix a b c d) q q' ↔ q' = map q := by
  intro h
  have he (q : Triple V) := (h q (map q)).mpr rfl
  have hb := upper_right_constant a b c d he
  have hc := lower_left_constant a b c d he
  apply ExponentThreeGroupCounterexample.not_isTetrahedronMap (V := V)
  apply FixedOffDiagonalLaxFolklore.fixedOffDiagonal (b 0) (c 0) a d map
  intro q q'
  simpa only [LocalEquation, matrix, hb, hc, FixedOffDiagonalLaxLocal.matrix] using h q q'

/-- No shared two-by-two matrix family over any field realizes the group's
original local iff. This includes singular families. -/
theorem no_shared_realization [Nontrivial V] :
    ¬ ∃ A : V → Matrix (Fin 2) (Fin 2) K,
      ∀ q q', LocalEquation A q q' ↔ q' = map q := by
  rintro ⟨A, h⟩
  have hm : matrix (fun x ↦ A x 0 0) (fun x ↦ A x 0 1)
      (fun x ↦ A x 1 0) (fun x ↦ A x 1 1) = A := by
    funext x
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply not_local_iff (fun x ↦ A x 0 0) (fun x ↦ A x 0 1)
    (fun x ↦ A x 1 0) (fun x ↦ A x 1 1)
  simpa only [hm] using h

/-- Every shared invertible block family satisfying the counterexample's local
equations is constant, over any coefficient field and any exponent-three carrier. -/
theorem matrix_constant (A : V → Matrix (Fin 2) (Fin 2) K)
    (hdet : ∀ x, (A x).det ≠ 0)
    (h : ∀ q, LocalEquation A q (map q)) (x : V) : A x = A 0 := by
  let a : V → K := fun x ↦ A x 0 0
  let b : V → K := fun x ↦ A x 0 1
  let c : V → K := fun x ↦ A x 1 0
  let d : V → K := fun x ↦ A x 1 1
  have hm : matrix a b c d = A := by
    funext x
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hl : ∀ q, LocalEquation (matrix a b c d) q (map q) := by
    simpa only [hm] using h
  have hd : ∀ x, a x * d x - b x * c x ≠ 0 := by
    intro x
    simpa only [Matrix.det_fin_two] using hdet x
  have ha := upper_left_constant a b c d hl
  have hc := lower_left_constant a b c d hl
  obtain ⟨hb, hd⟩ := right_entries_constant a b c d hl hd
  rw [← hm]
  simp only [matrix, ha, hb, hc, hd]

/-- The actual T-GROUP counterexample rule cannot satisfy the original global
local iff for any shared invertible two-by-two matrix family. -/
theorem no_invertible_shared_realization [Nontrivial V] :
    ¬ ∃ A : V → Matrix (Fin 2) (Fin 2) K,
      (∀ x, (A x).det ≠ 0) ∧
        ∀ q q', LocalEquation A q q' ↔ q' = map q := by
  rintro ⟨A, hdet, h⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hc := matrix_constant A hdet (fun q ↦ (h q (map q)).mpr rfl) x
  have ho : OutputLabel (map (V := V)) 0 :=
    ⟨(0, 0, 0), Or.inl (by simp [ExponentThreeGroupCounterexample.map])⟩
  exact hx (eq_of_output_of_matrix_eq A map h 0 x ho hc.symm).symm

/-- The obstruction needs only that the nontrivial additive carrier is
annihilated by three; a vector-space structure need not be supplied. -/
theorem no_realization_of_exponent_three (W : Type*) [AddCommGroup W] [Nontrivial W]
    (h3 : ∀ x : W, (3 : ℕ) • x = 0) :
    ¬ ∃ A : W → Matrix (Fin 2) (Fin 2) K,
      (∀ x, (A x).det ≠ 0) ∧
        ∀ q q', LocalEquation A q q' ↔ q' = map q := by
  let : Module (ZMod 3) W := AddCommGroup.zmodModule h3
  exact no_invertible_shared_realization

/-- The stronger singular-or-invertible obstruction stated using only the
original exponent-three hypothesis on the additive carrier. -/
theorem no_shared_realization_of_exponent_three (W : Type*)
    [AddCommGroup W] [Nontrivial W] (h3 : ∀ x : W, (3 : ℕ) • x = 0) :
    ¬ ∃ A : W → Matrix (Fin 2) (Fin 2) K,
      ∀ q q', LocalEquation A q q' ↔ q' = map q := by
  let : Module (ZMod 3) W := AddCommGroup.zmodModule h3
  exact no_shared_realization

end IntegrableSystems.Simplex.TrackT.GroupCounterexampleMatrixObstruction
