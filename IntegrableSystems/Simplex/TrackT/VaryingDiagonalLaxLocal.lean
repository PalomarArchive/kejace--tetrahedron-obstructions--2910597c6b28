module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import IntegrableSystems.Simplex.TrackT.LaxOutputSeparation
public import Mathlib.Tactic

/-!
# Literal local equations for one varying diagonal entry

The family is `[[a(x),b],[c,d]]`, with the three displayed constants fixed. The local
equations retain all singular parameter strata and the original folklore orientation.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.VaryingDiagonalLaxLocal

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K X : Type*} [Field K]

/-- One varying first diagonal entry, with the other three matrix entries fixed. -/
def matrix (b c d t : K) : Matrix (Fin 2) (Fin 2) K := !![t, b; c, d]

/-- Exactly the original increasing-output, decreasing-input local equation. -/
def LocalEquation (b c d : K) (a : X → K) (q q' : Triple X) : Prop :=
  LaxEmbeddingBridge.LocalEquation (fun x ↦ matrix b c d (a x)) q q'

private theorem forward_product (b c d u v w : K) :
    emb12 (matrix b c d u) * emb13 (matrix b c d v) * emb23 (matrix b c d w) =
      !![u * v, b * (w + c * u), b ^ 2 + b * d * u;
        c * v, d * w + b * c ^ 2, b * d + b * c * d;
        c, d * c, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem reverse_product (b c d x y z : K) :
    emb23 (matrix b c d z) * emb13 (matrix b c d y) * emb12 (matrix b c d x) =
      !![x * y, b * y, b;
        c * (b * x + z), b ^ 2 * c + d * z, b * d;
        c * (d * x + c), c * d + b * c * d, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The seven actual entry constraints, with no diagonal or off-diagonal case discarded. -/
theorem local_iff (b c d : K) (a : X → K) (q q' : Triple X) :
    LocalEquation b c d a q q' ↔
      a q'.1 * a q'.2.1 = a q.1 * a q.2.1 ∧
      b * (a q'.2.2 + c * a q'.1) = b * a q.2.1 ∧
      b ^ 2 + b * d * a q'.1 = b ∧
      c * a q'.2.1 = c * (b * a q.1 + a q.2.2) ∧
      d * a q'.2.2 + b * c ^ 2 = b ^ 2 * c + d * a q.2.2 ∧
      b * c * d = 0 ∧ c = c * (d * a q.1 + c) := by
  rw [LocalEquation, LaxEmbeddingBridge.LocalEquation, forward_product, reverse_product]
  constructor
  · intro h
    refine ⟨congrArg (fun M ↦ M 0 0) h, congrArg (fun M ↦ M 0 1) h,
      congrArg (fun M ↦ M 0 2) h, congrArg (fun M ↦ M 1 0) h,
      congrArg (fun M ↦ M 1 1) h, ?_, congrArg (fun M ↦ M 2 0) h⟩
    have he : b * d + b * c * d = b * d := congrArg (fun M ↦ M 1 2) h
    linear_combination he
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · change b * d + b * c * d = b * d
      rw [h6, add_zero]
    · exact h7
    · change d * c = c * d + b * c * d
      rw [h6, add_zero, mul_comm]
    · rfl

private theorem subsingleton_of_constant_label (b c d : K) (a : X → K)
    (R : Triple X → Triple X) (ha : ∀ x y, a x = a y)
    (h : ∀ q q', LocalEquation b c d a q q' ↔ q' = R q) : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  let q : Triple X := (x, x, x)
  have ho : LaxOutputSeparation.OutputLabel R (R q).1 := ⟨q, Or.inl rfl⟩
  have hx := LaxOutputSeparation.eq_of_output_of_matrix_eq
    (fun t ↦ matrix b c d (a t)) R h _ x ho (congrArg (matrix b c d) (ha _ x))
  have hy := LaxOutputSeparation.eq_of_output_of_matrix_eq
    (fun t ↦ matrix b c d (a t)) R h _ y ho (congrArg (matrix b c d) (ha _ y))
  exact hx.symm.trans hy

private theorem subsingleton_diagonal (d : K) (a : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation 0 0 d a q q' ↔ q' = R q) : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  have hx : LocalEquation 0 0 d a (x, y, y) (x, y, y) := by rw [local_iff]; simp
  have hy : LocalEquation 0 0 d a (x, y, y) (y, x, y) := by
    rw [local_iff]
    simp [mul_comm]
  exact congrArg (fun q : Triple X ↦ q.1)
    (((h _ _).mp hx).trans ((h _ _).mp hy).symm)

/-- A nonzero fixed second diagonal forces carrier collapse under the original local iff.
Both zero and nonzero off-diagonal constants are retained. -/
theorem subsingleton_of_nonzero_second_diagonal (b c d : K) (a : X → K)
    (R : Triple X → Triple X) (hd : d ≠ 0)
    (h : ∀ q q', LocalEquation b c d a q q' ↔ q' = R q) : Subsingleton X := by
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      exact subsingleton_diagonal d a R h
    · apply subsingleton_of_constant_label b 0 d a R _ h
      intro x y
      obtain ⟨_, h2, _, _, h5, _, _⟩ :=
        (local_iff b 0 d a (x, x, y) (R (x, x, y))).mp ((h _ _).mpr rfl)
      simp only [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h2 h5
      exact (mul_left_cancel₀ hb h2).symm.trans (mul_left_cancel₀ hd h5)
  · apply subsingleton_of_constant_label b c d a R _ h
    intro x y
    have hx := ((local_iff b c d a (x, x, x) (R (x, x, x))).mp ((h _ _).mpr rfl)).2.2.2.2.2.2
    have hy := ((local_iff b c d a (y, y, y) (R (y, y, y))).mp ((h _ _).mpr rfl)).2.2.2.2.2.2
    apply mul_left_cancel₀ hd
    apply mul_left_cancel₀ hc
    linear_combination -hx + hy

/-- At zero second diagonal, any actual solution forces both off-diagonal constants to
be idempotent, hence each is zero or one over the field. -/
theorem zero_second_parameters (b c : K) (a : X → K) (q q' : Triple X)
    (h : LocalEquation b c 0 a q q') : (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) := by
  obtain ⟨_, _, h3, _, _, _, h7⟩ := (local_iff b c 0 a q q').mp h
  have hb : b * (b - 1) = 0 := by linear_combination h3
  have hc : c * (c - 1) = 0 := by linear_combination -h7
  exact ⟨(mul_eq_zero.mp hb).imp_right sub_eq_zero.mp,
    (mul_eq_zero.mp hc).imp_right sub_eq_zero.mp⟩

private theorem subsingleton_zero_upper (c : K) (a : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation 0 c 0 a q q' ↔ q' = R q) : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  let q : Triple X := (x, x, x)
  have he := (local_iff 0 c 0 a q (R q)).mp ((h q (R q)).mpr rfl)
  have hx : LocalEquation 0 c 0 a q ((R q).1, (R q).2.1, x) := by
    rw [local_iff]
    simpa using he
  have hy : LocalEquation 0 c 0 a q ((R q).1, (R q).2.1, y) := by
    rw [local_iff]
    simpa using he
  exact congrArg (fun t : Triple X ↦ t.2.2)
    (((h q _).mp hx).trans ((h q _).mp hy).symm)

private theorem subsingleton_zero_lower (b : K) (a : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation b 0 0 a q q' ↔ q' = R q) : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  have he := (local_iff b 0 0 a (x, y, y) (R (x, y, y))).mp ((h _ _).mpr rfl)
  have hb : b ^ 2 = b := by simpa using he.2.2.1
  have hx : LocalEquation b 0 0 a (x, y, y) (x, y, y) := by
    rw [local_iff]
    simp [hb]
  have hy : LocalEquation b 0 0 a (x, y, y) (y, x, y) := by
    rw [local_iff]
    simp [hb, mul_comm]
  exact congrArg (fun q : Triple X ↦ q.1)
    (((h _ _).mp hx).trans ((h _ _).mp hy).symm)

/-- At zero second diagonal, every parameter choice other than `b=c=1` forces carrier
collapse under the original global local iff, including impossible nonempty parameter cases. -/
theorem subsingleton_unless_hirota (b c : K) (a : X → K) (R : Triple X → Triple X)
    (hbc : b ≠ 1 ∨ c ≠ 1)
    (h : ∀ q q', LocalEquation b c 0 a q q' ↔ q' = R q) : Subsingleton X := by
  by_cases hb : b = 0
  · subst b
    exact subsingleton_zero_upper c a R h
  by_cases hc : c = 0
  · subst c
    exact subsingleton_zero_lower b a R h
  refine ⟨fun x _ ↦ ?_⟩
  obtain ⟨hb1, hc1⟩ := zero_second_parameters b c a (x, x, x) (R (x, x, x))
    ((h _ _).mpr rfl)
  exact (hbc.elim (fun hn ↦ hn (hb1.resolve_left hb))
    (fun hn ↦ hn (hc1.resolve_left hc))).elim

/-- The only potentially nontrivial parameter slice is exactly the Hirota local relation. -/
theorem hirota_local_iff (a : X → K) (q q' : Triple X) :
    LocalEquation 1 1 0 a q q' ↔
      a q'.1 * a q'.2.1 = a q.1 * a q.2.1 ∧
      a q'.1 + a q'.2.2 = a q.2.1 ∧ a q'.2.1 = a q.1 + a q.2.2 := by
  rw [local_iff]
  simp [add_comm]

/-- A zero varying label in the Hirota slice forces carrier collapse through two explicit
candidate outputs. No injectivity of the varying label is assumed. -/
theorem subsingleton_of_hirota_zero (a : X → K) (R : Triple X → Triple X)
    (o : X) (ho : a o = 0)
    (h : ∀ q q', LocalEquation 1 1 0 a q q' ↔ q' = R q) : Subsingleton X := by
  have he (x : X) : x = o := by
    have hx : LocalEquation 1 1 0 a (o, x, o) (x, o, o) := by
      rw [hirota_local_iff]
      simp [ho]
    have hy : LocalEquation 1 1 0 a (o, x, o) (o, o, x) := by
      rw [hirota_local_iff]
      simp [ho]
    exact congrArg (fun q : Triple X ↦ q.1)
      (((h _ _).mp hx).trans ((h _ _).mp hy).symm)
  exact ⟨fun x y ↦ (he x).trans (he y).symm⟩

end IntegrableSystems.Simplex.TrackT.VaryingDiagonalLaxLocal
