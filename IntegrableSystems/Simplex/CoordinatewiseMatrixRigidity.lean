module

public import IntegrableSystems.Simplex.GenericOtherShapes
public import IntegrableSystems.Simplex.TrackT.CoordinatewiseFourSimplex

/-!
# Full-chart rigidity for arbitrary shared three-by-three generators

For a coordinatewise bijection f, the literal local matrix equation forces every
entry of a shared generator to repeat after f squared. The generator may be singular,
need not have shape A, and has no rationality, continuity or other regularity hypothesis.
The coefficient field and label carrier are independent. The original six-coordinate
embeddings and all local inputs are retained.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity

open TrackT LocalTetrahedron3x3 GenericOtherShapes

variable {X E : Type*} [Field E]

/-- The literal local matrix equation for every input of a coordinatewise update. -/
def Obeys (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E) : Prop :=
  ∀ x y z t, LocalEquation L x y z t (f x) (f y) (f z) (f t)

/-- The nine selected entries follow from the actual matrix equation, without a shape
or regularity assumption on the generator. -/
theorem nine (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E) (h : Obeys f L)
    (x y z t : X) :
    NineEntries (L x) (L y) (L z) (L t) (L (f x)) (L (f y)) (L (f z)) (L (f t)) :=
  nineEntries_of_eq (h x y z t)

/-- Every diagonal entry repeats after two updates. -/
theorem diagonal_twice (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) (i : Fin 3) : L (f (f x)) i i = L x i i := by
  apply CoordinatewiseShapeA.twice_of_pair_product f (fun y ↦ L y i i) _ x
  intro y z
  fin_cases i
  · simpa [mul_comm] using (nine f L h y z y y).e11
  · simpa [mul_comm] using (nine f L h y y z y).e44
  · simpa [mul_comm] using (nine f L h y y y z).e66

/-- The lower-left adjacent entry repeats, including its identically-zero branch. -/
theorem entry10_twice (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) : L (f (f x)) 1 0 = L x 1 0 := by
  classical
  by_cases hz : ∀ z, L z 1 0 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have h1 := (nine f L h (f (f x)) x z x).e41
  have h2 := (nine f L h x x z x).e41
  rw [diagonal_twice f L h x 0] at h1
  apply mul_left_cancel₀ hz
  linear_combination h2 - h1

/-- Surjectivity supplies the labels needed for the upper-right adjacent entry. -/
theorem entry01_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) : L (f (f x)) 0 1 = L x 0 1 := by
  classical
  by_cases hz : ∀ z, L z 0 1 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have h1 := (nine f L h (f x) x (f.symm z) x).e14
  have h2 := (nine f L h (f.symm x) x (f.symm z) x).e14
  simp only [Equiv.apply_symm_apply, diagonal_twice f L h x 0] at h1 h2
  apply mul_right_cancel₀ hz
  linear_combination h1 - h2

/-- The other lower adjacent entry repeats without an invertibility assumption. -/
theorem entry21_twice (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) : L (f (f x)) 2 1 = L x 2 1 := by
  classical
  by_cases hz : ∀ z, L z 2 1 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have h1 := (nine f L h x z x (f (f x))).e64
  have h2 := (nine f L h x z x x).e64
  rw [diagonal_twice f L h x 2] at h1
  apply mul_right_cancel₀ hz
  linear_combination h2 - h1

/-- The other upper adjacent entry repeats using only the bijection on labels. -/
theorem entry12_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) : L (f (f x)) 1 2 = L x 1 2 := by
  classical
  by_cases hz : ∀ z, L z 1 2 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have h1 := (nine f L h x (f x) x (f.symm z)).e46
  have h2 := (nine f L h x (f.symm x) x (f.symm z)).e46
  simp only [Equiv.apply_symm_apply, diagonal_twice f L h x 1] at h1 h2
  apply mul_right_cancel₀ hz
  linear_combination h1 - h2

/-- The lower corner entry repeats once the adjacent and diagonal entries do. -/
theorem entry20_twice (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) : L (f (f x)) 2 0 = L x 2 0 := by
  classical
  by_cases hz : ∀ z, L z 2 0 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have h1 := (nine f L h (f (f x)) x x z).e61
  have h2 := (nine f L h x x x z).e61
  rw [diagonal_twice f L h x 0, entry10_twice f L h x] at h1
  apply mul_left_cancel₀ hz
  linear_combination h2 - h1

/-- The upper corner entry repeats, with no matrix-invertibility assumption. -/
theorem entry02_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) : L (f (f x)) 0 2 = L x 0 2 := by
  classical
  by_cases hz : ∀ z, L z 0 2 = 0
  · simp only [hz]
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have h1 := (nine f L h (f x) x x (f.symm z)).e16
  have h2 := (nine f L h (f.symm x) x x (f.symm z)).e16
  simp only [Equiv.apply_symm_apply, diagonal_twice f L h x 0,
    entry01_twice f L h x] at h1 h2
  apply mul_right_cancel₀ hz
  linear_combination h1 - h2

/-- Every entry of an arbitrary shared three-by-three generator repeats after two
coordinatewise updates. No regularity or matrix-support assumption is imposed. -/
theorem twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : Obeys f L) (x : X) : L (f (f x)) = L x := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [diagonal_twice f L h x 0, entry01_twice f L h x, entry02_twice f L h x,
    entry10_twice f L h x, diagonal_twice f L h x 1, entry12_twice f L h x,
    entry20_twice f L h x, entry21_twice f L h x, diagonal_twice f L h x 2]

/-- Faithfulness of a shared generator forces the coordinatewise bijection to be involutive. -/
theorem involutive_of_faithful (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (hL : Function.Injective L) (h : Obeys f L) : Function.Involutive f :=
  fun x ↦ hL (twice f L h x)

/-- A noninvolutive coordinatewise bijection has no faithful shared three-by-three
realization on the full local domain, even by arbitrary singular matrix-valued functions. -/
theorem not_faithful (f : X ≃ X) (hf : ¬ Function.Involutive f)
    (L : X → Matrix (Fin 3) (Fin 3) E) (h : Obeys f L) : ¬ Function.Injective L :=
  fun hL ↦ hf (involutive_of_faithful f L hL h)

/-- A shared injective relabeling retaining every original local interaction cannot
remove the obstruction. -/
theorem not_faithful_relabeling {Y : Type*} (f : X ≃ X)
    (hf : ¬ Function.Involutive f) (e : X ↪ Y) (L : Y → Matrix (Fin 3) (Fin 3) E)
    (h : ∀ x y z t, LocalEquation L (e x) (e y) (e z) (e t)
      (e (f x)) (e (f y)) (e (f z)) (e (f t))) : ¬ Function.Injective L :=
  fun hL ↦ not_faithful f hf (L ∘ e) h (hL.comp e.injective)

/-- Raw local uniqueness for the original coordinatewise update, without supplements. -/
def UniqueObeys (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E) : Prop :=
  ∀ x y z t u v w r, LocalEquation L x y z t u v w r ↔
    u = f x ∧ v = f y ∧ w = f z ∧ r = f t

/-- Raw uniqueness includes local existence on the same full domain. -/
theorem UniqueObeys.obeys {f : X → X} {L : X → Matrix (Fin 3) (Fin 3) E}
    (h : UniqueObeys f L) : Obeys f L :=
  fun x y z t ↦ (h x y z t (f x) (f y) (f z) (f t)).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- For a bijective update, raw local uniqueness forces faithfulness of the generator. -/
theorem UniqueObeys.injective (f : X ≃ X) {L : X → Matrix (Fin 3) (Fin 3) E}
    (h : UniqueObeys f L) : Function.Injective L := by
  intro x y he
  have hm := h.obeys (f.symm x) x x x
  have hc : LocalEquation L (f.symm x) x x x y (f x) (f x) (f x) := by
    unfold LocalEquation at hm ⊢
    simpa only [Equiv.apply_symm_apply, ← he] using hm
  have hy := ((h (f.symm x) x x x y (f x) (f x) (f x)).mp hc).1
  exact (hy.trans (f.apply_symm_apply x)).symm

/-- A noninvolutive coordinatewise bijection cannot have raw local unique factorization. -/
theorem not_unique (f : X ≃ X) (hf : ¬ Function.Involutive f)
    (L : X → Matrix (Fin 3) (Fin 3) E) : ¬ UniqueObeys f L :=
  fun h ↦ not_faithful f hf L h.obeys (h.injective f)

/-- The reversed product convention, with the same four embeddings. -/
def ObeysOpp (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E) : Prop :=
  ∀ x y z t,
    emb356 (L (f t)) * emb246 (L (f z)) * emb145 (L (f y)) * emb123 (L (f x)) =
      emb123 (L x) * emb145 (L y) * emb246 (L z) * emb356 (L t)

/-- Transposing the shared generator identifies the opposite and original conventions. -/
theorem obeysOpp_iff (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E) :
    ObeysOpp f L ↔ Obeys f (fun x ↦ (L x).transpose) := by
  unfold ObeysOpp Obeys LocalEquation
  simp only [emb123_transpose, emb145_transpose, emb246_transpose, emb356_transpose,
    ← Matrix.transpose_mul, Matrix.mul_assoc, Matrix.transpose_injective.eq_iff]

/-- The same two-step obstruction holds with the opposite product orientation. -/
theorem twice_opposite (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (h : ObeysOpp f L) (x : X) : L (f (f x)) = L x :=
  Matrix.transpose_injective (twice f _ ((obeysOpp_iff f L).mp h) x)

/-- Reversing the product convention does not restore a faithful realization. -/
theorem not_faithful_opposite (f : X ≃ X) (hf : ¬ Function.Involutive f)
    (L : X → Matrix (Fin 3) (Fin 3) E) (h : ObeysOpp f L) : ¬ Function.Injective L :=
  fun hL ↦ hf (fun x ↦ hL (twice_opposite f L h x))

end IntegrableSystems.Simplex.CoordinatewiseMatrixRigidity
