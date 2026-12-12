module

public import IntegrableSystems.Simplex.TGL2Finite.TwistedTriangular

/-!
# Triangular families whose local map preserves the diagonal entries

The twisted families of `TwistedTriangular.lean` fail the tetrahedron equation because their
local map rescales the diagonal entries of the three blocks. This file proves the converse
positive statement. For an upper-triangular family `[[a(x), b(x)], [0, d(x)]]` with nonzero
diagonal entries on an arbitrary carrier, the original local iff implies the tetrahedron
equation as soon as each local output has the diagonal entries of the corresponding input.
`RigidDiagonal` is a condition on the diagonal pairs alone that forces this: the three diagonal
equations of the local relation have only the trivial solution inside the family. Constant
diagonals are rigid, so the fixed-diagonal theorem is the special case of one diagonal pair.
No finiteness and no injectivity of labels is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Finite

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge TrackT.LaxOutputSeparation

variable {K X : Type*} [Field K]

/-- The actual six-factor product of an upper-triangular family. -/
theorem tri_canonicalProduct (a b d : X → K) (s : State X) :
    canonicalProduct (factor (fun x ↦ tri (a x) (b x) (d x))) s =
      !![a (s 0) * a (s 1) * a (s 3), b (s 0) * a (s 2) * a (s 4),
          (b (s 0) * b (s 2) + a (s 0) * b (s 1) * d (s 2)) * a (s 5),
          (b (s 0) * b (s 2) + a (s 0) * b (s 1) * d (s 2)) * b (s 5) +
            (b (s 0) * a (s 2) * b (s 4) + a (s 0) * a (s 1) * b (s 3) * d (s 4)) * d (s 5);
        0, d (s 0) * a (s 2) * a (s 4), d (s 0) * b (s 2) * a (s 5),
          d (s 0) * b (s 2) * b (s 5) + d (s 0) * a (s 2) * b (s 4) * d (s 5);
        0, 0, d (s 1) * d (s 2) * a (s 5), d (s 1) * d (s 2) * b (s 5);
        0, 0, 0, d (s 3) * d (s 4) * d (s 5)] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [canonicalProduct, word, factor, planeFactor, tri, Matrix.mul_apply,
    Fin.sum_univ_succ]
  all_goals ring

/-- Two states with equal diagonal entries and equal six-factor products have equal
off-diagonal entries. The entries are recovered in the order `0, 2, 5, 1, 4, 3`. -/
theorem tri_offDiagonal_of_canonicalProduct (a b d : X → K) (ha : ∀ x, a x ≠ 0)
    (hd : ∀ x, d x ≠ 0) (s t : State X) (hat : ∀ i, a (s i) = a (t i))
    (hdt : ∀ i, d (s i) = d (t i))
    (h : canonicalProduct (factor (fun x ↦ tri (a x) (b x) (d x))) s =
      canonicalProduct (factor (fun x ↦ tri (a x) (b x) (d x))) t) (i : Fin 6) :
    b (s i) = b (t i) := by
  rw [tri_canonicalProduct, tri_canonicalProduct] at h
  simp only [hat, hdt] at h
  have h01 : b (s 0) * a (t 2) * a (t 4) = b (t 0) * a (t 2) * a (t 4) :=
    congrArg (fun M ↦ M 0 1) h
  have h12 : d (t 0) * b (s 2) * a (t 5) = d (t 0) * b (t 2) * a (t 5) :=
    congrArg (fun M ↦ M 1 2) h
  have h23 : d (t 1) * d (t 2) * b (s 5) = d (t 1) * d (t 2) * b (t 5) :=
    congrArg (fun M ↦ M 2 3) h
  have h02 : (b (s 0) * b (s 2) + a (t 0) * b (s 1) * d (t 2)) * a (t 5) =
      (b (t 0) * b (t 2) + a (t 0) * b (t 1) * d (t 2)) * a (t 5) :=
    congrArg (fun M ↦ M 0 2) h
  have h13 : d (t 0) * b (s 2) * b (s 5) + d (t 0) * a (t 2) * b (s 4) * d (t 5) =
      d (t 0) * b (t 2) * b (t 5) + d (t 0) * a (t 2) * b (t 4) * d (t 5) :=
    congrArg (fun M ↦ M 1 3) h
  have h03 : (b (s 0) * b (s 2) + a (t 0) * b (s 1) * d (t 2)) * b (s 5) +
        (b (s 0) * a (t 2) * b (s 4) + a (t 0) * a (t 1) * b (s 3) * d (t 4)) * d (t 5) =
      (b (t 0) * b (t 2) + a (t 0) * b (t 1) * d (t 2)) * b (t 5) +
        (b (t 0) * a (t 2) * b (t 4) + a (t 0) * a (t 1) * b (t 3) * d (t 4)) * d (t 5) :=
    congrArg (fun M ↦ M 0 3) h
  have e0 : b (s 0) = b (t 0) := by
    apply mul_right_cancel₀ (mul_ne_zero (ha (t 2)) (ha (t 4)))
    linear_combination h01
  have e2 : b (s 2) = b (t 2) := by
    apply mul_right_cancel₀ (mul_ne_zero (hd (t 0)) (ha (t 5)))
    linear_combination h12
  have e5 : b (s 5) = b (t 5) := by
    apply mul_right_cancel₀ (mul_ne_zero (hd (t 1)) (hd (t 2)))
    linear_combination h23
  rw [e0, e2] at h02 h03
  rw [e2, e5] at h13
  have e1 : b (s 1) = b (t 1) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (ha (t 0)) (hd (t 2))) (ha (t 5)))
    linear_combination h02
  have e4 : b (s 4) = b (t 4) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hd (t 0)) (ha (t 2))) (hd (t 5)))
    linear_combination h13
  rw [e1, e4, e5] at h03
  have e3 : b (s 3) = b (t 3) := by
    apply mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (ha (t 0)) (ha (t 1))) (hd (t 4))) (hd (t 5)))
    linear_combination h03
  fin_cases i <;> assumption

/-- A coordinatewise invariant of the local map is an invariant of each supported update. -/
theorem onTriple_invariant {D : Type*} (f : X → D) (R : Triple X → Triple X)
    (hf : ∀ q, f (R q).1 = f q.1 ∧ f (R q).2.1 = f q.2.1 ∧ f (R q).2.2 = f q.2.2)
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s : State X) (l : Fin 6) :
    f (onTriple R i j k s l) = f (s l) := by
  obtain ⟨h1, h2, h3⟩ := hf (readTriple s i j k)
  by_cases hk : l = k
  · subst hk
    simpa [onTriple, readTriple] using h3
  · by_cases hj : l = j
    · subst hj
      simpa [onTriple, readTriple, hk] using h2
    · by_cases hi : l = i
      · subst hi
        simpa [onTriple, readTriple, hk, hj] using h1
      · simp [onTriple, hk, hj, hi]

/-- A coordinatewise invariant of the local map is constant along the left path. -/
theorem leftPath_invariant {D : Type*} (f : X → D) (R : Triple X → Triple X)
    (hf : ∀ q, f (R q).1 = f q.1 ∧ f (R q).2.1 = f q.2.1 ∧ f (R q).2.2 = f q.2.2)
    (s : State X) (l : Fin 6) : f (leftPath R s l) = f (s l) := by
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄]
  rw [onTriple_invariant f R hf (by decide) (by decide) (by decide),
    onTriple_invariant f R hf (by decide) (by decide) (by decide),
    onTriple_invariant f R hf (by decide) (by decide) (by decide),
    onTriple_invariant f R hf (by decide) (by decide) (by decide)]

/-- A coordinatewise invariant of the local map is constant along the right path. -/
theorem rightPath_invariant {D : Type*} (f : X → D) (R : Triple X → Triple X)
    (hf : ∀ q, f (R q).1 = f q.1 ∧ f (R q).2.1 = f q.2.1 ∧ f (R q).2.2 = f q.2.2)
    (s : State X) (l : Fin 6) : f (rightPath R s l) = f (s l) := by
  simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄]
  rw [onTriple_invariant f R hf (by decide) (by decide) (by decide),
    onTriple_invariant f R hf (by decide) (by decide) (by decide),
    onTriple_invariant f R hf (by decide) (by decide) (by decide),
    onTriple_invariant f R hf (by decide) (by decide) (by decide)]

/-- An upper-triangular family with nonzero diagonal entries and the original local iff is a
tetrahedron map whenever its local map preserves the diagonal entries of each of the three
blocks. The carrier is arbitrary and labels may repeat. -/
theorem tetrahedron_of_diagonal_preserving (a b d : X → K) (ha : ∀ x, a x ≠ 0)
    (hd : ∀ x, d x ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ tri (a x) (b x) (d x)) q q' ↔ q' = R q)
    (hdiag : ∀ q, (a (R q).1, d (R q).1) = (a q.1, d q.1) ∧
      (a (R q).2.1, d (R q).2.1) = (a q.2.1, d q.2.1) ∧
      (a (R q).2.2, d (R q).2.2) = (a q.2.2, d q.2.2)) : IsTetrahedronMap R := by
  intro s
  have hp := canonicalProduct_paths_of_local (fun x ↦ tri (a x) (b x) (d x)) R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  have hlr (i : Fin 6) : (a (leftPath R s i), d (leftPath R s i)) =
      (a (rightPath R s i), d (rightPath R s i)) :=
    (leftPath_invariant (fun x ↦ (a x, d x)) R hdiag s i).trans
      (rightPath_invariant (fun x ↦ (a x, d x)) R hdiag s i).symm
  have hb := tri_offDiagonal_of_canonicalProduct a b d ha hd _ _
    (fun i ↦ congrArg Prod.fst (hlr i)) (fun i ↦ congrArg Prod.snd (hlr i)) hp
  funext i
  refine eq_of_output_of_matrix_eq _ R h _ _ (outputLabel_leftPath R s i) ?_
  have hai : a (leftPath R s i) = a (rightPath R s i) := congrArg Prod.fst (hlr i)
  have hdi : d (leftPath R s i) = d (rightPath R s i) := congrArg Prod.snd (hlr i)
  change tri _ _ _ = tri _ _ _
  rw [hb i, hai, hdi]

/-! ### The lower-triangular orientation -/

/-- A lower-triangular two-by-two block. -/
def ltri (a c d : K) : Matrix (Fin 2) (Fin 2) K := !![a, 0; c, d]

/-- The literal local Lax equation between lower-triangular blocks is six scalar equations.
Capital letters are the output blocks. -/
theorem ltri_local_iff (a₁ c₁ d₁ a₂ c₂ d₂ a₃ c₃ d₃ A₁ C₁ D₁ A₂ C₂ D₂ A₃ C₃ D₃ : K) :
    emb12 (ltri A₁ C₁ D₁) * emb13 (ltri A₂ C₂ D₂) * emb23 (ltri A₃ C₃ D₃) =
        emb23 (ltri a₃ c₃ d₃) * emb13 (ltri a₂ c₂ d₂) * emb12 (ltri a₁ c₁ d₁) ↔
      A₁ * A₂ = a₁ * a₂ ∧ C₁ * A₂ = a₃ * c₁ ∧ D₁ * A₃ = a₃ * d₁ ∧
        C₂ = c₁ * c₃ + a₁ * c₂ * d₃ ∧ D₂ * C₃ = c₃ * d₁ ∧ D₂ * D₃ = d₂ * d₃ := by
  have hf : emb12 (ltri A₁ C₁ D₁) * emb13 (ltri A₂ C₂ D₂) * emb23 (ltri A₃ C₃ D₃) =
      !![A₁ * A₂, 0, 0; C₁ * A₂, D₁ * A₃, 0; C₂, D₂ * C₃, D₂ * D₃] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ltri, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
  have hr : emb23 (ltri a₃ c₃ d₃) * emb13 (ltri a₂ c₂ d₂) * emb12 (ltri a₁ c₁ d₁) =
      !![a₁ * a₂, 0, 0; a₃ * c₁, a₃ * d₁, 0; c₁ * c₃ + a₁ * c₂ * d₃, c₃ * d₁, d₂ * d₃] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ltri, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  rw [hf, hr]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 0 0) h, congrArg (fun M ↦ M 1 0) h, congrArg (fun M ↦ M 1 1) h,
      congrArg (fun M ↦ M 2 0) h, congrArg (fun M ↦ M 2 1) h, congrArg (fun M ↦ M 2 2) h⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

/-- The actual six-factor product of a lower-triangular family. -/
theorem ltri_canonicalProduct (a c d : X → K) (s : State X) :
    canonicalProduct (factor (fun x ↦ ltri (a x) (c x) (d x))) s =
      !![a (s 0) * a (s 1) * a (s 3), 0, 0, 0;
        c (s 0) * a (s 1) * a (s 3), d (s 0) * a (s 2) * a (s 4), 0, 0;
        c (s 1) * a (s 3), d (s 1) * c (s 2) * a (s 4), d (s 1) * d (s 2) * a (s 5), 0;
        c (s 3), d (s 3) * c (s 4), d (s 3) * d (s 4) * c (s 5),
          d (s 3) * d (s 4) * d (s 5)] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [canonicalProduct, word, factor, planeFactor, ltri, Matrix.mul_apply,
    Fin.sum_univ_succ]
  all_goals ring

/-- Two states with equal diagonal entries and equal six-factor products have equal
lower-left entries. Each entry is read off one matrix entry. -/
theorem ltri_offDiagonal_of_canonicalProduct (a c d : X → K) (ha : ∀ x, a x ≠ 0)
    (hd : ∀ x, d x ≠ 0) (s t : State X) (hat : ∀ i, a (s i) = a (t i))
    (hdt : ∀ i, d (s i) = d (t i))
    (h : canonicalProduct (factor (fun x ↦ ltri (a x) (c x) (d x))) s =
      canonicalProduct (factor (fun x ↦ ltri (a x) (c x) (d x))) t) (i : Fin 6) :
    c (s i) = c (t i) := by
  rw [ltri_canonicalProduct, ltri_canonicalProduct] at h
  simp only [hat, hdt] at h
  have h10 : c (s 0) * a (t 1) * a (t 3) = c (t 0) * a (t 1) * a (t 3) :=
    congrArg (fun M ↦ M 1 0) h
  have h20 : c (s 1) * a (t 3) = c (t 1) * a (t 3) := congrArg (fun M ↦ M 2 0) h
  have h21 : d (t 1) * c (s 2) * a (t 4) = d (t 1) * c (t 2) * a (t 4) :=
    congrArg (fun M ↦ M 2 1) h
  have h30 : c (s 3) = c (t 3) := congrArg (fun M ↦ M 3 0) h
  have h31 : d (t 3) * c (s 4) = d (t 3) * c (t 4) := congrArg (fun M ↦ M 3 1) h
  have h32 : d (t 3) * d (t 4) * c (s 5) = d (t 3) * d (t 4) * c (t 5) :=
    congrArg (fun M ↦ M 3 2) h
  have e0 : c (s 0) = c (t 0) := by
    apply mul_right_cancel₀ (mul_ne_zero (ha (t 1)) (ha (t 3)))
    linear_combination h10
  have e1 : c (s 1) = c (t 1) := mul_right_cancel₀ (ha (t 3)) h20
  have e2 : c (s 2) = c (t 2) := by
    apply mul_right_cancel₀ (mul_ne_zero (hd (t 1)) (ha (t 4)))
    linear_combination h21
  have e4 : c (s 4) = c (t 4) := mul_left_cancel₀ (hd (t 3)) h31
  have e5 : c (s 5) = c (t 5) :=
    mul_left_cancel₀ (mul_ne_zero (hd (t 3)) (hd (t 4))) h32
  fin_cases i <;> assumption

/-- The lower-triangular form of `tetrahedron_of_diagonal_preserving`. -/
theorem tetrahedron_of_diagonal_preserving_lower (a c d : X → K) (ha : ∀ x, a x ≠ 0)
    (hd : ∀ x, d x ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ ltri (a x) (c x) (d x)) q q' ↔ q' = R q)
    (hdiag : ∀ q, (a (R q).1, d (R q).1) = (a q.1, d q.1) ∧
      (a (R q).2.1, d (R q).2.1) = (a q.2.1, d q.2.1) ∧
      (a (R q).2.2, d (R q).2.2) = (a q.2.2, d q.2.2)) : IsTetrahedronMap R := by
  intro s
  have hp := canonicalProduct_paths_of_local (fun x ↦ ltri (a x) (c x) (d x)) R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  have hlr (i : Fin 6) : (a (leftPath R s i), d (leftPath R s i)) =
      (a (rightPath R s i), d (rightPath R s i)) :=
    (leftPath_invariant (fun x ↦ (a x, d x)) R hdiag s i).trans
      (rightPath_invariant (fun x ↦ (a x, d x)) R hdiag s i).symm
  have hc := ltri_offDiagonal_of_canonicalProduct a c d ha hd _ _
    (fun i ↦ congrArg Prod.fst (hlr i)) (fun i ↦ congrArg Prod.snd (hlr i)) hp
  funext i
  refine eq_of_output_of_matrix_eq _ R h _ _ (outputLabel_leftPath R s i) ?_
  have hai : a (leftPath R s i) = a (rightPath R s i) := congrArg Prod.fst (hlr i)
  have hdi : d (leftPath R s i) = d (rightPath R s i) := congrArg Prod.snd (hlr i)
  change ltri _ _ _ = ltri _ _ _
  rw [hc i, hai, hdi]

/-- The diagonal pairs of a triangular family are rigid when the three diagonal equations of
the local relation have only the trivial solution inside the family. For a set of diagonal
matrices this is the uniqueness half of the original local iff. -/
def RigidDiagonal (a d : X → K) : Prop :=
  ∀ x y z u v w : X, a u * a v = a x * a y → d u * a w = a z * d x → d v * d w = d y * d z →
    (a u, d u) = (a x, d x) ∧ (a v, d v) = (a y, d y) ∧ (a w, d w) = (a z, d z)

/-- An upper-triangular family over rigid diagonal pairs, with the original local iff, is a
tetrahedron map. Constant diagonals are the special case of a single pair. -/
theorem tetrahedron_of_rigidDiagonal (a b d : X → K) (ha : ∀ x, a x ≠ 0) (hd : ∀ x, d x ≠ 0)
    (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ tri (a x) (b x) (d x)) q q' ↔ q' = R q)
    (hrigid : RigidDiagonal a d) : IsTetrahedronMap R := by
  refine tetrahedron_of_diagonal_preserving a b d ha hd R h (fun q ↦ ?_)
  obtain ⟨e1, -, -, e4, -, e6⟩ := (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    ((h q (R q)).mpr rfl)
  exact hrigid q.1 q.2.1 q.2.2 (R q).1 (R q).2.1 (R q).2.2 e1 e4 e6

/-- Constant diagonal entries are rigid. -/
theorem rigidDiagonal_const (a₀ d₀ : K) : RigidDiagonal (fun _ : X ↦ a₀) (fun _ : X ↦ d₀) :=
  fun _ _ _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

/-- The control for the twisted counterexample: on the same carrier with trivial twist, the
blocks are `[[g, b], [0, g]]`, the diagonal pairs are rigid because `G` has no element of
order two, and the local map is a tetrahedron map. -/
theorem tetrahedron_of_trivial_twist (G : Subgroup Kˣ) (hsq : ∀ g : G, g ^ 2 = 1 → g = 1) :
    IsTetrahedronMap (map G 1) := by
  have hσ : ∀ b : K, sigma G 1 b = 1 := fun b ↦ by simp [sigma]
  refine tetrahedron_of_rigidDiagonal (fun x : G × K ↦ cf x.1) (fun x ↦ x.2)
    (fun x ↦ cf x.1 * cf (sigma G 1 x.2) ^ 2) (fun x ↦ cf_ne_zero _)
    (fun x ↦ mul_ne_zero (cf_ne_zero _) (pow_ne_zero 2 (cf_ne_zero _))) (map G 1)
    (local_iff_map G 1 hsq) ?_
  intro x y z u v w h1 h2 h3
  simp only [hσ, cf_one, one_pow, mul_one] at h1 h2 h3 ⊢
  have nx := cf_ne_zero x.1
  have hu : cf u.1 = cf x.1 := by
    have hg : (u.1 / x.1) ^ 2 = 1 := by
      apply cf_injective
      simp only [cf_div, cf_pow, cf_one]
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 nx)]
      apply mul_right_cancel₀ (mul_ne_zero (cf_ne_zero y.1) (cf_ne_zero z.1))
      linear_combination (cf u.1 * cf w.1) * h1 + (cf x.1 * cf y.1) * h2 - cf u.1 ^ 2 * h3
    exact congrArg cf (div_eq_one.mp (hsq _ hg))
  have hv : cf v.1 = cf y.1 := by
    rw [hu] at h1
    exact mul_left_cancel₀ nx h1
  have hw : cf w.1 = cf z.1 := by
    rw [hu] at h2
    apply mul_left_cancel₀ nx
    linear_combination h2
  rw [hu, hv, hw]
  exact ⟨rfl, rfl, rfl⟩

/-- For a family of diagonal matrices every input solves its own local equation, so the
original local iff forces the identity map. Zero diagonal entries are allowed. -/
theorem map_eq_self_of_diagonal (a d : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ tri (a x) 0 (d x)) q q' ↔ q' = R q) (q : Triple X) :
    R q = q := by
  refine ((h q q).mp ?_).symm
  rw [LocalEquation]
  exact (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨rfl, by ring, by ring, by ring, by ring, rfl⟩

/-- Every family of diagonal matrices with the original local iff is a tetrahedron map. -/
theorem tetrahedron_of_diagonal (a d : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ tri (a x) 0 (d x)) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  have hR : R = id := funext (map_eq_self_of_diagonal a d R h)
  subst hR
  have hstep (i j k : Fin 6) (s : State X) : onTriple id i j k s = s := by
    funext l
    simp only [onTriple, readTriple, id, Function.update_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  intro s
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, hstep]

end IntegrableSystems.Simplex.TGL2Finite
