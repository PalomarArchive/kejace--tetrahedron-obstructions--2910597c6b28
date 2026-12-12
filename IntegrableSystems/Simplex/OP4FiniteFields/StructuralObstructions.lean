module

public import IntegrableSystems.Simplex.TGL2Finite.FiniteField
public import IntegrableSystems.Simplex.TGL2Finite.TwoGroup
public import IntegrableSystems.Simplex.OP4FiniteFields.ZModTwo

/-!
# General structural obstructions for `T-GL2-FIN` and 2-group-unit fields

This file proves field-independent and 2-group-unit structural results for finite families of
invertible `2 × 2` matrices satisfying the original all-input/all-output local Lax iff:

1. **Swap isolation (`tetrahedron_of_mem_swap`)**: Over any field `K`, the swap matrix
   `J = !![0, 1; 1, 0]` satisfies `fwd(M, J, J) = rev(J, M, J) = fwd(J, J, M)` for every
   `M : Matrix (Fin 2) (Fin 2) K`. Hence any inclusion family `S` with the local iff that
   contains `J` must be the singleton `{J}`, and therefore yields a tetrahedron map.
2. **Exact automorphisms of the local equation**:
   - `antiTranspose M = !![M 1 1, M 0 1; M 1 0, M 0 0]` (`J Mᵀ J`) preserves invertibility and
     the local iff (reversing the outer slots `(1 ↔ 3)`).
   - `diagScale α M = !![α * M 0 0, M 0 1; M 1 0, α⁻¹ * M 1 1]` preserves invertibility and
     the local iff for every unit `α : Kˣ`.
3. **Sign-flip uniqueness obstruction (`not_sign_flip_mem_of_local_iff`)**: Whenever `(2 : K) ≠ 0`,
   `fwd(-U, tauPlus V, -W) = fwd(U, V, W)` for all `U, V, W`, where `tauPlus = diagScale (-1)`.
   Thus no local output `(u, v, w) = R q` of an invertible inclusion family can have all three of
   `-u`, `tauPlus v`, `-w` in `S`.
4. **2-group-unit obstructions** (simultaneously covering `𝔽₂`, `𝔽₉`, and all Fermat primes `𝔽_p`):
   - `RigidDiagonal.eq_one_of_mul_closed_two_group`: a nonempty `RigidDiagonal` set of unit pairs
     in a field whose unit group is a `2`-group admits no nontrivial multiplicative translation
     symmetry `(t₁, t₂) • D = D`.
   - `not_local_iff_of_homomorphic_twist_two_group`: over any field whose unit group is a `2`-group,
     for any nontrivial subgroup `G ≤ Kˣ`, any homomorphism `ψ : G →* Kˣ`, and ANY arbitrary twist
     function `τ : K → Kˣ`, the upper-triangular family `[[g, b], [0, ψ(g) * τ(b)]]` cannot satisfy
     the original local iff (generalizing the failure of `TwistedTriangular` to arbitrary
     `b`-dependence and homomorphic diagonals).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP4FiniteFields

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge TGL2Finite

variable {K : Type*} [Field K]

/-! ### 1. Swap isolation over every field -/

/-- The `2 × 2` swap matrix `[[0, 1], [1, 0]]`. -/
def swapMat (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]

theorem fwd_mul_swap_swap (M : Matrix (Fin 2) (Fin 2) K) :
    emb12 M * emb13 (swapMat K) * emb23 (swapMat K) =
      emb23 (swapMat K) * emb13 M * emb12 (swapMat K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

theorem fwd_swap_swap_mul (M : Matrix (Fin 2) (Fin 2) K) :
    emb12 (swapMat K) * emb13 (swapMat K) * emb23 M =
      emb23 (swapMat K) * emb13 M * emb12 (swapMat K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- In any inclusion family with the local iff that contains the swap matrix `J`, every member
equals `J`. -/
theorem eq_swap_of_mem_swap (S : Set (Matrix (Fin 2) (Fin 2) K))
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat K ∈ S) {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ S) : M = swapMat K := by
  let jS : S := ⟨swapMat K, hJ⟩
  let mS : S := ⟨M, hM⟩
  have h1 : (mS, jS, jS) = R (jS, mS, jS) :=
    (hloc (jS, mS, jS) (mS, jS, jS)).mp (fwd_mul_swap_swap M)
  have h2 : (jS, jS, mS) = R (jS, mS, jS) :=
    (hloc (jS, mS, jS) (jS, jS, mS)).mp (fwd_swap_swap_mul M)
  exact congrArg (fun q : Triple S ↦ q.1.1) (h1.trans h2.symm)

/-- Any inclusion family containing the swap matrix `J` and satisfying the local iff is a
tetrahedron map (it is the singleton `{J}`). -/
theorem tetrahedron_of_mem_swap (S : Set (Matrix (Fin 2) (Fin 2) K))
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat K ∈ S) : IsTetrahedronMap R := by
  have : Subsingleton S := ⟨fun a b ↦ Subtype.ext
    ((eq_swap_of_mem_swap S R hloc hJ a.2).trans (eq_swap_of_mem_swap S R hloc hJ b.2).symm)⟩
  exact isTetrahedronMap_of_subsingleton R

/-! ### 2. Exact automorphisms of the local equation -/

/-- Anti-transpose `J Mᵀ J`: swaps the diagonal entries `(0,0) ↔ (1,1)` and fixes the
off-diagonal entries. -/
def antiTranspose (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 1 1, M 0 1; M 1 0, M 0 0]

omit [Field K] in
theorem antiTranspose_involutive (M : Matrix (Fin 2) (Fin 2) K) :
    antiTranspose (antiTranspose M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiTranspose]

theorem antiTranspose_det (M : Matrix (Fin 2) (Fin 2) K) :
    (antiTranspose M).det = M.det := by
  simp [antiTranspose, Matrix.det_fin_two, mul_comm]

/-- Anti-transpose preserves the literal local Lax equation while reversing the outer slots. -/
theorem localEquation_antiTranspose_iff (X Y Z U V W : Matrix (Fin 2) (Fin 2) K) :
    emb12 (antiTranspose W) * emb13 (antiTranspose V) * emb23 (antiTranspose U) =
        emb23 (antiTranspose X) * emb13 (antiTranspose Y) * emb12 (antiTranspose Z) ↔
      emb12 U * emb13 V * emb23 W = emb23 Z * emb13 Y * emb12 X := by
  constructor
  · intro h
    ext i j
    fin_cases i <;> fin_cases j
    · have := congrArg (fun M ↦ M 2 2) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 1 2) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 0 2) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 2 1) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 1 1) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 0 1) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 2 0) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 1 0) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 0 0) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
  · intro h
    ext i j
    fin_cases i <;> fin_cases j
    · have := congrArg (fun M ↦ M 2 2) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 1 2) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 0 2) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 2 1) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 1 1) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 0 1) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 2 0) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 1 0) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this
    · have := congrArg (fun M ↦ M 0 0) h
      simp [antiTranspose, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this

/-- Diagonal rescaling `[[α a, b], [c, α⁻¹ d]]` for a unit `α : Kˣ`. -/
def diagScale (α : Kˣ) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![(α : K) * M 0 0, M 0 1; M 1 0, (α : K)⁻¹ * M 1 1]

theorem diagScale_det (α : Kˣ) (M : Matrix (Fin 2) (Fin 2) K) :
    (diagScale α M).det = M.det := by
  simp only [diagScale, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hα : (α : K) * (α : K)⁻¹ = 1 := mul_inv_cancel₀ α.ne_zero
  linear_combination (M 0 0 * M 1 1) * hα

theorem diagScale_inv (α : Kˣ) (M : Matrix (Fin 2) (Fin 2) K) :
    diagScale α⁻¹ (diagScale α M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagScale]

/-- Diagonal scaling by a unit `α : Kˣ` is an exact automorphism of the literal local equation. -/
theorem localEquation_diagScale_iff (α : Kˣ) (X Y Z U V W : Matrix (Fin 2) (Fin 2) K) :
    emb12 (diagScale α U) * emb13 (diagScale α V) * emb23 (diagScale α W) =
        emb23 (diagScale α Z) * emb13 (diagScale α Y) * emb12 (diagScale α X) ↔
      emb12 U * emb13 V * emb23 W = emb23 Z * emb13 Y * emb12 X := by
  have ha : (α : K) ≠ 0 := α.ne_zero
  have hb : (α : K)⁻¹ ≠ 0 := inv_ne_zero ha
  have hab : (α : K) * (α : K)⁻¹ = 1 := mul_inv_cancel₀ ha
  constructor
  · intro h
    ext i j
    fin_cases i <;> fin_cases j
    · have := congrArg (fun M ↦ M 0 0) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      apply mul_left_cancel₀ (mul_ne_zero ha ha)
      linear_combination this
    · have := congrArg (fun M ↦ M 0 1) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      apply mul_left_cancel₀ ha
      linear_combination this
    · have := congrArg (fun M ↦ M 0 2) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this - (U 0 0 * V 0 1 * W 1 1) * hab
    · have := congrArg (fun M ↦ M 1 0) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      apply mul_left_cancel₀ ha
      linear_combination this
    · have := congrArg (fun M ↦ M 1 1) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this + (Z 0 0 * X 1 1 - U 1 1 * W 0 0) * hab
    · have := congrArg (fun M ↦ M 1 2) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      apply mul_left_cancel₀ hb
      linear_combination this
    · have := congrArg (fun M ↦ M 2 0) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this + (Z 1 1 * Y 1 0 * X 0 0) * hab
    · have := congrArg (fun M ↦ M 2 1) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      apply mul_left_cancel₀ hb
      linear_combination this
    · have := congrArg (fun M ↦ M 2 2) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      apply mul_left_cancel₀ (mul_ne_zero hb hb)
      linear_combination this
  · intro h
    ext i j
    fin_cases i <;> fin_cases j
    · have := congrArg (fun M ↦ M 0 0) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination (α : K) * (α : K) * this
    · have := congrArg (fun M ↦ M 0 1) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination (α : K) * this
    · have := congrArg (fun M ↦ M 0 2) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this + (U 0 0 * V 0 1 * W 1 1) * hab
    · have := congrArg (fun M ↦ M 1 0) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination (α : K) * this
    · have := congrArg (fun M ↦ M 1 1) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this + (U 1 1 * W 0 0 - Z 0 0 * X 1 1) * hab
    · have := congrArg (fun M ↦ M 1 2) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination (α : K)⁻¹ * this
    · have := congrArg (fun M ↦ M 2 0) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination this - (Z 1 1 * Y 1 0 * X 0 0) * hab
    · have := congrArg (fun M ↦ M 2 1) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination (α : K)⁻¹ * this
    · have := congrArg (fun M ↦ M 2 2) h
      simp [diagScale, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at this ⊢
      linear_combination (α : K)⁻¹ * (α : K)⁻¹ * this

/-! ### 3. Universal sign-flip uniqueness obstruction -/

/-- Negating both diagonal entries while fixing off-diagonal entries (`diagScale (-1)`). -/
def tauPlus (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![-M 0 0, M 0 1; M 1 0, -M 1 1]

/-- Exact forward-product sign-flip identity, valid for all `2 × 2` matrices over any field. -/
theorem fwd_neg_tauPlus_neg (U V W : Matrix (Fin 2) (Fin 2) K) :
    emb12 (-U) * emb13 (tauPlus V) * emb23 (-W) = emb12 U * emb13 V * emb23 W := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauPlus, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- In characteristic not two, an invertible matrix is never equal to its own negation. -/
theorem neg_ne_self_of_det_ne_zero (h2 : (2 : K) ≠ 0) {M : Matrix (Fin 2) (Fin 2) K}
    (hdet : M.det ≠ 0) : -M ≠ M := by
  intro h
  have hzero : M = 0 := by
    ext i j
    have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) K ↦ A i j) h
    simp only [Matrix.neg_apply] at hij
    have h2m : (2 : K) * M i j = 0 := by linear_combination -hij
    exact (mul_eq_zero.mp h2m).resolve_left h2
  rw [hzero, Matrix.det_zero] at hdet
  exact hdet rfl

/-- Universal sign-flip uniqueness obstruction: in characteristic not two, for any local output
`(u, v, w) = R q` of an invertible inclusion family with the local iff, the sign-flipped triple
`(-u, tauPlus v, -w)` cannot lie in `S³`. -/
theorem not_sign_flip_mem_of_local_iff (h2 : (2 : K) ≠ 0)
    (S : Set (Matrix (Fin 2) (Fin 2) K)) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (q : Triple S) :
    ¬ (-(R q).1.1 ∈ S ∧ tauPlus (R q).2.1.1 ∈ S ∧ -(R q).2.2.1 ∈ S) := by
  rintro ⟨hu, hv, hw⟩
  have hR : LocalEquation Subtype.val q (R q) := (hloc q (R q)).mpr rfl
  have hflip : LocalEquation Subtype.val q
      (⟨-(R q).1.1, hu⟩, ⟨tauPlus (R q).2.1.1, hv⟩, ⟨-(R q).2.2.1, hw⟩) := by
    change emb12 (-(R q).1.1) * emb13 (tauPlus (R q).2.1.1) * emb23 (-(R q).2.2.1) = _
    rw [fwd_neg_tauPlus_neg]
    exact hR
  have heq := (hloc q _).mp hflip
  have huEq : -(R q).1.1 = (R q).1.1 := congrArg (fun t : Triple S ↦ t.1.1) heq
  exact neg_ne_self_of_det_ne_zero h2 (hdet _ (R q).1.2) huEq

/-! ### 4. Obstructions over every 2-group-unit field -/

/-- In characteristic not two, a `RigidDiagonal` family with nonzero `a`-entries cannot contain
both `(a, d)` and `(-a, -d)`. -/
theorem RigidDiagonal.not_neg_pair {X : Type*} {a d : X → K} (h2 : (2 : K) ≠ 0)
    (ha : ∀ x, a x ≠ 0) (hrigid : RigidDiagonal a d) {x y : X}
    (hax : a y = -a x) (hdx : d y = -d x) : False := by
  have heq := (hrigid x x x y y y (by rw [hax]; ring) (by rw [hdx, hax]; ring)
    (by rw [hdx]; ring)).1
  have h1 : a y = a x := congrArg Prod.fst heq
  rw [hax] at h1
  have h2a : (2 : K) * a x = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h2a).elim h2 (ha x)

/-- Over any field whose unit group is a `2`-group, a nonempty `RigidDiagonal` set of unit pairs
admits no nontrivial multiplicative translation symmetry `(t₁, t₂) • D = D`. -/
theorem RigidDiagonal.eq_one_of_mul_closed_two_group
    (h2grp : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j)
    (D : Set (Kˣ × Kˣ)) (hne : D.Nonempty)
    (hrigid : RigidDiagonal (fun p : D ↦ (p.1.1 : K)) (fun p : D ↦ (p.1.2 : K)))
    (t₁ t₂ : Kˣ) (hclosed : ∀ p ∈ D, (t₁ * p.1, t₂ * p.2) ∈ D) :
    t₁ = 1 ∧ t₂ = 1 := by
  by_contra hne1
  -- Find the 2-power order of (t₁, t₂) in Kˣ × Kˣ
  obtain ⟨j₁, hj₁⟩ := h2grp t₁
  obtain ⟨j₂, hj₂⟩ := h2grp t₂
  set m := max j₁ j₂
  have ht1_pow : t₁ ^ (2 ^ m) = 1 := by
    have hd : 2 ^ j₁ ∣ 2 ^ m := Nat.pow_dvd_pow 2 (le_max_left j₁ j₂)
    rw [← hj₁] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  have ht2_pow : t₂ ^ (2 ^ m) = 1 := by
    have hd : 2 ^ j₂ ∣ 2 ^ m := Nat.pow_dvd_pow 2 (le_max_right j₁ j₂)
    rw [← hj₂] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  -- Closure under powers of (t₁, t₂)
  have hpow_closed : ∀ n : ℕ, ∀ p ∈ D, (t₁ ^ n * p.1, t₂ ^ n * p.2) ∈ D := by
    intro n
    induction n with
    | zero => intro p hp; simpa using hp
    | succ n ih =>
      intro p hp
      have := hclosed _ (ih p hp)
      simpa [pow_succ', mul_assoc] using this
  -- Choose the largest exponent r < m where (t₁^(2^r), t₂^(2^r)) ≠ (1, 1)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', pow_zero, pow_one] at ht1_pow ht2_pow
    exact hne1 ⟨ht1_pow, ht2_pow⟩
  -- Find an element (s₁, s₂) = (t₁^k, t₂^k) of order 2 in Kˣ × Kˣ
  have hex_ord2 : ∃ s₁ s₂ : Kˣ, (s₁ ≠ 1 ∨ s₂ ≠ 1) ∧ s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧
      (∀ p ∈ D, (s₁ * p.1, s₂ * p.2) ∈ D) := by
    -- Induction on m: let r = max j₁ j₂ ≥ 1
    by_cases h1ge : j₂ ≤ j₁
    · have hj1_pos : 0 < j₁ := by omega
      refine ⟨t₁ ^ (2 ^ (j₁ - 1)), t₂ ^ (2 ^ (j₁ - 1)), Or.inl ?_, ?_, ?_, hpow_closed _⟩
      · intro h1
        have hd : orderOf t₁ ∣ 2 ^ (j₁ - 1) := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hj₁] at hd
        have hle := Nat.le_of_dvd (Nat.two_pow_pos _) hd
        have hlt : 2 ^ (j₁ - 1) < 2 ^ j₁ := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      · rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj1_pos, ← hj₁, pow_orderOf_eq_one]
      · rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj1_pos]
        exact orderOf_dvd_iff_pow_eq_one.mp (hj₂ ▸ Nat.pow_dvd_pow 2 h1ge)
    · have hj2_pos : 0 < j₂ := by omega
      have h2ge : j₁ ≤ j₂ := by omega
      refine ⟨t₁ ^ (2 ^ (j₂ - 1)), t₂ ^ (2 ^ (j₂ - 1)), Or.inr ?_, ?_, ?_, hpow_closed _⟩
      · intro h2
        have hd : orderOf t₂ ∣ 2 ^ (j₂ - 1) := orderOf_dvd_iff_pow_eq_one.mpr h2
        rw [hj₂] at hd
        have hle := Nat.le_of_dvd (Nat.two_pow_pos _) hd
        have hlt : 2 ^ (j₂ - 1) < 2 ^ j₂ := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      · rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj2_pos]
        exact orderOf_dvd_iff_pow_eq_one.mp (hj₁ ▸ Nat.pow_dvd_pow 2 h2ge)
      · rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hj2_pos, ← hj₂, pow_orderOf_eq_one]
  obtain ⟨s₁, s₂, hne_s, hs1, hs2, hs_cl⟩ := hex_ord2
  -- In any field, s^2 = 1 implies s = 1 or s = -1
  have eq_one_or_neg_one : ∀ s : Kˣ, s ^ 2 = 1 → (s : K) = 1 ∨ (s : K) = -1 := by
    intro s hs
    have hsq : (s : K) ^ 2 = 1 := by simpa using congrArg Units.val hs
    exact sq_eq_one_iff.mp hsq
  have h2ne : (2 : K) ≠ 0 := by
    intro h2z
    have hneg1 : (-1 : K) = 1 := by linear_combination -h2z
    rcases hne_s with h1 | h2
    · rcases eq_one_or_neg_one s₁ hs1 with h | h
      · exact h1 (Units.ext h)
      · exact h1 (Units.ext (h.trans hneg1))
    · rcases eq_one_or_neg_one s₂ hs2 with h | h
      · exact h2 (Units.ext h)
      · exact h2 (Units.ext (h.trans hneg1))
  obtain ⟨p, hp⟩ := hne
  let x : D := ⟨p, hp⟩
  let y : D := ⟨(s₁ * p.1, s₂ * p.2), hs_cl p hp⟩
  rcases eq_one_or_neg_one s₁ hs1 with h1 | h1 <;> rcases eq_one_or_neg_one s₂ hs2 with h2 | h2
  · exact hne_s.elim (fun h ↦ h (Units.ext h1)) (fun h ↦ h (Units.ext h2))
  · -- s₁ = 1, s₂ = -1: same a, opposite d
    have ha_eq : (y.1.1 : K) = (x.1.1 : K) := by
      change (s₁ : K) * (p.1 : K) = (p.1 : K)
      rw [h1, one_mul]
    have hd_eq : (y.1.2 : K) = (x.1.2 : K) :=
      congrArg Prod.snd (hrigid.pair_eq_of_a_eq ha_eq)
    change (s₂ : K) * (p.2 : K) = (p.2 : K) at hd_eq
    rw [h2, neg_one_mul] at hd_eq
    have : (2 : K) * (p.2 : K) = 0 := by linear_combination -hd_eq
    exact (mul_eq_zero.mp this).elim h2ne p.2.ne_zero
  · -- s₁ = -1, s₂ = 1: same d, opposite a
    have hd_eq : (y.1.2 : K) = (x.1.2 : K) := by
      change (s₂ : K) * (p.2 : K) = (p.2 : K)
      rw [h2, one_mul]
    have ha_eq : (y.1.1 : K) = (x.1.1 : K) :=
      congrArg Prod.fst (hrigid.pair_eq_of_d_eq hd_eq)
    change (s₁ : K) * (p.1 : K) = (p.1 : K) at ha_eq
    rw [h1, neg_one_mul] at ha_eq
    have : (2 : K) * (p.1 : K) = 0 := by linear_combination -ha_eq
    exact (mul_eq_zero.mp this).elim h2ne p.1.ne_zero
  · -- s₁ = -1, s₂ = -1: opposite pair (-a, -d)
    exact RigidDiagonal.not_neg_pair h2ne (fun z ↦ z.1.1.ne_zero) hrigid (x := x) (y := y)
      (by change (s₁ : K) * (p.1 : K) = -(p.1 : K); rw [h1, neg_one_mul])
      (by change (s₂ : K) * (p.2 : K) = -(p.2 : K); rw [h2, neg_one_mul])

/-- The diagonal slice (`b = 0`) of any upper-triangular family with the local iff is
`RigidDiagonal`. -/
theorem rigidDiagonal_of_upper_zero_slice
    (S : Set (Matrix (Fin 2) (Fin 2) K))
    (hup : ∀ M ∈ S, M 1 0 = 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    let S0 := {M ∈ S | M 0 1 = 0}
    RigidDiagonal (fun M : S0 ↦ M.1 0 0) (fun M : S0 ↦ M.1 1 1) := by
  intro S0 x y z u v w h1 h2 h3
  have hx : x.1 = tri (x.1 0 0) 0 (x.1 1 1) := by
    rw [← x.2.2]; exact eq_tri_of_lower_left x.1 (hup x.1 x.2.1)
  have hy : y.1 = tri (y.1 0 0) 0 (y.1 1 1) := by
    rw [← y.2.2]; exact eq_tri_of_lower_left y.1 (hup y.1 y.2.1)
  have hz : z.1 = tri (z.1 0 0) 0 (z.1 1 1) := by
    rw [← z.2.2]; exact eq_tri_of_lower_left z.1 (hup z.1 z.2.1)
  have hu : u.1 = tri (u.1 0 0) 0 (u.1 1 1) := by
    rw [← u.2.2]; exact eq_tri_of_lower_left u.1 (hup u.1 u.2.1)
  have hv : v.1 = tri (v.1 0 0) 0 (v.1 1 1) := by
    rw [← v.2.2]; exact eq_tri_of_lower_left v.1 (hup v.1 v.2.1)
  have hw : w.1 = tri (w.1 0 0) 0 (w.1 1 1) := by
    rw [← w.2.2]; exact eq_tri_of_lower_left w.1 (hup w.1 w.2.1)
  let xS : S := ⟨x.1, x.2.1⟩
  let yS : S := ⟨y.1, y.2.1⟩
  let zS : S := ⟨z.1, z.2.1⟩
  let uS : S := ⟨u.1, u.2.1⟩
  let vS : S := ⟨v.1, v.2.1⟩
  let wS : S := ⟨w.1, w.2.1⟩
  have hself : LocalEquation Subtype.val (xS, yS, zS) (xS, yS, zS) := by
    change emb12 x.1 * emb13 y.1 * emb23 z.1 = emb23 z.1 * emb13 y.1 * emb12 x.1
    rw [hx, hy, hz]
    exact (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨rfl, by ring, by ring, by ring, by ring, rfl⟩
  have hsol : LocalEquation Subtype.val (xS, yS, zS) (uS, vS, wS) := by
    change emb12 u.1 * emb13 v.1 * emb23 w.1 = emb23 z.1 * emb13 y.1 * emb12 x.1
    rw [hx, hy, hz, hu, hv, hw]
    exact (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨h1, by ring, by ring, h2, by ring, h3⟩
  have heq : (uS, vS, wS) = (xS, yS, zS) :=
    ((hloc _ _).mp hsol).trans ((hloc _ _).mp hself).symm
  have eu : u.1 = x.1 := congrArg (fun t : Triple S ↦ t.1.1) heq
  have ev : v.1 = y.1 := congrArg (fun t : Triple S ↦ t.2.1.1) heq
  have ew : w.1 = z.1 := congrArg (fun t : Triple S ↦ t.2.2.1) heq
  dsimp only
  rw [eu, ev, ew]
  exact ⟨rfl, rfl, rfl⟩

/-- No generalized homomorphic twist family over any `2`-group-unit field:
for ANY field `K` whose unit group is a `2`-group (`𝔽₂`, `𝔽₉`, and every Fermat prime `𝔽_p`),
any nontrivial subgroup `G ≤ Kˣ`, any homomorphism `ψ : G →* Kˣ`, and ANY arbitrary twist
function `τ : K → Kˣ`, the upper-triangular family `[[g, b], [0, ψ(g) * τ(b)]]` (`g ∈ G, b ∈ K`)
cannot satisfy the original local Lax iff. -/
theorem not_local_iff_of_homomorphic_twist_two_group
    (h2grp : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j)
    (G : Subgroup Kˣ) (hG : ∃ g : G, g ≠ 1) (ψ : G →* Kˣ) (τ : K → Kˣ)
    (R : Triple (G × K) → Triple (G × K))
    (hloc : ∀ q q', LocalEquation (fun x : G × K ↦
      tri ((x.1 : Kˣ) : K) x.2 (((ψ x.1 * τ x.2 : Kˣ) : K))) q q' ↔ q' = R q) : False := by
  -- Reduce to the range inclusion family and apply RigidDiagonal.eq_one_of_mul_closed_two_group
  let blk : G × K → Matrix (Fin 2) (Fin 2) K :=
    fun x ↦ tri ((x.1 : Kˣ) : K) x.2 (((ψ x.1 * τ x.2 : Kˣ) : K))
  let S : Set (Matrix (Fin 2) (Fin 2) K) := Set.range blk
  have hup : ∀ M ∈ S, M 1 0 = 0 := by rintro _ ⟨x, rfl⟩; rfl
  let R' := LaxLabelReduction.reducedMap blk R
  have hloc' : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R' q :=
    LaxLabelReduction.reduced_local_iff blk R hloc
  have hrigS0 := rigidDiagonal_of_upper_zero_slice S hup R' hloc'
  -- The diagonal pairs {(g, ψ(g) * τ(0)) : g ∈ G} form a RigidDiagonal set closed under (g, ψ(g))
  let D : Set (Kˣ × Kˣ) := {p | ∃ g : G, p = ((g : Kˣ), ψ g * τ 0)}
  have hD_rig : RigidDiagonal (fun p : D ↦ (p.1.1 : K)) (fun p : D ↦ (p.1.2 : K)) := by
    intro x y z u v w h1 h2 h3
    have memS0 : ∀ p : D, tri (p.1.1 : K) 0 (p.1.2 : K) ∈ {M ∈ S | M 0 1 = 0} := by
      intro p
      obtain ⟨g, hg⟩ := p.2
      refine ⟨⟨(g, 0), ?_⟩, rfl⟩
      simp only [blk, hg]
    have := hrigS0 ⟨_, memS0 x⟩ ⟨_, memS0 y⟩ ⟨_, memS0 z⟩
      ⟨_, memS0 u⟩ ⟨_, memS0 v⟩ ⟨_, memS0 w⟩ h1 h2 h3
    simpa [tri] using this
  obtain ⟨g₀, hg₀⟩ := hG
  have hD_ne : D.Nonempty := ⟨(1, ψ 1 * τ 0), ⟨1, rfl⟩⟩
  have hclosed : ∀ p ∈ D, ((g₀ : Kˣ) * p.1, ψ g₀ * p.2) ∈ D := by
    rintro p ⟨g, rfl⟩
    refine ⟨g₀ * g, ?_⟩
    simp [map_mul, mul_assoc]
  have heq := RigidDiagonal.eq_one_of_mul_closed_two_group h2grp D hD_ne hD_rig
    (g₀ : Kˣ) (ψ g₀) hclosed
  exact hg₀ (Subtype.ext heq.1)

end IntegrableSystems.Simplex.OP4FiniteFields
