module

public import IntegrableSystems.Simplex.TGL2Finite.TwistedTriangular

/-!
# Small solvable families have a common triangular orientation

Let `A x = [[a, b], [c, d]]` be an arbitrary family of two-by-two matrices on a finite carrier
whose upper-left entries are all nonzero (or whose lower-right entries are all nonzero). If the
literal local Lax equation has an output for every input, the first column direction `c / a`
of the first output block is an affine function of the direction of the first input block:

    c(u) / a(u) = (a(z) / a(y)) * (c(x) / a(x)) + b(z) * c(y) / a(y).

So the finite set of directions is carried into itself by translation by `b(y) c(y) / a(y)`
and by `(b(y) c(z) + b(z) c(y)) / a(y)`. When the integers `1, …, |X|` are nonzero in the
field, these translations vanish, and the family is upper triangular or lower triangular.
This covers every finite family in characteristic zero and every family with fewer than `p`
elements in characteristic `p`. Only local existence is used; uniqueness and invertibility
are not. The twisted triangular families show that the tetrahedron equation does not follow.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Finite

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge

variable {K X : Type*} [Field K]

/-- A nonempty finite set of field elements is not carried into itself by a nonzero
translation when the integers `1, …, |S|` are nonzero in the field. -/
theorem translation_eq_zero_of_small (S : Finset K) (hne : S.Nonempty) (θ : K)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ S.card → (n : K) ≠ 0) (hS : ∀ s ∈ S, s + θ ∈ S) :
    θ = 0 := by
  by_contra hθ
  obtain ⟨s₀, hs₀⟩ := hne
  have hmem : ∀ n : ℕ, s₀ + n * θ ∈ S := by
    intro n
    induction n with
    | zero => simpa using hs₀
    | succ n ih =>
      have h := hS _ ih
      have he : s₀ + ((n + 1 : ℕ) : K) * θ = s₀ + n * θ + θ := by push_cast; ring
      rw [he]
      exact h
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (f := fun n : ℕ ↦ s₀ + n * θ) (by simp)
    (fun n _ ↦ hmem n)
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm hf.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  have h1 : ((y : K) - x) * θ = 0 := by
    have hf' : s₀ + (x : K) * θ = s₀ + (y : K) * θ := hf
    linear_combination -hf'
  have h2 : ((y - x : ℕ) : K) = 0 := by
    rw [Nat.cast_sub hlt.le]
    exact (mul_eq_zero.mp h1).resolve_right hθ
  exact hchar (y - x) (by omega) (by omega) h2

/-- The upper-left entry of the literal local equation, for arbitrary blocks. -/
theorem local_entry_zero_zero (A : X → Matrix (Fin 2) (Fin 2) K) (q q' : Triple X)
    (h : LocalEquation A q q') :
    A q'.1 0 0 * A q'.2.1 0 0 = A q.2.1 0 0 * A q.1 0 0 := by
  have he := congrArg (fun M ↦ M 0 0) h
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at he
  linear_combination he

/-- The middle-left entry of the literal local equation, for arbitrary blocks. -/
theorem local_entry_one_zero (A : X → Matrix (Fin 2) (Fin 2) K) (q q' : Triple X)
    (h : LocalEquation A q q') :
    A q'.1 1 0 * A q'.2.1 0 0 =
      A q.2.2 0 0 * A q.1 1 0 + A q.2.2 0 1 * A q.2.1 1 0 * A q.1 0 0 := by
  have he := congrArg (fun M ↦ M 1 0) h
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at he
  linear_combination he

/-- The lower-right entry of the literal local equation, for arbitrary blocks. -/
theorem local_entry_two_two (A : X → Matrix (Fin 2) (Fin 2) K) (q q' : Triple X)
    (h : LocalEquation A q q') :
    A q'.2.1 1 1 * A q'.2.2 1 1 = A q.2.2 1 1 * A q.2.1 1 1 := by
  have he := congrArg (fun M ↦ M 2 2) h
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at he
  linear_combination he

/-- The lower-middle entry of the literal local equation, for arbitrary blocks. -/
theorem local_entry_two_one (A : X → Matrix (Fin 2) (Fin 2) K) (q q' : Triple X)
    (h : LocalEquation A q q') :
    A q'.2.1 1 1 * A q'.2.2 1 0 =
      A q.2.2 1 0 * A q.1 1 1 + A q.2.2 1 1 * A q.2.1 1 0 * A q.1 0 1 := by
  have he := congrArg (fun M ↦ M 2 1) h
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at he
  linear_combination he

/-- The first column direction of the first output block is an affine function of the first
column direction of the first input block. -/
theorem column_direction (A : X → Matrix (Fin 2) (Fin 2) K) (ha : ∀ x, A x 0 0 ≠ 0)
    (q q' : Triple X) (h : LocalEquation A q q') :
    A q'.1 1 0 / A q'.1 0 0 =
      A q.2.2 0 0 / A q.2.1 0 0 * (A q.1 1 0 / A q.1 0 0) +
        A q.2.2 0 1 * A q.2.1 1 0 / A q.2.1 0 0 := by
  have h0 := local_entry_zero_zero A q q' h
  have h1 := local_entry_one_zero A q q' h
  have n1 := ha q'.1
  have n2 := ha q.1
  have n3 := ha q.2.1
  field_simp
  linear_combination (-(A q'.1 1 0)) * h0 + A q'.1 0 0 * h1

/-- The second row direction of the last output block is an affine function of the second row
direction of the last input block. -/
theorem row_direction (A : X → Matrix (Fin 2) (Fin 2) K) (hd : ∀ x, A x 1 1 ≠ 0)
    (q q' : Triple X) (h : LocalEquation A q q') :
    A q'.2.2 1 0 / A q'.2.2 1 1 =
      A q.1 1 1 / A q.2.1 1 1 * (A q.2.2 1 0 / A q.2.2 1 1) +
        A q.1 0 1 * A q.2.1 1 0 / A q.2.1 1 1 := by
  have h0 := local_entry_two_two A q q' h
  have h1 := local_entry_two_one A q q' h
  have n1 := hd q'.2.2
  have n2 := hd q.2.2
  have n3 := hd q.2.1
  field_simp
  linear_combination (-(A q'.2.2 1 0)) * h0 + A q'.2.2 1 1 * h1

/-- The abstract translation argument. A direction function on a finite carrier whose values
are closed under every affine step `κ ↦ (e z / e y) κ + b z * c y / e y` forces `b = 0` or
`c = 0`, when the integers `1, …, |X|` are nonzero in the field. -/
theorem orientation_of_affine_steps [Finite X] (κ e b c : X → K) (he : ∀ x, e x ≠ 0)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Nat.card X → (n : K) ≠ 0)
    (hstep : ∀ y z s : X, ∃ s' : X, κ s' = e z / e y * κ s + b z * c y / e y) :
    (∀ x, b x = 0) ∨ (∀ x, c x = 0) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Or.inl (fun x ↦ (hX.false x).elim)
  have := Fintype.ofFinite X
  let S : Finset K := Finset.univ.image κ
  have hSne : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  have hScard : S.card ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le
  have hchar' : ∀ n : ℕ, 0 < n → n ≤ S.card → (n : K) ≠ 0 :=
    fun n h0 hn ↦ hchar n h0 (hn.trans hScard)
  have hpoint : ∀ y, b y * c y = 0 := by
    intro y
    have ht : b y * c y / e y = 0 := by
      apply translation_eq_zero_of_small S hSne _ hchar'
      intro s hs
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x', hx'⟩ := hstep y y x
      refine Finset.mem_image.mpr ⟨x', Finset.mem_univ _, ?_⟩
      rw [hx', div_self (he y), one_mul]
    exact (div_eq_zero_iff.mp ht).resolve_right (he y)
  have hcross : ∀ y z, b y * c z + b z * c y = 0 := by
    intro y z
    have ht : (b y * c z + b z * c y) / e y = 0 := by
      apply translation_eq_zero_of_small S hSne _ hchar'
      intro s hs
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x', hx'⟩ := hstep z y x
      obtain ⟨x'', hx''⟩ := hstep y z x'
      refine Finset.mem_image.mpr ⟨x'', Finset.mem_univ _, ?_⟩
      rw [hx'', hx']
      have n1 := he y
      have n2 := he z
      field_simp
      ring
    exact (div_eq_zero_iff.mp ht).resolve_right (he y)
  by_cases hb : ∀ x, b x = 0
  · exact Or.inl hb
  · push Not at hb
    obtain ⟨y, hy⟩ := hb
    refine Or.inr (fun z ↦ ?_)
    have hcy : c y = 0 := (mul_eq_zero.mp (hpoint y)).resolve_left hy
    have hz := hcross y z
    rw [hcy, mul_zero, add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hy

/-- A locally solvable family on a finite carrier, with all upper-left entries nonzero or all
lower-right entries nonzero, is upper triangular or lower triangular whenever the integers
`1, …, |X|` are nonzero in the field. Only existence of local outputs is assumed. -/
theorem common_orientation_of_small [Finite X] (A : X → Matrix (Fin 2) (Fin 2) K)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Nat.card X → (n : K) ≠ 0)
    (hdiag : (∀ x, A x 0 0 ≠ 0) ∨ (∀ x, A x 1 1 ≠ 0))
    (hex : ∀ q : Triple X, ∃ q', LocalEquation A q q') :
    (∀ x, A x 0 1 = 0) ∨ (∀ x, A x 1 0 = 0) := by
  rcases hdiag with ha | hd
  · refine orientation_of_affine_steps (fun x ↦ A x 1 0 / A x 0 0) (fun x ↦ A x 0 0)
      (fun x ↦ A x 0 1) (fun x ↦ A x 1 0) ha hchar (fun y z s ↦ ?_)
    obtain ⟨q', hq'⟩ := hex (s, y, z)
    exact ⟨q'.1, column_direction A ha _ _ hq'⟩
  · refine orientation_of_affine_steps (fun x ↦ A x 1 0 / A x 1 1) (fun x ↦ A x 1 1)
      (fun x ↦ A x 0 1) (fun x ↦ A x 1 0) hd hchar (fun y z s ↦ ?_)
    obtain ⟨q', hq'⟩ := hex (z, y, s)
    exact ⟨q'.2.2, row_direction A hd _ _ hq'⟩

/-- Every locally solvable finite family in characteristic zero with nonzero upper-left
entries, or with nonzero lower-right entries, has a common triangular orientation. -/
theorem common_orientation_of_charZero [CharZero K] [Finite X]
    (A : X → Matrix (Fin 2) (Fin 2) K)
    (hdiag : (∀ x, A x 0 0 ≠ 0) ∨ (∀ x, A x 1 1 ≠ 0))
    (hex : ∀ q : Triple X, ∃ q', LocalEquation A q q') :
    (∀ x, A x 0 1 = 0) ∨ (∀ x, A x 1 0 = 0) :=
  common_orientation_of_small A (fun _ h0 _ ↦ Nat.cast_ne_zero.mpr h0.ne') hdiag hex

/-- In characteristic `p`, every locally solvable family with fewer than `p` elements and
nonzero upper-left entries, or nonzero lower-right entries, has a common triangular
orientation. -/
theorem common_orientation_of_card_lt_char (p : ℕ) [CharP K p] [Finite X]
    (hp : Nat.card X < p) (A : X → Matrix (Fin 2) (Fin 2) K)
    (hdiag : (∀ x, A x 0 0 ≠ 0) ∨ (∀ x, A x 1 1 ≠ 0))
    (hex : ∀ q : Triple X, ∃ q', LocalEquation A q q') :
    (∀ x, A x 0 1 = 0) ∨ (∀ x, A x 1 0 = 0) := by
  refine common_orientation_of_small A (fun n h0 hn h ↦ ?_) hdiag hex
  have hdvd := (CharP.cast_eq_zero_iff K p n).mp h
  have hle := Nat.le_of_dvd h0 hdvd
  omega

end IntegrableSystems.Simplex.TGL2Finite
