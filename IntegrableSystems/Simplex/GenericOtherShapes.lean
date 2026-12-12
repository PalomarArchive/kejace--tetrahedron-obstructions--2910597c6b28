module

public import IntegrableSystems.Simplex.CoordinatewiseGenericShapeA

/-!
# Translation by one: arbitrary shared 3×3 rational generators

Follow-up to `CoordinatewiseGenericShapeA.lean`. The map is again
`S(x, y, z, t) = (x + 1, y + 1, z + 1, t + 1)` and the equation is the literal local equation
`L₁₂₃(x+1) L₁₄₅(y+1) L₂₄₆(z+1) L₃₅₆(t+1) = L₃₅₆(t) L₂₄₆(z) L₁₄₅(y) L₁₂₃(x)` of
`LocalTetrahedron3x3.LocalEquation`, but the shared generator `L` is now an arbitrary 3×3 matrix
of rational functions of one label, with no restriction on its support. `Realizes L ξ` is the
matrix equation at an input `ξ = (x, y, z, t)`; at an input with algebraically independent
coordinates it is the identity in `k(x, y, z, t)` (`realizes_iff_coord`).

Main results, over every field, with no invertibility or uniqueness assumption:

* `period_one_of_realizes`, `map_shift_one_of_realizes`: `L(T + 1) = L(T)` in `Mat₃(k(T))`;
  hence also `L(T + 2) = L(T)` (`map_shift_two_of_realizes`).
* `adjoin_ne_top_of_realizes`, `not_exists_birational_generator`: the nine entries do not
  generate `k(T)`.
* `eq_C_of_realizes`: in characteristic zero every entry is constant.
* `period_one_of_realizesB`, `period_one_of_realizesC`, `period_one_of_realizesD`,
  `not_exists_birational_shapeBCD`, `eq_C_of_realizesBCD`: the same for shared families of the
  shapes B, C and D of `LocalTetrahedron3x3`; `realizesAt_iff_realizes` recovers shape A.
* `period_one_of_realizesOpp`: the same when the two products of the local equation are
  exchanged (the opposite orientation).
* `nilFamily_blockLocalEquation`, `nilFamily_injective`: with 2×2 blocks in place of the six
  coordinates, the polynomial family whose only nonzero block is `[[0, T], [0, 0]]` in the
  upper-left corner is injective and satisfies the local equation for all inputs and all
  outputs, because both products vanish. So for larger blocks local existence and faithfulness
  hold for every map, the translation included, and an obstruction needs a nondegeneracy
  hypothesis.

Proof of period one. Only nine of the thirty-six entries of the 6×6 equation are used
(`NineEntries`, `nineEntries_of_eq`). The entries `(1,1)`, `(4,4)`, `(6,6)` are
`l₁₁(x+1) l₁₁(y+1) = l₁₁(y) l₁₁(x)`, `l₂₂(y+1) l₂₂(z+1) = l₂₂(z) l₂₂(y)`,
`l₃₃(z+1) l₃₃(t+1) = l₃₃(t) l₃₃(z)`, so each diagonal entry is fixed by `T ↦ T + 1` up to sign
(`diag_shift_one`), hence fixed (`shift_one_eq_of_eq_or_neg`). In each of the entries `(4,1)`,
`(1,4)`, `(6,4)`, `(4,6)` one input coordinate occurs only in a diagonal entry and in one
off-diagonal entry `l₂₁`, `l₁₂`, `l₃₂`, `l₂₃`; translating that coordinate by a period `s` of the
diagonal and subtracting gives the period `s` for the off-diagonal entry. The entries `(6,1)`
and `(1,6)` then give it for `l₃₁` and `l₁₃` (`shift_fixed_of_diag`). As in the shape-A file,
the identity is used only at inputs with algebraically independent coordinates
(`nine_shifted`).

Scope. One shared 3×3 generator with rational dependence on one label, the prescribed
embeddings of `LocalTetrahedron3x3` and their opposite orientation. Other embeddings,
non-shared and non-rational families, and nondegenerate generators with larger blocks are not
covered. The pointwise bridge is in `GenericOtherShapesPointwise.lean`, the selected D map in
`GenericOtherShapesSelectedD.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GenericOtherShapes

open IntegrableSystems.Simplex.TrackT
open LocalTetrahedron3x3
open CoordinatewiseGenericShapeA

section Entries

variable {R : Type*} [CommRing R]

/-- Nine of the thirty-six entries of the matrix equation
`emb123 U * emb145 V * emb246 W * emb356 S = emb356 T * emb246 Z * emb145 Y * emb123 X`:
the entries `(1,1)`, `(4,4)`, `(6,6)`, `(4,1)`, `(1,4)`, `(6,4)`, `(4,6)`, `(6,1)`, `(1,6)` of
the 6×6 matrices, in this order. -/
structure NineEntries (X Y Z T U V W S : Matrix (Fin 3) (Fin 3) R) : Prop where
  e11 : U 0 0 * V 0 0 = Y 0 0 * X 0 0
  e44 : V 1 1 * W 1 1 = Z 1 1 * Y 1 1
  e66 : W 2 2 * S 2 2 = T 2 2 * Z 2 2
  e41 : V 1 0 = Z 1 0 * X 1 0 + Z 1 1 * Y 1 0 * X 0 0
  e14 : U 0 1 * W 0 1 + U 0 0 * V 0 1 * W 1 1 = Y 0 1
  e64 : W 2 1 = T 2 2 * Z 2 1 * Y 1 1 + T 2 1 * Y 2 1
  e46 : V 1 1 * W 1 2 * S 2 2 + V 1 2 * S 1 2 = Z 1 2
  e61 : 0 = T 2 2 * Z 2 0 * X 1 0 + T 2 0 * X 2 0 + T 2 2 * Z 2 1 * Y 1 0 * X 0 0 +
    T 2 1 * Y 2 0 * X 0 0
  e16 : U 0 1 * W 0 2 * S 2 2 + U 0 2 * S 0 2 + U 0 0 * V 0 1 * W 1 2 * S 2 2 +
    U 0 0 * V 0 2 * S 1 2 = 0

set_option maxHeartbeats 1000000 in
/-- The nine entries, for arbitrary 3×3 blocks over a commutative ring. -/
theorem nineEntries_of_eq {X Y Z T U V W S : Matrix (Fin 3) (Fin 3) R}
    (h : emb123 U * emb145 V * emb246 W * emb356 S =
      emb356 T * emb246 Z * emb145 Y * emb123 X) : NineEntries X Y Z T U V W S := by
  have e := fun i j ↦ congrFun (congrFun h i) j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := e 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 3 3
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 5 5
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 3 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 0 3
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 5 3
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 3 5
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 5 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1
  · have h1 := e 0 5
    simp [Matrix.mul_apply, Fin.sum_univ_succ, emb123, emb145, emb246, emb356] at h1
    linear_combination h1

variable {R' : Type*} [CommRing R']

theorem emb123_map (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R) :
    emb123 (M.map φ) = (emb123 M).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb123]

theorem emb145_map (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R) :
    emb145 (M.map φ) = (emb145 M).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb145]

theorem emb246_map (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R) :
    emb246 (M.map φ) = (emb246 M).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb246]

theorem emb356_map (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R) :
    emb356 (M.map φ) = (emb356 M).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb356]

/-- The matrix equation is preserved and reflected by injective ring maps. -/
theorem embEq_map_iff (φ : R →+* R') (hφ : Function.Injective φ)
    (X Y Z T U V W S : Matrix (Fin 3) (Fin 3) R) :
    emb123 (U.map φ) * emb145 (V.map φ) * emb246 (W.map φ) * emb356 (S.map φ) =
        emb356 (T.map φ) * emb246 (Z.map φ) * emb145 (Y.map φ) * emb123 (X.map φ) ↔
      emb123 U * emb145 V * emb246 W * emb356 S =
        emb356 T * emb246 Z * emb145 Y * emb123 X := by
  simp only [emb123_map, emb145_map, emb246_map, emb356_map, ← Matrix.map_mul]
  exact (Matrix.map_injective hφ).eq_iff

end Entries

section Translation

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem ev_zero (g : Ω) : ev k g (0 : RatFunc k) = 0 := by
  unfold ev
  split_ifs <;> simp

/-- The shared generator with the rational entries `L`, at a label. -/
noncomputable def genM (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (g : Ω) :
    Matrix (Fin 3) (Fin 3) Ω :=
  fun a b ↦ ev k g (L a b)

/-- The local tetrahedron equation of the translation map for the generator `L`, at the input
`ξ = (x, y, z, t)`. At an input with algebraically independent coordinates this is the
identity of rational functions in the four input coordinates. -/
def Realizes (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (ξ : Fin 4 → Ω) : Prop :=
  LocalEquation (genM L) (ξ 0) (ξ 1) (ξ 2) (ξ 3) (ξ 0 + 1) (ξ 1 + 1) (ξ 2 + 1) (ξ 3 + 1)

theorem genM_map {Ω' : Type*} [Field Ω'] [Algebra k Ω'] (θ : Ω →ₐ[k] Ω')
    (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (g : Ω) :
    genM L (θ g) = (genM L g).map (θ : Ω →+* Ω') := by
  ext a b
  exact ev_map θ g (L a b)

/-- The local equation holds at an input if and only if it holds at its image under an algebra
map of fields. -/
theorem realizes_map_iff {Ω' : Type*} [Field Ω'] [Algebra k Ω'] (θ : Ω →ₐ[k] Ω')
    (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (ξ : Fin 4 → Ω) :
    Realizes L (fun j ↦ θ (ξ j)) ↔ Realizes L ξ := by
  have e1 : ∀ g, θ g + 1 = θ (g + 1) := fun g ↦ by rw [map_add, map_one]
  unfold Realizes LocalEquation
  simp only [e1, genM_map]
  exact embEq_map_iff (θ : Ω →+* Ω') θ.toRingHom.injective _ _ _ _ _ _ _ _

/-- The local equation at an input with algebraically independent coordinates is the identity
of rational functions in `k(x, y, z, t)`. -/
theorem realizes_iff_coord {ξ : Fin 4 → Ω} (hξ : AlgebraicIndependent k ξ)
    (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) : Realizes L ξ ↔ Realizes L (coord k) := by
  have e : (fun j ↦ inputSubst ξ hξ (coord k j)) = ξ := funext (inputSubst_coord ξ hξ)
  rw [← realizes_map_iff (inputSubst ξ hξ) L (coord k), e]

theorem realizes_nine {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} {ξ : Fin 4 → Ω}
    (h : Realizes L ξ) :
    NineEntries (genM L (ξ 0)) (genM L (ξ 1)) (genM L (ξ 2)) (genM L (ξ 3))
      (genM L (ξ 0 + 1)) (genM L (ξ 1 + 1)) (genM L (ξ 2 + 1)) (genM L (ξ 3 + 1)) :=
  nineEntries_of_eq h

variable {ξ : Fin 4 → Ω}

/-- The entries of the generator, translated by `c`, at the `j`-th coordinate of a generic
input: `shiftedM hξ L j c a b` is `L a b (ξⱼ + c)`. -/
noncomputable def shiftedM (hξ : AlgebraicIndependent k ξ)
    (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (j : Fin 4) (c : k) : Matrix (Fin 3) (Fin 3) Ω :=
  fun a b ↦ subst (ξ j) (hξ.transcendental j) (shift c (L a b))

theorem genM_add (hξ : AlgebraicIndependent k ξ) (L : Matrix (Fin 3) (Fin 3) (RatFunc k))
    (j : Fin 4) (c : k) : genM L (ξ j + algebraMap k Ω c) = shiftedM hξ L j c := by
  ext a b
  exact ev_add (hξ.transcendental j) c (L a b)

theorem genM_add_one (hξ : AlgebraicIndependent k ξ) (L : Matrix (Fin 3) (Fin 3) (RatFunc k))
    (j : Fin 4) (c : k) : genM L (ξ j + algebraMap k Ω c + 1) = shiftedM hξ L j (c + 1) := by
  rw [← genM_add, map_add, map_one, add_assoc]

theorem shiftedM_ne_zero (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} {a b : Fin 3} (hL : L a b ≠ 0) (j : Fin 4)
    (c : k) : shiftedM hξ L j c a b ≠ 0 :=
  (map_ne_zero _).mpr ((map_ne_zero _).mpr hL)

theorem shiftedM_eq_iff (hξ : AlgebraicIndependent k ξ)
    (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (j : Fin 4) (c : k) (a b : Fin 3) :
    shiftedM hξ L j c a b = shiftedM hξ L j 0 a b ↔ shift c (L a b) = L a b := by
  simp only [shiftedM, shift_zero, AlgHom.id_apply]
  exact (subst_injective _ _).eq_iff

/-- **Substitution of generic inputs.** If the local equation holds at one generic input, the
nine entries hold at every input obtained from it by permuting its coordinates and adding
constants. Every label of such an input is transcendental. -/
theorem nine_shifted_aux (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) (π : Fin 4 → Fin 4)
    (hπ : Function.Injective π) (c : Fin 4 → k) :
    NineEntries (shiftedM hξ L (π 0) (c 0)) (shiftedM hξ L (π 1) (c 1))
      (shiftedM hξ L (π 2) (c 2)) (shiftedM hξ L (π 3) (c 3))
      (shiftedM hξ L (π 0) (c 0 + 1)) (shiftedM hξ L (π 1) (c 1 + 1))
      (shiftedM hξ L (π 2) (c 2 + 1)) (shiftedM hξ L (π 3) (c 3 + 1)) := by
  have hq : AlgebraicIndependent k fun j ↦ ξ (π j) + algebraMap k Ω (c j) :=
    algebraicIndependent_add_algebraMap (hξ.comp π hπ) c
  have h' := realizes_nine ((realizes_iff_coord hq L).mpr ((realizes_iff_coord hξ L).mp h))
  simpa only [genM_add hξ, genM_add_one hξ] using h'

/-- `nine_shifted_aux` with the permutation and the constants written out. -/
theorem nine_shifted (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) (i₀ i₁ i₂ i₃ : Fin 4)
    (hπ : Function.Injective ![i₀, i₁, i₂, i₃]) (c₀ c₁ c₂ c₃ : k) :
    NineEntries (shiftedM hξ L i₀ c₀) (shiftedM hξ L i₁ c₁) (shiftedM hξ L i₂ c₂)
      (shiftedM hξ L i₃ c₃) (shiftedM hξ L i₀ (c₀ + 1)) (shiftedM hξ L i₁ (c₁ + 1))
      (shiftedM hξ L i₂ (c₂ + 1)) (shiftedM hξ L i₃ (c₃ + 1)) :=
  nine_shifted_aux hξ h ![i₀, i₁, i₂, i₃] hπ ![c₀, c₁, c₂, c₃]

/-- `nine_shifted` for a permutation of the coordinates of the generic input. -/
theorem nine_perm (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) (i₀ i₁ i₂ i₃ : Fin 4)
    (hπ : Function.Injective ![i₀, i₁, i₂, i₃]) :
    NineEntries (shiftedM hξ L i₀ 0) (shiftedM hξ L i₁ 0) (shiftedM hξ L i₂ 0)
      (shiftedM hξ L i₃ 0) (shiftedM hξ L i₀ 1) (shiftedM hξ L i₁ 1) (shiftedM hξ L i₂ 1)
      (shiftedM hξ L i₃ 1) := by
  simpa only [zero_add] using nine_shifted hξ h i₀ i₁ i₂ i₃ hπ 0 0 0 0

/-- An entry whose translate by one preserves the pairwise products at three independent labels
is fixed by that translation up to sign. -/
theorem shift_one_eq_or_neg_of_pairs (hξ : AlgebraicIndependent k ξ)
    (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (a b : Fin 3)
    (h10 : shiftedM hξ L 1 1 a b * shiftedM hξ L 0 1 a b =
      shiftedM hξ L 0 0 a b * shiftedM hξ L 1 0 a b)
    (h12 : shiftedM hξ L 1 1 a b * shiftedM hξ L 2 1 a b =
      shiftedM hξ L 2 0 a b * shiftedM hξ L 1 0 a b)
    (h02 : shiftedM hξ L 0 1 a b * shiftedM hξ L 2 1 a b =
      shiftedM hξ L 2 0 a b * shiftedM hξ L 0 0 a b) :
    shift 1 (L a b) = L a b ∨ shift 1 (L a b) = -L a b := by
  by_cases hL : L a b = 0
  · left
    rw [hL, map_zero]
  have hsq := mul_self_eq_of_pair_products (h10.trans (mul_comm _ _)) (h12.trans (mul_comm _ _))
    (h02.trans (mul_comm _ _)) (shiftedM_ne_zero hξ hL 1 0) (shiftedM_ne_zero hξ hL 2 0)
  have key : shift 1 (L a b) * shift 1 (L a b) = L a b * L a b := by
    apply subst_injective (ξ 0) (hξ.transcendental 0)
    rw [map_mul, map_mul]
    simpa only [shiftedM, shift_zero, AlgHom.id_apply] using hsq
  exact mul_self_eq_mul_self_iff.mp key

/-- **The diagonal entries.** Translation by one fixes each diagonal entry up to sign. -/
theorem diag_shift_one (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) :
    (shift 1 (L 0 0) = L 0 0 ∨ shift 1 (L 0 0) = -L 0 0) ∧
    (shift 1 (L 1 1) = L 1 1 ∨ shift 1 (L 1 1) = -L 1 1) ∧
    (shift 1 (L 2 2) = L 2 2 ∨ shift 1 (L 2 2) = -L 2 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- entry `(1,1)`: `l₁₁(x+1) l₁₁(y+1) = l₁₁(y) l₁₁(x)`
    exact shift_one_eq_or_neg_of_pairs hξ L 0 0
      (nine_perm hξ h 1 0 2 3 (by decide)).e11 (nine_perm hξ h 1 2 0 3 (by decide)).e11
      (nine_perm hξ h 0 2 1 3 (by decide)).e11
  · -- entry `(4,4)`: `l₂₂(y+1) l₂₂(z+1) = l₂₂(z) l₂₂(y)`
    exact shift_one_eq_or_neg_of_pairs hξ L 1 1
      (nine_perm hξ h 2 1 0 3 (by decide)).e44 (nine_perm hξ h 0 1 2 3 (by decide)).e44
      (nine_perm hξ h 1 0 2 3 (by decide)).e44
  · -- entry `(6,6)`: `l₃₃(z+1) l₃₃(t+1) = l₃₃(t) l₃₃(z)`
    exact shift_one_eq_or_neg_of_pairs hξ L 2 2
      (nine_perm hξ h 2 3 1 0 (by decide)).e66 (nine_perm hξ h 0 3 1 2 (by decide)).e66
      (nine_perm hξ h 1 3 0 2 (by decide)).e66

/-- **The off-diagonal entries.** Every translation fixing the three diagonal entries fixes all
nine entries. -/
theorem shift_fixed_of_diag (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) {s : k}
    (h00 : shift s (L 0 0) = L 0 0) (h11 : shift s (L 1 1) = L 1 1)
    (h22 : shift s (L 2 2) = L 2 2) (a b : Fin 3) : shift s (L a b) = L a b := by
  have A00 := (shiftedM_eq_iff hξ L 0 s 0 0).mpr h00
  have A11 := (shiftedM_eq_iff hξ L 0 s 1 1).mpr h11
  have A22 := (shiftedM_eq_iff hξ L 0 s 2 2).mpr h22
  -- entry `(4,1)`, at `x = ξ₀ + s` and at `x = ξ₀`
  have h10 : shift s (L 1 0) = L 1 0 := by
    by_cases hL : L 1 0 = 0
    · rw [hL, map_zero]
    have E1 := (nine_shifted hξ h 0 1 2 3 (by decide) s 0 0 0).e41
    have E2 := (nine_shifted hξ h 0 1 2 3 (by decide) 0 0 0 0).e41
    refine (shiftedM_eq_iff hξ L 0 s 1 0).mp (mul_left_cancel₀ (shiftedM_ne_zero hξ hL 2 0) ?_)
    linear_combination E2 - E1 - (shiftedM hξ L 2 0 1 1 * shiftedM hξ L 1 0 1 0) * A00
  -- entry `(1,4)`, at `x = ξ₀ + s - 1` and at `x = ξ₀ - 1`
  have h01 : shift s (L 0 1) = L 0 1 := by
    by_cases hL : L 0 1 = 0
    · rw [hL, map_zero]
    have E1 := (nine_shifted hξ h 0 1 2 3 (by decide) (s - 1) 0 0 0).e14
    have E2 := (nine_shifted hξ h 0 1 2 3 (by decide) (-1) 0 0 0).e14
    rw [sub_add_cancel] at E1
    rw [neg_add_cancel] at E2
    refine (shiftedM_eq_iff hξ L 0 s 0 1).mp
      (mul_right_cancel₀ (shiftedM_ne_zero hξ hL 2 (0 + 1)) ?_)
    linear_combination E1 - E2 -
      (shiftedM hξ L 1 (0 + 1) 0 1 * shiftedM hξ L 2 (0 + 1) 1 1) * A00
  -- entry `(6,4)`, at `t = ξ₀ + s` and at `t = ξ₀`
  have h21 : shift s (L 2 1) = L 2 1 := by
    by_cases hL : L 2 1 = 0
    · rw [hL, map_zero]
    have E1 := (nine_shifted hξ h 1 2 3 0 (by decide) 0 0 0 s).e64
    have E2 := (nine_shifted hξ h 1 2 3 0 (by decide) 0 0 0 0).e64
    refine (shiftedM_eq_iff hξ L 0 s 2 1).mp (mul_right_cancel₀ (shiftedM_ne_zero hξ hL 2 0) ?_)
    linear_combination E2 - E1 - (shiftedM hξ L 3 0 2 1 * shiftedM hξ L 2 0 1 1) * A22
  -- entry `(4,6)`, at `y = ξ₀ + s - 1` and at `y = ξ₀ - 1`
  have h12 : shift s (L 1 2) = L 1 2 := by
    by_cases hL : L 1 2 = 0
    · rw [hL, map_zero]
    have E1 := (nine_shifted hξ h 1 0 2 3 (by decide) 0 (s - 1) 0 0).e46
    have E2 := (nine_shifted hξ h 1 0 2 3 (by decide) 0 (-1) 0 0).e46
    rw [sub_add_cancel] at E1
    rw [neg_add_cancel] at E2
    refine (shiftedM_eq_iff hξ L 0 s 1 2).mp
      (mul_right_cancel₀ (shiftedM_ne_zero hξ hL 3 (0 + 1)) ?_)
    linear_combination E1 - E2 -
      (shiftedM hξ L 2 (0 + 1) 1 2 * shiftedM hξ L 3 (0 + 1) 2 2) * A11
  have A10 := (shiftedM_eq_iff hξ L 0 s 1 0).mpr h10
  have A01 := (shiftedM_eq_iff hξ L 0 s 0 1).mpr h01
  -- entry `(6,1)`, at `x = ξ₀ + s` and at `x = ξ₀`
  have h20 : shift s (L 2 0) = L 2 0 := by
    by_cases hL : L 2 0 = 0
    · rw [hL, map_zero]
    have E1 := (nine_shifted hξ h 0 1 2 3 (by decide) s 0 0 0).e61
    have E2 := (nine_shifted hξ h 0 1 2 3 (by decide) 0 0 0 0).e61
    refine (shiftedM_eq_iff hξ L 0 s 2 0).mp (mul_left_cancel₀ (shiftedM_ne_zero hξ hL 3 0) ?_)
    linear_combination E2 - E1 - (shiftedM hξ L 3 0 2 2 * shiftedM hξ L 2 0 2 0) * A10 -
      (shiftedM hξ L 3 0 2 2 * shiftedM hξ L 2 0 2 1 * shiftedM hξ L 1 0 1 0 +
        shiftedM hξ L 3 0 2 1 * shiftedM hξ L 1 0 2 0) * A00
  -- entry `(1,6)`, at `x = ξ₀ + s - 1` and at `x = ξ₀ - 1`
  have h02 : shift s (L 0 2) = L 0 2 := by
    by_cases hL : L 0 2 = 0
    · rw [hL, map_zero]
    have E1 := (nine_shifted hξ h 0 1 2 3 (by decide) (s - 1) 0 0 0).e16
    have E2 := (nine_shifted hξ h 0 1 2 3 (by decide) (-1) 0 0 0).e16
    rw [sub_add_cancel] at E1
    rw [neg_add_cancel] at E2
    refine (shiftedM_eq_iff hξ L 0 s 0 2).mp
      (mul_right_cancel₀ (shiftedM_ne_zero hξ hL 3 (0 + 1)) ?_)
    linear_combination E1 - E2 -
      (shiftedM hξ L 2 (0 + 1) 0 2 * shiftedM hξ L 3 (0 + 1) 2 2) * A01 -
      (shiftedM hξ L 1 (0 + 1) 0 1 * shiftedM hξ L 2 (0 + 1) 1 2 *
          shiftedM hξ L 3 (0 + 1) 2 2 +
        shiftedM hξ L 1 (0 + 1) 0 2 * shiftedM hξ L 3 (0 + 1) 1 2) * A00
  fin_cases a <;> fin_cases b
  exacts [h00, h01, h02, h10, h11, h12, h20, h21, h22]

omit [Field Ω] [Algebra k Ω] in
/-- A rational function fixed up to sign by `T ↦ T + 1` is fixed by it, over every field. In
characteristic zero it is constant, in characteristic two the sign is `+`, and in odd
characteristic `p` the translation by one is the `(p + 1) / 2`-th power of the translation by
two. -/
theorem shift_one_eq_of_eq_or_neg {F : RatFunc k} (h : shift 1 F = F ∨ shift 1 F = -F) :
    shift 1 F = F := by
  rcases h with h | h
  · exact h
  have h2F : shift 2 F = F := by
    rw [← one_add_one_eq_two, ← shift_shift, h, map_neg, h, neg_neg]
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨a, ha⟩ := eq_C_of_shift_eq two_ne_zero h2F
    rw [ha, ← RatFunc.algebraMap_eq_C, AlgHom.commutes]
  by_cases h2 : (2 : k) = 0
  · have h2' : (2 : RatFunc k) = 0 := by
      have h3 := congrArg (algebraMap k (RatFunc k)) h2
      rwa [map_ofNat, map_zero] at h3
    rw [h, neg_eq_iff_add_eq_zero, ← two_mul, h2', zero_mul]
  have hn : ∀ n : ℕ, shift ((n : k) * 2) F = F := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ((n + 1 : ℕ) : k) * 2 = 2 + (n : k) * 2 := by push_cast; ring
      rw [e, ← shift_shift, ih, h2F]
  have hodd : p % 2 = 1 := by
    by_contra hcon
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero (show p % 2 = 0 by omega)
    have h0 : ((2 * m : ℕ) : k) = 0 := CharP.cast_eq_zero k (2 * m)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h0
    have hm : (m : k) = 0 := (mul_eq_zero.mp h0).resolve_left h2
    have hle := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k (2 * m) m).mp hm)
    omega
  have hone : (((p + 1) / 2 : ℕ) : k) * 2 = 1 := by
    have e : (p + 1) / 2 * 2 = p + 1 := by omega
    have h3 : (((p + 1) / 2 * 2 : ℕ) : k) = ((p + 1 : ℕ) : k) := by rw [e]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, CharP.cast_eq_zero k p, zero_add,
      Nat.cast_one] at h3
    exact h3
  rw [← hone]
  exact hn _

/-- **Period one for an arbitrary 3×3 generator.** If nine rational functions of one label,
arranged in a 3×3 matrix with no restriction on its support, satisfy the local equation of the
translation map at a generic input, each of them is invariant under `T ↦ T + 1`. This holds over
every field; zero entries and singular generators are allowed. -/
theorem period_one_of_realizes (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) (a b : Fin 3) :
    shift 1 (L a b) = L a b := by
  obtain ⟨h0, h1, h2⟩ := diag_shift_one hξ h
  exact shift_fixed_of_diag hξ h (shift_one_eq_of_eq_or_neg h0) (shift_one_eq_of_eq_or_neg h1)
    (shift_one_eq_of_eq_or_neg h2) a b

/-- **`L(T + 1) = L(T)` in `Mat₃(k(T))`**, for an arbitrary shared 3×3 generator. -/
theorem map_shift_one_of_realizes (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) : L.map (shift 1) = L := by
  ext a b
  exact period_one_of_realizes hξ h a b

/-- **`L(T + 2) = L(T)` in `Mat₃(k(T))`**, for an arbitrary shared 3×3 generator. -/
theorem map_shift_two_of_realizes (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) : L.map (shift 2) = L := by
  ext a b
  have h1 := period_one_of_realizes hξ h a b
  rw [Matrix.map_apply, ← one_add_one_eq_two, ← shift_shift, h1, h1]

omit [Field Ω] [Algebra k Ω] in
/-- A family of rational functions of period one does not generate `k(T)`. -/
theorem adjoin_ne_top_of_period_one {ι : Type*} {f : ι → RatFunc k}
    (h : ∀ i, shift 1 (f i) = f i) : IntermediateField.adjoin k (Set.range f) ≠ ⊤ :=
  adjoin_ne_top_of_shift_fixed one_ne_zero (by
    rintro _ ⟨i, rfl⟩
    exact h i)

/-- **Not birational.** Over every field, the nine entries of a 3×3 generator satisfying the
local equation of the translation map at a generic input do not generate `k(T)`. -/
theorem adjoin_ne_top_of_realizes (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) :
    IntermediateField.adjoin k (Set.range fun p : Fin 3 × Fin 3 ↦ L p.1 p.2) ≠ ⊤ :=
  adjoin_ne_top_of_period_one fun p ↦ period_one_of_realizes hξ h p.1 p.2

/-- **Constant in characteristic zero.** Over a field of characteristic zero every entry of
such a generator is constant. -/
theorem eq_C_of_realizes [CharZero k] (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : Realizes L ξ) (a b : Fin 3) :
    ∃ c : k, L a b = RatFunc.C c :=
  eq_C_of_shift_eq one_ne_zero (period_one_of_realizes hξ h a b)

/-- **Translation has no birational 3×3 generator.** Over any field `k` there is no 3×3 matrix
of rational functions of one label `T`, of any support, which satisfies the local equation of
`S(x, y, z, t) = (x + 1, y + 1, z + 1, t + 1)` as an identity of rational functions in
`k(x, y, z, t)` and whose entries generate `k(T)`. -/
theorem not_exists_birational_generator (k : Type*) [Field k] :
    ¬ ∃ L : Matrix (Fin 3) (Fin 3) (RatFunc k), Realizes L (coord k) ∧
      IntermediateField.adjoin k (Set.range fun p : Fin 3 × Fin 3 ↦ L p.1 p.2) = ⊤ := by
  rintro ⟨L, h, htop⟩
  exact adjoin_ne_top_of_realizes (algebraicIndependent_coord k) h htop

end Translation

section Shapes

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {ξ : Fin 4 → Ω}

theorem genM_shapeA (f : Fin 5 → RatFunc k) (g : Ω) :
    genM (shapeA f) g = shapeA fun i ↦ ev k g (f i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [genM, shapeA, ev_zero]

theorem genM_shapeB (f : Fin 5 → RatFunc k) (g : Ω) :
    genM (shapeB f) g = shapeB fun i ↦ ev k g (f i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [genM, shapeB, ev_zero]

theorem genM_shapeC (f : Fin 4 → RatFunc k) (g : Ω) :
    genM (shapeC f) g = shapeC fun i ↦ ev k g (f i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [genM, shapeC, ev_zero]

theorem genM_shapeD (f : Fin 3 → RatFunc k) (g : Ω) :
    genM (shapeD f) g = shapeD fun i ↦ ev k g (f i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [genM, shapeD, ev_zero]

/-- The local equation of the translation map for a shared shape-B family `f`, at an input. -/
def RealizesB (f : Fin 5 → RatFunc k) (ξ : Fin 4 → Ω) : Prop :=
  LocalEquation (fun g : Ω ↦ shapeB fun i ↦ ev k g (f i)) (ξ 0) (ξ 1) (ξ 2) (ξ 3)
    (ξ 0 + 1) (ξ 1 + 1) (ξ 2 + 1) (ξ 3 + 1)

/-- The local equation of the translation map for a shared shape-C family `f`, at an input. -/
def RealizesC (f : Fin 4 → RatFunc k) (ξ : Fin 4 → Ω) : Prop :=
  LocalEquation (fun g : Ω ↦ shapeC fun i ↦ ev k g (f i)) (ξ 0) (ξ 1) (ξ 2) (ξ 3)
    (ξ 0 + 1) (ξ 1 + 1) (ξ 2 + 1) (ξ 3 + 1)

/-- The local equation of the translation map for a shared shape-D family `f`, at an input. -/
def RealizesD (f : Fin 3 → RatFunc k) (ξ : Fin 4 → Ω) : Prop :=
  LocalEquation (fun g : Ω ↦ shapeD fun i ↦ ev k g (f i)) (ξ 0) (ξ 1) (ξ 2) (ξ 3)
    (ξ 0 + 1) (ξ 1 + 1) (ξ 2 + 1) (ξ 3 + 1)

theorem realizesAt_iff_realizes (f : Fin 5 → RatFunc k) (ξ : Fin 4 → Ω) :
    RealizesAt f ξ ↔ Realizes (shapeA f) ξ := by
  have e : genM (shapeA f) = fun g : Ω ↦ shapeA fun i ↦ ev k g (f i) :=
    funext (genM_shapeA f)
  rw [Realizes, e]
  rfl

theorem realizesB_iff_realizes (f : Fin 5 → RatFunc k) (ξ : Fin 4 → Ω) :
    RealizesB f ξ ↔ Realizes (shapeB f) ξ := by
  have e : genM (shapeB f) = fun g : Ω ↦ shapeB fun i ↦ ev k g (f i) :=
    funext (genM_shapeB f)
  rw [Realizes, e]
  rfl

theorem realizesC_iff_realizes (f : Fin 4 → RatFunc k) (ξ : Fin 4 → Ω) :
    RealizesC f ξ ↔ Realizes (shapeC f) ξ := by
  have e : genM (shapeC f) = fun g : Ω ↦ shapeC fun i ↦ ev k g (f i) :=
    funext (genM_shapeC f)
  rw [Realizes, e]
  rfl

theorem realizesD_iff_realizes (f : Fin 3 → RatFunc k) (ξ : Fin 4 → Ω) :
    RealizesD f ξ ↔ Realizes (shapeD f) ξ := by
  have e : genM (shapeD f) = fun g : Ω ↦ shapeD fun i ↦ ev k g (f i) :=
    funext (genM_shapeD f)
  rw [Realizes, e]
  rfl

/-- **Shape B.** The entries of a shared rational shape-B family satisfying the local equation
of the translation map at a generic input have period one, over every field. -/
theorem period_one_of_realizesB (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesB f ξ) (i : Fin 5) : shift 1 (f i) = f i := by
  have hp := period_one_of_realizes hξ ((realizesB_iff_realizes f ξ).mp h)
  fin_cases i
  exacts [hp 0 0, hp 0 1, hp 1 0, hp 1 1, hp 1 2]

/-- **Shape C.** The entries of a shared rational shape-C family satisfying the local equation
of the translation map at a generic input have period one, over every field. -/
theorem period_one_of_realizesC (hξ : AlgebraicIndependent k ξ) {f : Fin 4 → RatFunc k}
    (h : RealizesC f ξ) (i : Fin 4) : shift 1 (f i) = f i := by
  have hp := period_one_of_realizes hξ ((realizesC_iff_realizes f ξ).mp h)
  fin_cases i
  exacts [hp 0 1, hp 1 0, hp 1 2, hp 2 1]

/-- **Shape D.** The entries of a shared rational shape-D family satisfying the local equation
of the translation map at a generic input have period one, over every field. -/
theorem period_one_of_realizesD (hξ : AlgebraicIndependent k ξ) {f : Fin 3 → RatFunc k}
    (h : RealizesD f ξ) (i : Fin 3) : shift 1 (f i) = f i := by
  have hp := period_one_of_realizes hξ ((realizesD_iff_realizes f ξ).mp h)
  fin_cases i
  exacts [hp 1 0, hp 2 1, hp 2 2]

/-- **Translation has no birational shape-B, shape-C or shape-D generator**, over any field:
the entries of such a family never generate `k(T)`. -/
theorem not_exists_birational_shapeBCD (k : Type*) [Field k] :
    (¬ ∃ f : Fin 5 → RatFunc k,
      RealizesB f (coord k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤) ∧
    (¬ ∃ f : Fin 4 → RatFunc k,
      RealizesC f (coord k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤) ∧
    ¬ ∃ f : Fin 3 → RatFunc k,
      RealizesD f (coord k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤ := by
  have hξ := algebraicIndependent_coord k
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, h, htop⟩
    exact adjoin_ne_top_of_period_one (period_one_of_realizesB hξ h) htop
  · rintro ⟨f, h, htop⟩
    exact adjoin_ne_top_of_period_one (period_one_of_realizesC hξ h) htop
  · rintro ⟨f, h, htop⟩
    exact adjoin_ne_top_of_period_one (period_one_of_realizesD hξ h) htop

/-- **Constant in characteristic zero**, for shapes B, C and D. -/
theorem eq_C_of_realizesBCD (k : Type*) [Field k] [CharZero k] :
    (∀ f : Fin 5 → RatFunc k, RealizesB f (coord k) → ∀ i, ∃ c : k, f i = RatFunc.C c) ∧
    (∀ f : Fin 4 → RatFunc k, RealizesC f (coord k) → ∀ i, ∃ c : k, f i = RatFunc.C c) ∧
    ∀ f : Fin 3 → RatFunc k, RealizesD f (coord k) → ∀ i, ∃ c : k, f i = RatFunc.C c := by
  have hξ := algebraicIndependent_coord k
  exact ⟨fun f h i ↦ eq_C_of_shift_eq one_ne_zero (period_one_of_realizesB hξ h i),
    fun f h i ↦ eq_C_of_shift_eq one_ne_zero (period_one_of_realizesC hξ h i),
    fun f h i ↦ eq_C_of_shift_eq one_ne_zero (period_one_of_realizesD hξ h i)⟩

/-- **Local-existence control.** The identity matrix, which has none of the four shapes B, C,
D and is the shape-A family `(1, 0, 0, 1, 1)`, satisfies the local equation at every generic
input. -/
theorem realizes_one (hξ : AlgebraicIndependent k ξ) :
    Realizes (1 : Matrix (Fin 3) (Fin 3) (RatFunc k)) ξ := by
  have e : (1 : Matrix (Fin 3) (Fin 3) (RatFunc k)) = shapeA ![1, 0, 0, 1, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [shapeA]
  rw [e, ← realizesAt_iff_realizes]
  exact realizesAt_identity hξ

end Shapes

section Opposite

variable {R : Type*} [CommRing R]

theorem emb123_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    emb123 M.transpose = (emb123 M).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb123]

theorem emb145_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    emb145 M.transpose = (emb145 M).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb145]

theorem emb246_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    emb246 M.transpose = (emb246 M).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb246]

theorem emb356_transpose (M : Matrix (Fin 3) (Fin 3) R) :
    emb356 M.transpose = (emb356 M).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb356]

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {ξ : Fin 4 → Ω}

/-- The local equation with the opposite orientation: the two products are exchanged,
`L₃₅₆(t+1) L₂₄₆(z+1) L₁₄₅(y+1) L₁₂₃(x+1) = L₁₂₃(x) L₁₄₅(y) L₂₄₆(z) L₃₅₆(t)`. The embeddings are
unchanged. -/
def RealizesOpp (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (ξ : Fin 4 → Ω) : Prop :=
  emb356 (genM L (ξ 3 + 1)) * emb246 (genM L (ξ 2 + 1)) * emb145 (genM L (ξ 1 + 1)) *
      emb123 (genM L (ξ 0 + 1)) =
    emb123 (genM L (ξ 0)) * emb145 (genM L (ξ 1)) * emb246 (genM L (ξ 2)) *
      emb356 (genM L (ξ 3))

/-- The opposite orientation for `L` is the original local equation for the transpose of
`L`. -/
theorem realizesOpp_iff (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) (ξ : Fin 4 → Ω) :
    RealizesOpp L ξ ↔ Realizes L.transpose ξ := by
  have e : ∀ g : Ω, genM L.transpose g = (genM L g).transpose := fun g ↦ rfl
  unfold RealizesOpp Realizes LocalEquation
  simp only [e, emb123_transpose, emb145_transpose, emb246_transpose, emb356_transpose,
    ← Matrix.transpose_mul, Matrix.mul_assoc]
  exact Matrix.transpose_injective.eq_iff.symm

/-- **Opposite orientation.** The entries of an arbitrary 3×3 generator satisfying the local
equation with the two products exchanged, at a generic input, also have period one. -/
theorem period_one_of_realizesOpp (hξ : AlgebraicIndependent k ξ)
    {L : Matrix (Fin 3) (Fin 3) (RatFunc k)} (h : RealizesOpp L ξ) (a b : Fin 3) :
    shift 1 (L a b) = L a b :=
  period_one_of_realizes hξ ((realizesOpp_iff L ξ).mp h) b a

end Opposite

section Blocks

variable {R : Type*} [Semiring R]

/-- The block on coordinates 1, 2, 3, over a coefficient semiring which need not be
commutative. With `R = Matrix (Fin m) (Fin m) K` this is the embedding of a `3m × 3m` generator
into `6m × 6m` matrices in which each of the six coordinates is replaced by an `m`-dimensional
block. -/
def bemb123 (m : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  !![m 0 0, m 0 1, m 0 2, 0, 0, 0;
     m 1 0, m 1 1, m 1 2, 0, 0, 0;
     m 2 0, m 2 1, m 2 2, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

/-- The block on coordinates 1, 4, 5. -/
def bemb145 (m : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  !![m 0 0, 0, 0, m 0 1, m 0 2, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     m 1 0, 0, 0, m 1 1, m 1 2, 0;
     m 2 0, 0, 0, m 2 1, m 2 2, 0;
     0, 0, 0, 0, 0, 1]

/-- The block on coordinates 2, 4, 6. -/
def bemb246 (m : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, 0, 0, 0;
     0, m 0 0, 0, m 0 1, 0, m 0 2;
     0, 0, 1, 0, 0, 0;
     0, m 1 0, 0, m 1 1, 0, m 1 2;
     0, 0, 0, 0, 1, 0;
     0, m 2 0, 0, m 2 1, 0, m 2 2]

/-- The block on coordinates 3, 5, 6. -/
def bemb356 (m : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, m 0 0, 0, m 0 1, m 0 2;
     0, 0, 0, 1, 0, 0;
     0, 0, m 1 0, 0, m 1 1, m 1 2;
     0, 0, m 2 0, 0, m 2 1, m 2 2]

/-- The local tetrahedron equation with entries in a coefficient semiring which need not be
commutative. -/
def BlockLocalEquation {X : Type*} (L : X → Matrix (Fin 3) (Fin 3) R)
    (x y z t u v w r : X) : Prop :=
  bemb123 (L u) * bemb145 (L v) * bemb246 (L w) * bemb356 (L r) =
    bemb356 (L t) * bemb246 (L z) * bemb145 (L y) * bemb123 (L x)

/-- Over a commutative ring this is the local equation of `LocalTetrahedron3x3`. -/
theorem blockLocalEquation_iff {K : Type*} [CommRing K] {X : Type*}
    (L : X → Matrix (Fin 3) (Fin 3) K) (x y z t u v w r : X) :
    BlockLocalEquation L x y z t u v w r ↔ LocalEquation L x y z t u v w r :=
  Iff.rfl

/-- A generator supported in its upper-left block. -/
def corner (P : R) : Matrix (Fin 3) (Fin 3) R :=
  !![P, 0, 0; 0, 0, 0; 0, 0, 0]

theorem bemb123_corner (P : R) : bemb123 (corner P) = Matrix.diagonal ![P, 0, 0, 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bemb123, corner]

theorem bemb145_corner (P : R) : bemb145 (corner P) = Matrix.diagonal ![P, 1, 1, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bemb145, corner]

theorem bemb246_corner (P : R) : bemb246 (corner P) = Matrix.diagonal ![1, P, 1, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bemb246, corner]

theorem bemb356_corner (P : R) : bemb356 (corner P) = Matrix.diagonal ![1, 1, P, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bemb356, corner]

/-- For a generator supported in its upper-left block the local equation is the single
equation `P(u) P(v) = P(y) P(x)` in the coefficient semiring. -/
theorem blockLocalEquation_corner {X : Type*} (P : X → R) (x y z t u v w r : X)
    (h : P u * P v = P y * P x) :
    BlockLocalEquation (fun T ↦ corner (P T)) x y z t u v w r := by
  unfold BlockLocalEquation
  simp only [bemb123_corner, bemb145_corner, bemb246_corner, bemb356_corner,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [h]

/-- The nilpotent 2×2 block `[[0, T], [0, 0]]`. -/
def nilBlock (T : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, T; 0, 0]

theorem nilBlock_mul (a b : R) : nilBlock a * nilBlock b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilBlock, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The 6×6 generator, as a 3×3 matrix of 2×2 blocks, whose only nonzero block is the
upper-left block `[[0, T], [0, 0]]`. -/
def nilFamily (T : R) : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) R) :=
  corner (nilBlock T)

/-- The family `nilFamily` is injective: it is faithful at every label, and polynomial. -/
theorem nilFamily_injective : Function.Injective (nilFamily (R := R)) := by
  intro a b h
  have h1 := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 1
  simpa [nilFamily, corner, nilBlock] using h1

/-- **Larger blocks are degenerate.** With 2×2 blocks, the family `nilFamily` satisfies the
local equation for all inputs and all outputs, whatever the four-simplex map: both products
vanish. So with larger blocks, local existence and faithfulness hold for every map, by a
family of nilpotent generators. -/
theorem nilFamily_blockLocalEquation (x y z t u v w r : R) :
    BlockLocalEquation nilFamily x y z t u v w r :=
  blockLocalEquation_corner nilBlock x y z t u v w r (by rw [nilBlock_mul, nilBlock_mul])

/-- In particular the translation map has a faithful polynomial generator with 2×2 blocks,
defined on the full chart. -/
theorem nilFamily_translation (x y z t : R) :
    BlockLocalEquation nilFamily x y z t (x + 1) (y + 1) (z + 1) (t + 1) :=
  nilFamily_blockLocalEquation x y z t _ _ _ _

end Blocks

end IntegrableSystems.Simplex.GenericOtherShapes
