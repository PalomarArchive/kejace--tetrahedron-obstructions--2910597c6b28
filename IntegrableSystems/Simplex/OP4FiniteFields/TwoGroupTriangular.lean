module

public import IntegrableSystems.Simplex.OP4FiniteFields.StructuralObstructions

/-!
# General theorems over all 2-group-unit fields (`𝔽₂`, `𝔽₉`, and all Fermat primes `𝔽_p`)

This file proves general structural theorems covering every finite field `K` whose unit group is a
`2`-group (`|K| = 2 ^ k + 1`, i.e., `𝔽₂`, `𝔽₉`, and every Fermat prime `𝔽_p`), as well as
field-level results for all fields of odd characteristic:

1. **Determinant injectivity (`RigidDiagonal.pair_eq_of_mul_eq`)**: Over any field `K`, in any
   `RigidDiagonal` family `(a, d)`, equality `a x * d x = a y * d y` forces `(a x, d x) = (a y, d y)`.
   Thus every `RigidDiagonal` family is a partial orthomorphism (`a`, `d`, and `a * d` are all
   injective on diagonal pairs).
2. **Hall–Paige / Wilson bound (`RigidDiagonal.card_lt_units_of_char_ne_two`)**: Over any finite
   field `K` of odd characteristic (including `𝔽₉` and all Fermat primes `𝔽_p`), no `RigidDiagonal`
   subset of `Kˣ × Kˣ` can cover all of `Kˣ` (`Nat.card D < Nat.card Kˣ`). Hence no invertible
   upper-triangular family with the local iff can have all of `Kˣ` in its diagonal (`b = 0`) slice.
3. **No even-twist homomorphic family without `0 ∈ B` (`not_local_iff_of_even_twist_two_group`)**:
   Over any `2`-group-unit field of odd characteristic, for any nontrivial subgroup `G ≤ Kˣ`, any
   homomorphism `ψ : G →* Kˣ` fixing `-1`, any nonempty negation-symmetric `B ⊆ K` (not requiring
   `0 ∈ B`), and any even twist `τ : K → Kˣ`, the upper-triangular family `[[g, b], [0, ψ(g) τ(b)]]`
   on `G × B` cannot satisfy the local iff.
4. **Antidiagonal rigidity (`antidiagonal_eq_swap_two_group`, `tetrahedron_of_antidiagonal_two_group`)**:
   Over every `2`-group-unit field (`𝔽₂`, `𝔽₉`, and all Fermat primes `𝔽_p`), every invertible
   antidiagonal set `S ⊆ GL₂(K)` satisfying the local iff is contained in `{swapMat K}` and
   therefore yields a tetrahedron map.
5. **No-diagonal-matrix upper-triangular obstruction (`upper_no_diag_entry_ne_one`)**: Over any
   field `K`, if an invertible upper-triangular family with the local iff contains no diagonal
   matrix (`b = 0`), then for all `x, y, z ∈ S`,
   `y 0 1 * z 0 0 * x 1 1 ≠ y 0 0 * y 1 1 * x 0 1 * z 0 1`, and in particular `M 0 1 ≠ 1` for
   every `M ∈ S`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP4FiniteFields

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge TGL2Finite

variable {K : Type*} [Field K]

/-! ### 1. Determinant injectivity and the Wilson / Hall–Paige bound -/

/-- In any `RigidDiagonal` family over any field `K`, equal determinants `a x * d x = a y * d y`
force equal diagonal pairs: otherwise `(x, y, x)` and `(y, x, y)` give the same diagonal triple. -/
theorem RigidDiagonal.pair_eq_of_mul_eq {X : Type*} {a d : X → K} (h : RigidDiagonal a d)
    {x y : X} (hmul : a x * d x = a y * d y) : (a x, d x) = (a y, d y) :=
  ((h x y x y x y (by ring) (by linear_combination -hmul) (by ring)).1).symm

/-- Hall–Paige / Wilson bound: over any finite field `K` of odd characteristic (`2 ≠ 0`),
no `RigidDiagonal` set `D ⊆ Kˣ × Kˣ` can have cardinality `|Kˣ|`; hence `Nat.card D < Nat.card Kˣ`. -/
theorem RigidDiagonal.card_lt_units_of_char_ne_two [Finite K] (h2 : (2 : K) ≠ 0)
    (D : Set (Kˣ × Kˣ))
    (hrigid : RigidDiagonal (fun p : D ↦ (p.1.1 : K)) (fun p : D ↦ (p.1.2 : K))) :
    Nat.card D < Nat.card Kˣ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype D := Fintype.ofFinite D
  have ha_inj : Function.Injective (fun p : D ↦ p.1.1) := fun x y hxy ↦ by
    have hpair := hrigid.pair_eq_of_a_eq (congrArg Units.val hxy)
    exact Subtype.ext (Prod.ext hxy (Units.ext (congrArg Prod.snd hpair)))
  have hd_inj : Function.Injective (fun p : D ↦ p.1.2) := fun x y hxy ↦ by
    have hpair := hrigid.pair_eq_of_d_eq (congrArg Units.val hxy)
    exact Subtype.ext (Prod.ext (Units.ext (congrArg Prod.fst hpair)) hxy)
  have hmul_inj : Function.Injective (fun p : D ↦ p.1.1 * p.1.2) := fun x y hxy ↦ by
    have hpair := RigidDiagonal.pair_eq_of_mul_eq hrigid (by simpa using congrArg Units.val hxy)
    exact Subtype.ext (Prod.ext (Units.ext (congrArg Prod.fst hpair))
      (Units.ext (congrArg Prod.snd hpair)))
  have hle : Fintype.card D ≤ Fintype.card Kˣ := Fintype.card_le_of_injective _ ha_inj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have ha_bij : Function.Bijective (fun p : D ↦ p.1.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨ha_inj, heq⟩
  have hd_bij : Function.Bijective (fun p : D ↦ p.1.2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hd_inj, heq⟩
  have hmul_bij : Function.Bijective (fun p : D ↦ p.1.1 * p.1.2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hmul_inj, heq⟩
  have pa : (∏ p : D, p.1.1) = -1 := by
    rw [Fintype.prod_bijective _ ha_bij (fun p : D ↦ p.1.1) id (fun _ ↦ rfl)]
    exact FiniteField.prod_univ_units_id_eq_neg_one
  have pd : (∏ p : D, p.1.2) = -1 := by
    rw [Fintype.prod_bijective _ hd_bij (fun p : D ↦ p.1.2) id (fun _ ↦ rfl)]
    exact FiniteField.prod_univ_units_id_eq_neg_one
  have pm : (∏ p : D, p.1.1 * p.1.2) = -1 := by
    rw [Fintype.prod_bijective _ hmul_bij (fun p : D ↦ p.1.1 * p.1.2) id (fun _ ↦ rfl)]
    exact FiniteField.prod_univ_units_id_eq_neg_one
  rw [Finset.prod_mul_distrib, pa, pd] at pm
  have h1 : (1 : K) = -1 := by simpa using congrArg Units.val pm
  have h2z : (2 : K) = 0 := by linear_combination h1
  exact h2 h2z

/-- Corollary for upper-triangular families over any finite field of odd characteristic
(including `𝔽₉` and all Fermat primes `𝔽_p`): the diagonal slice `S₀ = {M ∈ S | M 0 1 = 0}` has
strictly fewer than `|Kˣ|` elements. -/
theorem card_upper_zero_slice_lt_units [Finite K] (h2 : (2 : K) ≠ 0)
    (S : Set (Matrix (Fin 2) (Fin 2) K)) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (hup : ∀ M ∈ S, M 1 0 = 0) (R : Triple S → Triple S)
    (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    Nat.card {M ∈ S | M 0 1 = 0} < Nat.card Kˣ := by
  have hrigS0 := rigidDiagonal_of_upper_zero_slice S hup R hloc
  have hnz : ∀ M : {M ∈ S | M 0 1 = 0}, M.1 0 0 ≠ 0 ∧ M.1 1 1 ≠ 0 := fun M ↦ by
    have hd := hdet M.1 M.2.1
    rw [Matrix.det_fin_two, hup M.1 M.2.1, mul_zero, sub_zero] at hd
    exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  let toPair : {M ∈ S | M 0 1 = 0} → Kˣ × Kˣ := fun M ↦
    (Units.mk0 (M.1 0 0) (hnz M).1, Units.mk0 (M.1 1 1) (hnz M).2)
  have htoPair_inj : Function.Injective toPair := fun x y hxy ↦ by
    have h00 : x.1 0 0 = y.1 0 0 := congrArg (fun p : Kˣ × Kˣ ↦ (p.1 : K)) hxy
    have h11 : x.1 1 1 = y.1 1 1 := congrArg (fun p : Kˣ × Kˣ ↦ (p.2 : K)) hxy
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h00, h11, x.2.2, y.2.2, hup x.1 x.2.1, hup y.1 y.2.1]
  let D : Set (Kˣ × Kˣ) := Set.range toPair
  have hDrig : RigidDiagonal (fun p : D ↦ (p.1.1 : K)) (fun p : D ↦ (p.1.2 : K)) := by
    intro x y z u v w h1 h2 h3
    obtain ⟨mx, hmx⟩ := x.2; obtain ⟨my, hmy⟩ := y.2; obtain ⟨mz, hmz⟩ := z.2
    obtain ⟨mu, hmu⟩ := u.2; obtain ⟨mv, hmv⟩ := v.2; obtain ⟨mw, hmw⟩ := w.2
    have h1' : mu.1 0 0 * mv.1 0 0 = mx.1 0 0 * my.1 0 0 := by
      simpa [← hmx, ← hmy, ← hmu, ← hmv, toPair] using h1
    have h2' : mu.1 1 1 * mw.1 0 0 = mz.1 0 0 * mx.1 1 1 := by
      simpa [← hmx, ← hmz, ← hmu, ← hmw, toPair] using h2
    have h3' : mv.1 1 1 * mw.1 1 1 = my.1 1 1 * mz.1 1 1 := by
      simpa [← hmy, ← hmz, ← hmv, ← hmw, toPair] using h3
    have res := hrigS0 mx my mz mu mv mw h1' h2' h3'
    simpa [← hmx, ← hmy, ← hmz, ← hmu, ← hmv, ← hmw, toPair] using res
  have hcard : Nat.card {M ∈ S | M 0 1 = 0} = Nat.card D :=
    (Nat.card_range_of_injective htoPair_inj).symm
  rw [hcard]
  exact RigidDiagonal.card_lt_units_of_char_ne_two h2 D hDrig

/-! ### 2. No even-twist homomorphic family without `0 ∈ B` -/

/-- In any field whose unit group is a `2`-group, every nontrivial subgroup `G ≤ Kˣ` contains `-1`. -/
theorem neg_one_mem_of_nontrivial_two_group (h2grp : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j)
    (G : Subgroup Kˣ) (hG : ∃ g : G, g ≠ 1) : (-1 : Kˣ) ∈ G := by
  obtain ⟨g, hg⟩ := hG
  obtain ⟨j, hj⟩ := h2grp (g : Kˣ)
  have hjpos : 0 < j := by
    by_contra hj0
    have hj0' : j = 0 := by omega
    rw [hj0', pow_zero] at hj
    exact hg (Subtype.ext (orderOf_eq_one_iff.mp hj))
  set s : Kˣ := (g : Kˣ) ^ (2 ^ (j - 1))
  have hsG : s ∈ G := Subgroup.pow_mem G g.2 _
  have hs_ne : s ≠ 1 := by
    intro h1
    have hd : orderOf (g : Kˣ) ∣ 2 ^ (j - 1) := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hj] at hd
    have hle := Nat.le_of_dvd (Nat.two_pow_pos _) hd
    have hlt : 2 ^ (j - 1) < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hs2 : s ^ 2 = 1 := by
    change ((g : Kˣ) ^ (2 ^ (j - 1))) ^ 2 = 1
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hjpos, ← hj, pow_orderOf_eq_one]
  have hsq : (s : K) ^ 2 = 1 := by simpa using congrArg Units.val hs2
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exact (hs_ne (Units.ext h1)).elim
  · have hEq : s = -1 := Units.ext (by simpa using hneg)
    rwa [← hEq]

/-- Over any `2`-group-unit field of odd characteristic (`𝔽₉` and all Fermat primes `𝔽_p`),
for any nontrivial subgroup `G ≤ Kˣ`, any homomorphism `ψ : G →* Kˣ` with `ψ ⟨-1, _⟩ = -1`,
any nonempty negation-symmetric `B : Set K` (not requiring `0 ∈ B`), and any even twist
`τ : K → Kˣ` (`∀ b ∈ B, τ (-b) = τ b`), the upper-triangular family `[[g, b], [0, ψ(g) τ(b)]]`
on `G × B` cannot satisfy the local iff. -/
theorem not_local_iff_of_even_twist_two_group
    (h2grp : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j) (h2 : (2 : K) ≠ 0)
    (G : Subgroup Kˣ) (hG : ∃ g : G, g ≠ 1) (ψ : G →* Kˣ)
    (hψ : ψ ⟨-1, neg_one_mem_of_nontrivial_two_group h2grp G hG⟩ = -1)
    (B : Set K) (hBne : B.Nonempty) (hBneg : ∀ b ∈ B, -b ∈ B)
    (τ : K → Kˣ) (hτ : ∀ b ∈ B, τ (-b) = τ b)
    (R : Triple (G × B) → Triple (G × B))
    (hloc : ∀ q q', LocalEquation (fun x : G × B ↦
      tri ((x.1 : Kˣ) : K) x.2.1 (((ψ x.1 * τ x.2.1 : Kˣ) : K))) q q' ↔ q' = R q) : False := by
  let blk : G × B → Matrix (Fin 2) (Fin 2) K :=
    fun x ↦ tri ((x.1 : Kˣ) : K) x.2.1 (((ψ x.1 * τ x.2.1 : Kˣ) : K))
  let S : Set (Matrix (Fin 2) (Fin 2) K) := Set.range blk
  have hdet : ∀ M ∈ S, M.det ≠ 0 := by
    rintro _ ⟨x, rfl⟩
    dsimp only [blk]
    rw [tri_det]
    exact mul_ne_zero (x.1 : Kˣ).ne_zero (ψ x.1 * τ x.2.1).ne_zero
  let R' := LaxLabelReduction.reducedMap blk R
  have hloc' : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R' q :=
    LaxLabelReduction.reduced_local_iff blk R hloc
  let negG : G := ⟨-1, neg_one_mem_of_nontrivial_two_group h2grp G hG⟩
  have hneg_mem : ∀ M ∈ S, -M ∈ S := by
    rintro _ ⟨⟨g, ⟨b, hb⟩⟩, rfl⟩
    refine ⟨(negG * g, ⟨-b, hBneg b hb⟩), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blk, tri, negG, map_mul, hψ, hτ b hb]
  have htau_mem : ∀ M ∈ S, tauPlus M ∈ S := by
    rintro _ ⟨⟨g, ⟨b, hb⟩⟩, rfl⟩
    refine ⟨(negG * g, ⟨b, hb⟩), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blk, tri, tauPlus, negG, map_mul, hψ]
  obtain ⟨b₀, hb₀⟩ := hBne
  let s0 : S := ⟨blk (1, ⟨b₀, hb₀⟩), ⟨(1, ⟨b₀, hb₀⟩), rfl⟩⟩
  exact not_sign_flip_mem_of_local_iff h2 S hdet R' hloc' (s0, s0, s0)
    ⟨hneg_mem _ (R' (s0, s0, s0)).1.2, htau_mem _ (R' (s0, s0, s0)).2.1.2,
     hneg_mem _ (R' (s0, s0, s0)).2.2.2⟩

/-! ### 3. Antidiagonal rigidity over every 2-group-unit field -/

/-- Local equations for antidiagonal matrices `[[0, b], [c, 0]]`. -/
private theorem anti_local_iff (b₁ c₁ b₂ c₂ b₃ c₃ B₁ C₁ B₂ C₂ B₃ C₃ : K) :
    emb12 !![0, B₁; C₁, 0] * emb13 !![0, B₂; C₂, 0] * emb23 !![0, B₃; C₃, 0] =
        emb23 !![0, b₃; c₃, 0] * emb13 !![0, b₂; c₂, 0] * emb12 !![0, b₁; c₁, 0] ↔
      B₁ * B₃ = b₂ ∧ C₁ * B₂ * C₃ = b₃ * c₂ * b₁ ∧ C₂ = c₃ * c₁ := by
  have hf : emb12 !![0, B₁; C₁, 0] * emb13 !![0, B₂; C₂, 0] * emb23 !![0, B₃; C₃, 0] =
      !![0, 0, B₁ * B₃; 0, C₁ * B₂ * C₃, 0; C₂, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
  have hr : emb23 !![0, b₃; c₃, 0] * emb13 !![0, b₂; c₂, 0] * emb12 !![0, b₁; c₁, 0] =
      !![0, 0, b₂; 0, b₃ * c₂ * b₁, 0; c₃ * c₁, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [hf, hr]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 0 2) h, congrArg (fun M ↦ M 1 1) h, congrArg (fun M ↦ M 2 0) h⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]

/-- In a `2`-group, if every element of a set `T ⊆ Kˣ` has a square root in `T`, then every
element of `T` equals `1`. -/
private theorem eq_one_of_sq_surj_two_group [Finite K]
    (h2grp : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j)
    (T : Set Kˣ) (hsq : ∀ t ∈ T, ∃ s ∈ T, s ^ 2 = t) {t : Kˣ} (ht : t ∈ T) : t = 1 := by
  obtain ⟨k, hk⟩ := (units_two_group_iff (K := K)).mp h2grp
  have hpow : ∀ n : ℕ, ∀ x ∈ T, ∃ y ∈ T, y ^ (2 ^ n) = x := by
    intro n
    induction n with
    | zero => intro x hx; exact ⟨x, hx, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨z, hz, hz2⟩ := hsq x hx
      obtain ⟨y, hy, hyn⟩ := ih z hz
      exact ⟨y, hy, by rw [pow_succ, pow_mul, hyn, hz2]⟩
  obtain ⟨y, -, hy⟩ := hpow k t ht
  have hd : orderOf y ∣ 2 ^ k := by
    have := orderOf_dvd_natCard y
    rwa [Nat.card_units, hk, Nat.add_sub_cancel] at this
  rw [← hy]
  exact orderOf_dvd_iff_pow_eq_one.mp hd

/-- Over every `2`-group-unit field (`𝔽₂`, `𝔽₉`, and all Fermat primes `𝔽_p`), every invertible
antidiagonal set `S ⊆ GL₂(K)` satisfying the original local iff is contained in `{swapMat K}`. -/
theorem antidiagonal_eq_swap_two_group [Finite K]
    (h2grp : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j)
    (S : Set (Matrix (Fin 2) (Fin 2) K)) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (hanti : ∀ M ∈ S, M 0 0 = 0 ∧ M 1 1 = 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    ∀ M ∈ S, M = swapMat K := by
  have heq_anti : ∀ M ∈ S, M = !![0, M 0 1; M 1 0, 0] := fun M hM ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [(hanti M hM).1, (hanti M hM).2]
  have hbc_nz : ∀ M ∈ S, M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 := fun M hM ↦ by
    have hd := hdet M hM
    rw [Matrix.det_fin_two, (hanti M hM).1, zero_mul, zero_sub, neg_ne_zero] at hd
    exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  -- For any input triple, the outer outputs coincide by symmetry `(u, v, w) ↔ (w, v, u)`
  have houter_eq : ∀ q : Triple S, (R q).1 = (R q).2.2 := fun q ↦ by
    rcases hR : R q with ⟨u, v, w⟩
    have hsol : LocalEquation Subtype.val q (u, v, w) := (hloc q (u, v, w)).mpr hR.symm
    have hsc : u.1 0 1 * w.1 0 1 = q.2.1.1 0 1 ∧
        u.1 1 0 * v.1 0 1 * w.1 1 0 = q.2.2.1 0 1 * q.2.1.1 1 0 * q.1.1 0 1 ∧
        v.1 1 0 = q.2.2.1 1 0 * q.1.1 1 0 := by
      change emb12 u.1 * emb13 v.1 * emb23 w.1 = emb23 q.2.2.1 * emb13 q.2.1.1 * emb12 q.1.1 at hsol
      rw [heq_anti u.1 u.2, heq_anti v.1 v.2, heq_anti w.1 w.2,
        heq_anti q.1.1 q.1.2, heq_anti q.2.1.1 q.2.1.2, heq_anti q.2.2.1 q.2.2.2] at hsol
      exact (anti_local_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
    have hswap : LocalEquation Subtype.val q (w, v, u) := by
      change emb12 w.1 * emb13 v.1 * emb23 u.1 = emb23 q.2.2.1 * emb13 q.2.1.1 * emb12 q.1.1
      rw [heq_anti u.1 u.2, heq_anti v.1 v.2, heq_anti w.1 w.2,
        heq_anti q.1.1 q.1.2, heq_anti q.2.1.1 q.2.1.2, heq_anti q.2.2.1 q.2.2.2]
      exact (anti_local_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨by linear_combination hsc.1, by linear_combination hsc.2.1, hsc.2.2⟩
    have heq := ((hloc q (w, v, u)).mp hswap).trans hR
    exact (congrArg Prod.fst heq).symm
  -- Every b-entry has a square root in the set of b-entries, hence all b = 1
  let Bset : Set Kˣ := {u | ∃ M : S, (u : K) = M.1 0 1}
  have hb_eq_one : ∀ M ∈ S, M 0 1 = 1 := fun M hM ↦ by
    have hmem : Units.mk0 (M 0 1) (hbc_nz M hM).1 ∈ Bset := ⟨⟨M, hM⟩, rfl⟩
    have hsq : ∀ t ∈ Bset, ∃ s ∈ Bset, s ^ 2 = t := by
      rintro t ⟨y, hy⟩
      rcases hR : R (y, y, y) with ⟨u, v, w⟩
      have huw : u = w := by simpa [hR] using houter_eq (y, y, y)
      subst huw
      have hsol : LocalEquation Subtype.val (y, y, y) (u, v, u) := (hloc _ _).mpr hR.symm
      change emb12 u.1 * emb13 v.1 * emb23 u.1 = emb23 y.1 * emb13 y.1 * emb12 y.1 at hsol
      rw [heq_anti u.1 u.2, heq_anti v.1 v.2, heq_anti y.1 y.2] at hsol
      have hsc := ((anti_local_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).1
      refine ⟨Units.mk0 (u.1 0 1) (hbc_nz u.1 u.2).1, ⟨u, rfl⟩, Units.ext ?_⟩
      simpa [sq, hy] using hsc
    have h1 := eq_one_of_sq_surj_two_group h2grp Bset hsq hmem
    simpa using congrArg Units.val h1
  -- Now every c-entry has a square root in the set of c-entries, hence all c = 1
  let Cset : Set Kˣ := {u | ∃ M : S, (u : K) = M.1 1 0}
  have hc_eq_one : ∀ M ∈ S, M 1 0 = 1 := fun M hM ↦ by
    have hmem : Units.mk0 (M 1 0) (hbc_nz M hM).2 ∈ Cset := ⟨⟨M, hM⟩, rfl⟩
    have hsq : ∀ t ∈ Cset, ∃ s ∈ Cset, s ^ 2 = t := by
      rintro t ⟨y, hy⟩
      rcases hR : R (y, y, y) with ⟨u, v, w⟩
      have huw : u = w := by simpa [hR] using houter_eq (y, y, y)
      subst huw
      have hsol : LocalEquation Subtype.val (y, y, y) (u, v, u) := (hloc _ _).mpr hR.symm
      change emb12 u.1 * emb13 v.1 * emb23 u.1 = emb23 y.1 * emb13 y.1 * emb12 y.1 at hsol
      rw [heq_anti u.1 u.2, heq_anti v.1 v.2, heq_anti y.1 y.2] at hsol
      have hsc := ((anti_local_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.1
      rw [hb_eq_one v.1 v.2, hb_eq_one y.1 y.2] at hsc
      refine ⟨Units.mk0 (u.1 1 0) (hbc_nz u.1 u.2).2, ⟨u, rfl⟩, Units.ext ?_⟩
      simpa [sq, hy] using hsc
    have h1 := eq_one_of_sq_surj_two_group h2grp Cset hsq hmem
    simpa using congrArg Units.val h1
  intro M hM
  ext i j
  fin_cases i <;> fin_cases j
  · exact (hanti M hM).1
  · exact hb_eq_one M hM
  · exact hc_eq_one M hM
  · exact (hanti M hM).2

/-- Every invertible antidiagonal inclusion family with the local iff over a `2`-group-unit field
is a tetrahedron map. -/
theorem tetrahedron_of_antidiagonal_two_group [Finite K]
    (h2grp : ∀ g : Kˣ, ∃ j, orderOf g = 2 ^ j)
    (S : Set (Matrix (Fin 2) (Fin 2) K)) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (hanti : ∀ M ∈ S, M 0 0 = 0 ∧ M 1 1 = 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  have : Subsingleton S := ⟨fun a b ↦ Subtype.ext
    ((antidiagonal_eq_swap_two_group h2grp S hdet hanti R hloc a.1 a.2).trans
     (antidiagonal_eq_swap_two_group h2grp S hdet hanti R hloc b.1 b.2).symm)⟩
  exact isTetrahedronMap_of_subsingleton R

/-! ### 4. Obstruction for upper-triangular families with no diagonal matrix -/

/-- Over any field `K`, if an invertible upper-triangular family with the local iff contains no
diagonal matrix (`M 0 1 ≠ 0` for all `M ∈ S`), then for every `x, y, z ∈ S` we have
`y 0 1 * z 0 0 * x 1 1 ≠ y 0 0 * y 1 1 * x 0 1 * z 0 1`, and in particular `M 0 1 ≠ 1`. -/
theorem upper_no_diag_obstruction
    (S : Set (Matrix (Fin 2) (Fin 2) K)) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (hup : ∀ M ∈ S, M 1 0 = 0) (hnd : ∀ M ∈ S, M 0 1 ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    {x y z : Matrix (Fin 2) (Fin 2) K} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    y 0 1 * z 0 0 * x 1 1 ≠ y 0 0 * y 1 1 * x 0 1 * z 0 1 := by
  intro heq
  rcases hR : R (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) with ⟨u, v, w⟩
  have hsol : LocalEquation Subtype.val (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) (u, v, w) :=
    (hloc _ _).mpr hR.symm
  change emb12 u.1 * emb13 v.1 * emb23 w.1 = emb23 z * emb13 y * emb12 x at hsol
  rw [eq_tri_of_lower_left u.1 (hup u.1 u.2), eq_tri_of_lower_left v.1 (hup v.1 v.2),
    eq_tri_of_lower_left w.1 (hup w.1 w.2), eq_tri_of_lower_left x (hup x hx),
    eq_tri_of_lower_left y (hup y hy), eq_tri_of_lower_left z (hup z hz)] at hsol
  obtain ⟨-, e2, e3, e4, e5, -⟩ := (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
  have hnz : ∀ M ∈ S, M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 := fun M hM ↦ by
    have hd := hdet M hM
    rw [Matrix.det_fin_two, hup M hM, mul_zero, sub_zero] at hd
    exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  have hprod : u.1 0 0 * v.1 0 1 * w.1 1 1 * (z 0 0 * x 1 1) = 0 := by
    linear_combination (z 0 0 * x 1 1) * e3 + (u.1 0 1 * w.1 0 1) * e4 -
      (u.1 1 1 * w.1 0 1) * e2 - (y 0 0 * x 0 1) * e5 + heq
  have h1 : u.1 0 0 * v.1 0 1 * w.1 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hnz u.1 u.2).1 (hnd v.1 v.2)) (hnz w.1 w.2).2
  have h2 : z 0 0 * x 1 1 ≠ 0 := mul_ne_zero (hnz z hz).1 (hnz x hx).2
  exact mul_ne_zero h1 h2 hprod

/-- Corollary: an invertible upper-triangular family with the local iff and no diagonal matrix
cannot contain any matrix with upper-right entry `1`. -/
theorem upper_no_diag_entry_ne_one
    (S : Set (Matrix (Fin 2) (Fin 2) K)) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (hup : ∀ M ∈ S, M 1 0 = 0) (hnd : ∀ M ∈ S, M 0 1 ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ S) : M 0 1 ≠ 1 := by
  intro hb
  have h := upper_no_diag_obstruction S hdet hup hnd R hloc hM hM hM
  rw [hb] at h
  exact h (by ring)

end IntegrableSystems.Simplex.OP4FiniteFields
