module

public import IntegrableSystems.Simplex.GaugeClass5.ConstantStab
public import IntegrableSystems.Simplex.GaugeClass.SixFactor

/-!
# The admissible group `Σ₃`: local and global gauge equivariance

`Σ₃ = ⟨ω I, conjugation by diag(1, ω)⟩` (`ω` a primitive cube root of unity) is the only finite
constant stabilizer group with `n = 3` that survives the uniqueness and transport conditions of
`GaugeClass5.ConstantStab` (`scripts/cas/gauge_class4/fb_sigma.py`). It is the `3`-torsion of the
two-dimensional torus `T_Σ = {M ↦ λ · diag(1, t) · M · diag(1, t)⁻¹}`. This file explains, for every
field and every shared family, why those conditions cannot exclude it.

* `localEquation_g1` … `localEquation_g5`: five one-parameter families of moves with every block
  moved inside `T_Σ` carry local solutions to local solutions. With scalar moves `sc l` and
  conjugations `cj l`, they are

      G1: x ↦ sc l x;               u ↦ sc l u,  v ↦ cj l v,  w ↦ cj l w
      G2: x ↦ cj l x, z ↦ cj l⁻¹ z; u ↦ cj l u,  w ↦ cj l⁻¹ w
      G3: y ↦ sc l y, z ↦ cj l z;   u ↦ cj l⁻¹ u, v ↦ sc l v
      G4: y ↦ cj l y, z ↦ cj l z;   v ↦ cj l v,  w ↦ cj l w
      G5: z ↦ sc l z;               u ↦ cj l u,  v ↦ cj l v,  w ↦ sc l w

  (both sides of the local equation change by the same `diag(L) · _ · diag(R)`). They span the
  five-dimensional torus of local gauge moves inside `T_Σ⁶` (computation: the moves with all six
  blocks in `T_Σ` form a torus of dimension `12 − 6 − 1 = 5`); for `l = ω` they generate a group of
  order `3⁵ = 243` whose projections to inputs and to outputs are injective (index `3` in `Σ₃³`),
  so no move fixes the input and changes the output: this is why `injL_of_isStab`,
  `injR_of_isStab` and `scalar_stab_trivial` say nothing about `Σ₃`.
* `SigmaInv`, `sigmaInv_of_isStab`: invariance of the family under `ω I` and conjugation by
  `diag(1, ω)` (with `ω³ = 1` the inverse moves follow).
* `localMap_g1` … `localMap_g5`: for a `Σ₃`-invariant family with a unique output at the moved
  input, the output of the moved input is the moved output (equivariance of the local map).
* `act6_h1`, `act6_h2`, `act6_h_mem`: two one-parameter subgroups of the global gauge torus
  `Gauge6` move all six blocks inside `T_Σ`; for `l = ω` they keep `A(X)⁶` (`act6_h_mem`), so a
  `Σ₃`-invariant family always has a nontrivial residual gauge group of order `9` (computation: it
  is exactly the `3`-torsion of this two-dimensional torus). The tetrahedron equation then holds
  only if the endpoint gauge element, which lies in this group, is trivial.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass6

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass GaugeClass4 GaugeClass5

variable {K X : Type*} [Field K]

/-- The scalar move `M ↦ l · M`. -/
def sc (l : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K := dg l l * M

/-- Conjugation by `diag(1, l)`. -/
def cj (l : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  dg 1 l * M * dg 1 l⁻¹

/-- Moves that multiply both sides of the local equation by the same diagonal matrices carry
local solutions to local solutions. -/
theorem localEquation_of_moves (A : X → Matrix (Fin 2) (Fin 2) K) {x y z u v w x' y' z' u' v' w' : X}
    (L R : Matrix (Fin 3) (Fin 3) K) (hq : LocalEquation A (x, y, z) (u, v, w))
    (hP : emb12 (A u') * emb13 (A v') * emb23 (A w') =
      L * (emb12 (A u) * emb13 (A v) * emb23 (A w)) * R)
    (hQ : emb23 (A z') * emb13 (A y') * emb12 (A x') =
      L * (emb23 (A z) * emb13 (A y) * emb12 (A x)) * R) :
    LocalEquation A (x', y', z') (u', v', w') := by
  unfold LocalEquation at hq ⊢
  simp only at hq ⊢
  rw [hP, hQ, hq]

/-! ### The five product identities -/

section Products

variable (U V W P Q S : Matrix (Fin 2) (Fin 2) K) {l : K}

theorem g1_out (hl : l ≠ 0) :
    emb12 (sc l U) * emb13 (cj l V) * emb23 (cj l W) =
      diagonal ![1, 1, 1] * (emb12 U * emb13 V * emb23 W) * diagonal ![l, l, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sc, cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g1_in :
    emb23 S * emb13 Q * emb12 (sc l P) =
      diagonal ![1, 1, 1] * (emb23 S * emb13 Q * emb12 P) * diagonal ![l, l, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sc, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;> (try field_simp) <;> first | ring | simp

theorem g2_out (hl : l ≠ 0) :
    emb12 (cj l U) * emb13 V * emb23 (cj l⁻¹ W) =
      diagonal ![1, l, 1] * (emb12 U * emb13 V * emb23 W) * diagonal ![1, l⁻¹, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g2_in (hl : l ≠ 0) :
    emb23 (cj l⁻¹ S) * emb13 Q * emb12 (cj l P) =
      diagonal ![1, l, 1] * (emb23 S * emb13 Q * emb12 P) * diagonal ![1, l⁻¹, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g3_out (hl : l ≠ 0) :
    emb12 (cj l⁻¹ U) * emb13 (sc l V) * emb23 W =
      diagonal ![1, l⁻¹, 1] * (emb12 U * emb13 V * emb23 W) * diagonal ![l, l, l] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sc, cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g3_in (hl : l ≠ 0) :
    emb23 (cj l S) * emb13 (sc l Q) * emb12 P =
      diagonal ![1, l⁻¹, 1] * (emb23 S * emb13 Q * emb12 P) * diagonal ![l, l, l] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sc, cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g4_out (hl : l ≠ 0) :
    emb12 U * emb13 (cj l V) * emb23 (cj l W) =
      diagonal ![1, 1, l] * (emb12 U * emb13 V * emb23 W) * diagonal ![1, 1, l⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g4_in (hl : l ≠ 0) :
    emb23 (cj l S) * emb13 (cj l Q) * emb12 P =
      diagonal ![1, 1, l] * (emb23 S * emb13 Q * emb12 P) * diagonal ![1, 1, l⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g5_out (hl : l ≠ 0) :
    emb12 (cj l U) * emb13 (cj l V) * emb23 (sc l W) =
      diagonal ![1, l, l] * (emb12 U * emb13 V * emb23 W) * diagonal ![1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sc, cj, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;>
    (try field_simp) <;> first | ring | simp

theorem g5_in :
    emb23 (sc l S) * emb13 Q * emb12 P =
      diagonal ![1, l, l] * (emb23 S * emb13 Q * emb12 P) * diagonal ![1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sc, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;> (try field_simp) <;> first | ring | simp

end Products

/-! ### The five local moves -/

section Moves

variable (A : X → Matrix (Fin 2) (Fin 2) K) {x y z u v w x' y' z' u' v' w' : X} {l : K}

theorem localEquation_g1 (hl : l ≠ 0) (hq : LocalEquation A (x, y, z) (u, v, w))
    (hx : A x' = sc l (A x)) (hu : A u' = sc l (A u)) (hv : A v' = cj l (A v))
    (hw : A w' = cj l (A w)) : LocalEquation A (x', y, z) (u', v', w') :=
  localEquation_of_moves A _ _ hq (by rw [hu, hv, hw, g1_out _ _ _ hl])
    (by rw [hx, g1_in])

theorem localEquation_g2 (hl : l ≠ 0) (hq : LocalEquation A (x, y, z) (u, v, w))
    (hx : A x' = cj l (A x)) (hz : A z' = cj l⁻¹ (A z)) (hu : A u' = cj l (A u))
    (hw : A w' = cj l⁻¹ (A w)) : LocalEquation A (x', y, z') (u', v, w') :=
  localEquation_of_moves A _ _ hq (by rw [hu, hw, g2_out _ _ _ hl])
    (by rw [hx, hz, g2_in _ _ _ hl])

theorem localEquation_g3 (hl : l ≠ 0) (hq : LocalEquation A (x, y, z) (u, v, w))
    (hy : A y' = sc l (A y)) (hz : A z' = cj l (A z)) (hu : A u' = cj l⁻¹ (A u))
    (hv : A v' = sc l (A v)) : LocalEquation A (x, y', z') (u', v', w) :=
  localEquation_of_moves A _ _ hq (by rw [hu, hv, g3_out _ _ _ hl])
    (by rw [hy, hz, g3_in _ _ _ hl])

theorem localEquation_g4 (hl : l ≠ 0) (hq : LocalEquation A (x, y, z) (u, v, w))
    (hy : A y' = cj l (A y)) (hz : A z' = cj l (A z)) (hv : A v' = cj l (A v))
    (hw : A w' = cj l (A w)) : LocalEquation A (x, y', z') (u, v', w') :=
  localEquation_of_moves A _ _ hq (by rw [hv, hw, g4_out _ _ _ hl])
    (by rw [hy, hz, g4_in _ _ _ hl])

theorem localEquation_g5 (hl : l ≠ 0) (hq : LocalEquation A (x, y, z) (u, v, w))
    (hz : A z' = sc l (A z)) (hu : A u' = cj l (A u)) (hv : A v' = cj l (A v))
    (hw : A w' = sc l (A w)) : LocalEquation A (x, y, z') (u', v', w') :=
  localEquation_of_moves A _ _ hq (by rw [hu, hv, hw, g5_out _ _ _ hl])
    (by rw [hz, g5_in])

end Moves

/-! ### `Σ₃`-invariant families -/

/-- Invariance of `A(X)` under `ω I`, `ω⁻¹ I` and conjugation by `diag(1, ω^{±1})`. -/
structure SigmaInv (A : X → Matrix (Fin 2) (Fin 2) K) (ω : K) : Prop where
  sc : ∀ x, ∃ y, A y = sc ω (A x)
  sc' : ∀ x, ∃ y, A y = GaugeClass6.sc ω⁻¹ (A x)
  cj : ∀ x, ∃ y, A y = cj ω (A x)
  cj' : ∀ x, ∃ y, A y = GaugeClass6.cj ω⁻¹ (A x)

theorem sc_sc (a b : K) (M : Matrix (Fin 2) (Fin 2) K) : sc a (sc b M) = sc (a * b) M := by
  simp only [sc, ← Matrix.mul_assoc, dg_mul_dg]

theorem cj_cj {a b : K} (M : Matrix (Fin 2) (Fin 2) K) :
    cj a (cj b M) = cj (a * b) M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cj, mul_dg_apply, dg_mul_apply] <;> ring

/-- With `ω³ = 1`, invariance under `ω I` and conjugation by `diag(1, ω)` (as constant
stabilizers in the sense of `GaugeClass5.IsStab`) gives `SigmaInv`. -/
theorem sigmaInv_of_isStab {A : X → Matrix (Fin 2) (Fin 2) K} {ω : K} (hω : ω ^ 3 = 1)
    (hS : IsStab A ω ω 1 1) (hC : IsStab A 1 ω 1 ω⁻¹) : SigmaInv A ω := by
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
  have hinv : ω⁻¹ = ω * ω := by
    field_simp
    linear_combination -hω
  have hS' : ∀ x, ∃ y, A y = sc ω (A x) := fun x ↦ by
    obtain ⟨y, hy⟩ := hS x; exact ⟨y, by rw [hy, dg_one_one, Matrix.mul_one]; rfl⟩
  have hC' : ∀ x, ∃ y, A y = cj ω (A x) := fun x ↦ by
    obtain ⟨y, hy⟩ := hC x; exact ⟨y, hy⟩
  refine ⟨hS', fun x ↦ ?_, hC', fun x ↦ ?_⟩
  · obtain ⟨y₁, h₁⟩ := hS' x
    obtain ⟨y₂, h₂⟩ := hS' y₁
    exact ⟨y₂, by rw [h₂, h₁, sc_sc, hinv]⟩
  · obtain ⟨y₁, h₁⟩ := hC' x
    obtain ⟨y₂, h₂⟩ := hC' y₁
    exact ⟨y₂, by rw [h₂, h₁, cj_cj, hinv]⟩

/-! ### Equivariance of the local map -/

section Equivariance

variable {A : X → Matrix (Fin 2) (Fin 2) K} {R : Triple X → Triple X}
  (hR : ∀ q q', LocalEquation A q q' ↔ q' = R q) {ω : K} (hω : ω ≠ 0) (hSig : SigmaInv A ω)
include hR hω hSig

/-- `G1` with `l = ω`: the local map commutes with the move. -/
theorem localMap_g1 (x y z x' : X) (hx : A x' = sc ω (A x)) :
    A (R (x', y, z)).1 = sc ω (A (R (x, y, z)).1) ∧
      A (R (x', y, z)).2.1 = cj ω (A (R (x, y, z)).2.1) ∧
      A (R (x', y, z)).2.2 = cj ω (A (R (x, y, z)).2.2) := by
  obtain ⟨u', hu⟩ := hSig.sc (R (x, y, z)).1
  obtain ⟨v', hv⟩ := hSig.cj (R (x, y, z)).2.1
  obtain ⟨w', hw⟩ := hSig.cj (R (x, y, z)).2.2
  have h := localEquation_g1 A hω ((hR _ _).2 rfl) hx hu hv hw
  rw [← (hR _ _).1 h]
  exact ⟨hu, hv, hw⟩

/-- `G2` with `l = ω`. -/
theorem localMap_g2 (x y z x' z' : X) (hx : A x' = cj ω (A x)) (hz : A z' = cj ω⁻¹ (A z)) :
    A (R (x', y, z')).1 = cj ω (A (R (x, y, z)).1) ∧
      A (R (x', y, z')).2.1 = A (R (x, y, z)).2.1 ∧
      A (R (x', y, z')).2.2 = cj ω⁻¹ (A (R (x, y, z)).2.2) := by
  obtain ⟨u', hu⟩ := hSig.cj (R (x, y, z)).1
  obtain ⟨w', hw⟩ := hSig.cj' (R (x, y, z)).2.2
  have h := localEquation_g2 A hω ((hR _ _).2 rfl) hx hz hu hw
  rw [← (hR _ _).1 h]
  exact ⟨hu, rfl, hw⟩

/-- `G3` with `l = ω`. -/
theorem localMap_g3 (x y z y' z' : X) (hy : A y' = sc ω (A y)) (hz : A z' = cj ω (A z)) :
    A (R (x, y', z')).1 = cj ω⁻¹ (A (R (x, y, z)).1) ∧
      A (R (x, y', z')).2.1 = sc ω (A (R (x, y, z)).2.1) ∧
      A (R (x, y', z')).2.2 = A (R (x, y, z)).2.2 := by
  obtain ⟨u', hu⟩ := hSig.cj' (R (x, y, z)).1
  obtain ⟨v', hv⟩ := hSig.sc (R (x, y, z)).2.1
  have h := localEquation_g3 A hω ((hR _ _).2 rfl) hy hz hu hv
  rw [← (hR _ _).1 h]
  exact ⟨hu, hv, rfl⟩

/-- `G4` with `l = ω`. -/
theorem localMap_g4 (x y z y' z' : X) (hy : A y' = cj ω (A y)) (hz : A z' = cj ω (A z)) :
    A (R (x, y', z')).1 = A (R (x, y, z)).1 ∧
      A (R (x, y', z')).2.1 = cj ω (A (R (x, y, z)).2.1) ∧
      A (R (x, y', z')).2.2 = cj ω (A (R (x, y, z)).2.2) := by
  obtain ⟨v', hv⟩ := hSig.cj (R (x, y, z)).2.1
  obtain ⟨w', hw⟩ := hSig.cj (R (x, y, z)).2.2
  have h := localEquation_g4 A hω ((hR _ _).2 rfl) hy hz hv hw
  rw [← (hR _ _).1 h]
  exact ⟨rfl, hv, hw⟩

/-- `G5` with `l = ω`. -/
theorem localMap_g5 (x y z z' : X) (hz : A z' = sc ω (A z)) :
    A (R (x, y, z')).1 = cj ω (A (R (x, y, z)).1) ∧
      A (R (x, y, z')).2.1 = cj ω (A (R (x, y, z)).2.1) ∧
      A (R (x, y, z')).2.2 = sc ω (A (R (x, y, z)).2.2) := by
  obtain ⟨u', hu⟩ := hSig.cj (R (x, y, z)).1
  obtain ⟨v', hv⟩ := hSig.cj (R (x, y, z)).2.1
  obtain ⟨w', hw⟩ := hSig.sc (R (x, y, z)).2.2
  have h := localEquation_g5 A hω ((hR _ _).2 rfl) hz hu hv hw
  rw [← (hR _ _).1 h]
  exact ⟨hu, hv, hw⟩

end Equivariance

/-! ### The residual global gauge -/

/-- First one-parameter subgroup of `Gauge6` moving every block inside `T_Σ`. -/
def h1 (l : Kˣ) : Gauge6 K := (![1, 1, l⁻¹, l], ![l⁻¹, l, 1, 1])

/-- Second one-parameter subgroup of `Gauge6` moving every block inside `T_Σ`. -/
def h2 (l : Kˣ) : Gauge6 K := (![l⁻¹, l⁻¹, 1, l], ![l⁻¹, 1, l, l])

theorem act6_h1 (l : Kˣ) (s : Blocks K) :
    act6 (h1 l) s = ![s 0, sc ((l⁻¹ : Kˣ) : K) (s 1), sc (l : K) (cj (l : K) (s 2)),
      sc (l : K) (cj ((l⁻¹ : Kˣ) : K) (s 3)), sc ((l⁻¹ : Kˣ) : K) (s 4), s 5] := by
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [act6, h1, sc, cj, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;> (try field_simp) <;> first | ring | simp

theorem act6_h2 (l : Kˣ) (s : Blocks K) :
    act6 (h2 l) s = ![sc ((l⁻¹ : Kˣ) : K) (s 0), cj ((l⁻¹ : Kˣ) : K) (s 1), sc (l : K) (cj ((l⁻¹ : Kˣ) : K) (s 2)),
      sc (l : K) (cj ((l⁻¹ : Kˣ) : K) (s 3)), cj ((l⁻¹ : Kˣ) : K) (s 4), sc ((l⁻¹ : Kˣ) : K) (s 5)] := by
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [act6, h2, sc, cj, dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.diagonal] <;> (try field_simp) <;> first | ring | simp

/-- For a `Σ₃`-invariant family the two residual generators with `l = ω` keep `A(X)⁶`. -/
theorem act6_h_mem {A : X → Matrix (Fin 2) (Fin 2) K} {ω : Kˣ} (hSig : SigmaInv A (ω : K))
    {s : Blocks K} (hs : ∀ k, ∃ x, s k = A x) :
    (∀ k, ∃ x, act6 (h1 ω) s k = A x) ∧ (∀ k, ∃ x, act6 (h2 ω) s k = A x) := by
  have hsc : ∀ M, (∃ x, M = A x) → ∃ x, sc (ω : K) M = A x := by
    rintro M ⟨x, rfl⟩; obtain ⟨y, hy⟩ := hSig.sc x; exact ⟨y, hy.symm⟩
  have hsc' : ∀ M, (∃ x, M = A x) → ∃ x, sc ((ω⁻¹ : Kˣ) : K) M = A x := by
    rintro M ⟨x, rfl⟩; obtain ⟨y, hy⟩ := hSig.sc' x; exact ⟨y, by simpa using hy.symm⟩
  have hcj : ∀ M, (∃ x, M = A x) → ∃ x, cj (ω : K) M = A x := by
    rintro M ⟨x, rfl⟩; obtain ⟨y, hy⟩ := hSig.cj x; exact ⟨y, hy.symm⟩
  have hcj' : ∀ M, (∃ x, M = A x) → ∃ x, cj ((ω⁻¹ : Kˣ) : K) M = A x := by
    rintro M ⟨x, rfl⟩; obtain ⟨y, hy⟩ := hSig.cj' x; exact ⟨y, by simpa using hy.symm⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [act6_h1]
    fin_cases k
    · exact hs 0
    · exact hsc' _ (hs 1)
    · exact hsc _ (hcj _ (hs 2))
    · exact hsc _ (hcj' _ (hs 3))
    · exact hsc' _ (hs 4)
    · exact hs 5
  · rw [act6_h2]
    fin_cases k
    · exact hsc' _ (hs 0)
    · exact hcj' _ (hs 1)
    · exact hsc _ (hcj' _ (hs 2))
    · exact hsc _ (hcj' _ (hs 3))
    · exact hcj' _ (hs 4)
    · exact hsc' _ (hs 5)

/-- The residual elements are nontrivial for `ω ≠ 1`. -/
theorem h1_ne_one {ω : Kˣ} (hω : ω ≠ 1) : h1 ω ≠ 1 := by
  intro h
  have := congrFun (congrArg Prod.snd h) 1
  exact hω (by simpa [h1] using this)

theorem h2_ne_one {ω : Kˣ} (hω : ω ≠ 1) : h2 ω ≠ 1 := by
  intro h
  have := congrFun (congrArg Prod.snd h) 2
  exact hω (by simpa [h2] using this)

end IntegrableSystems.Simplex.GaugeClass6
