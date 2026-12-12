module

public import IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
public import IntegrableSystems.Simplex.YBSubquotient.Criterion
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Open Problem 5: the formal-series family at the exceptional value `ρ = 1`

For a field `k` with `(2 : k) ≠ 0`, let `S = k[[t]]` (`PowerSeries k`), `K = Frac(S)`, and
`X = S³`, with the normalized `2 × 2` block

    A(a, b, c) = [[1 + t a, t b], [t c, 1 + t a]].

For general `ρ ≠ 1` in `[[1 + t a, t b], [t c, 1 + ρ t a]]`, the local map fails the tetrahedron
equation at order `t⁴` with leading defect `t⁴ (ρ - 1) (ρ + 1)⁻² (0, -1, 1, 1, -1, 0)`
(`TrackT/FormalNeighborhoodCounterexample.lean` proves the failure at `ρ = 2`).

This file resolves the exceptional value `ρ = 1` positively over **every** field `k` with
`(2 : k) ≠ 0`:

1. **Global two-sided local iff (`field_local_iff`, `field_local_input_iff`, `map_bijective`):**
   At `ρ = 1` the diagonal linearization has determinant `-2 ≠ 0`, so the coefficientwise
   contraction (`FormalSeriesFixedPoint`) yields mutually inverse total maps `map h2` and
   `invMap h2` on `Triple (BlockParameters k)` satisfying the exact local matrix equation over `K`
   for all inputs and outputs.
2. **Exact determinant conservation (`det_eq_of_localEquation_eq_diag`, `map_det_eq`):**
   Whenever six `2 × 2` blocks over a field have equal nonzero diagonal entries (`M 1 1 = M 0 0 ≠ 0`)
   and satisfy the local Yang–Baxter equation, the three determinants are individually preserved:
   `det U = det X`, `det V = det Y`, `det W = det Z` (from the `(0,1;0,1)` and `(1,2;1,2)` minors
   and the total determinant). Hence `map h2` descends along `π(x) = det(fieldBlock x)` to the
   identity Yang–Baxter map `id` (`descendsRight_det`).
3. **Fibre left-rigidity along `det` (`fibreLeftRigidAt_det`):**
   If `fieldBlock y = diag(α, β) * fieldBlock x` and `det(fieldBlock y) = det(fieldBlock x)`, then
   equal diagonals force `α = β`, equal determinants force `α² = 1`, and the constant term
   `1 + t a ≡ 1 (mod t)` rules out `α = -1` since `(2 : k) ≠ 0`; hence `α = β = 1`.
4. **Tetrahedron equation (`isTetrahedronMap`, `isTetrahedronMap_rat`):**
   Every block has constant term `1` on the diagonal and in its determinant, so `Omega6` holds at
   every state. Instantiating `YBSubquotient.paths_eq_of_isYangBaxterMap_right` with `π = det` and
   `Y = id` proves `IsTetrahedronMap (map h2)` over every field `k` of characteristic `≠ 2`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.FormalRhoOne

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GaugeClass
open IntegrableSystems.Simplex.GaugeClass2
open IntegrableSystems.Simplex.YBSubquotient

/-! ### General determinant conservation for equal-diagonal `2 × 2` blocks -/

section EqualDiagDet

variable {K : Type*} [Field K]

private theorem emb12_det (M : Matrix (Fin 2) (Fin 2) K) : (emb12 M).det = M.det := by
  simp [emb12, Matrix.det_fin_three, Matrix.det_fin_two]

private theorem emb13_det (M : Matrix (Fin 2) (Fin 2) K) : (emb13 M).det = M.det := by
  simp [emb13, Matrix.det_fin_three, Matrix.det_fin_two]

private theorem emb23_det (M : Matrix (Fin 2) (Fin 2) K) : (emb23 M).det = M.det := by
  simp [emb23, Matrix.det_fin_three, Matrix.det_fin_two]

/-- **Determinant conservation for equal-diagonal blocks:** if six `2 × 2` matrices over a field
have equal diagonal entries (`M 1 1 = M 0 0`), with the input diagonals and outer determinants
nonzero, and satisfy `emb12 U * emb13 V * emb23 W = emb23 Z * emb13 Y * emb12 X`, then
`U.det = X.det`, `V.det = Y.det`, and `W.det = Z.det`. -/
theorem det_eq_of_localEquation_eq_diag {U V W X Y Z : Matrix (Fin 2) (Fin 2) K}
    (hU : U 1 1 = U 0 0) (hV : V 1 1 = V 0 0) (hW : W 1 1 = W 0 0)
    (hX : X 1 1 = X 0 0) (hY : Y 1 1 = Y 0 0) (hZ : Z 1 1 = Z 0 0)
    (hX0 : X 0 0 ≠ 0) (hY0 : Y 0 0 ≠ 0) (hZ0 : Z 0 0 ≠ 0)
    (hXd : X.det ≠ 0) (hZd : Z.det ≠ 0)
    (h : emb12 U * emb13 V * emb23 W = emb23 Z * emb13 Y * emb12 X) :
    U.det = X.det ∧ V.det = Y.det ∧ W.det = Z.det := by
  set L := emb12 U * emb13 V * emb23 W
  set R := emb23 Z * emb13 Y * emb12 X
  have e : ∀ i j, L i j = R i j := fun i j ↦ congrFun (congrFun h i) j
  have hL00 : L 0 0 = U 0 0 * V 0 0 := by
    simp [L, emb12, emb13, emb23]
  have hR00 : R 0 0 = X 0 0 * Y 0 0 := by
    simp [R, emb12, emb13, emb23]; ring
  have hL22 : L 2 2 = V 0 0 * W 0 0 := by
    simp [L, emb12, emb13, emb23, hV, hW]
  have hR22 : R 2 2 = Y 0 0 * Z 0 0 := by
    simp [R, emb12, emb13, emb23, hY, hZ]; ring
  have h00 : U 0 0 * V 0 0 = X 0 0 * Y 0 0 := by rw [← hL00, ← hR00, e 0 0]
  have h22 : V 0 0 * W 0 0 = Y 0 0 * Z 0 0 := by rw [← hL22, ← hR22, e 2 2]
  have hL_m01 : L 0 0 * L 1 1 - L 0 1 * L 1 0 = V 0 0 * W 0 0 * U.det := by
    simp [L, emb12, emb13, emb23, Matrix.det_fin_two, hU, hV, hW]
    ring
  have hR_m01 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = Y 0 0 * Z 0 0 * X.det := by
    simp [R, emb12, emb13, emb23, Matrix.det_fin_two, hX, hY, hZ]
    ring
  have hL_m12 : L 1 1 * L 2 2 - L 1 2 * L 2 1 = U 0 0 * V 0 0 * W.det := by
    simp [L, emb12, emb13, emb23, Matrix.det_fin_two, hU, hV, hW]
    ring
  have hR_m12 : R 1 1 * R 2 2 - R 1 2 * R 2 1 = X 0 0 * Y 0 0 * Z.det := by
    simp [R, emb12, emb13, emb23, Matrix.det_fin_two, hX, hY, hZ]
    ring
  have hdetU : U.det = X.det := by
    have hm : V 0 0 * W 0 0 * U.det = Y 0 0 * Z 0 0 * X.det := by
      rw [← hL_m01, ← hR_m01, e 0 0, e 1 1, e 0 1, e 1 0]
    rw [h22] at hm
    exact mul_left_cancel₀ (mul_ne_zero hY0 hZ0) hm
  have hdetW : W.det = Z.det := by
    have hm : U 0 0 * V 0 0 * W.det = X 0 0 * Y 0 0 * Z.det := by
      rw [← hL_m12, ← hR_m12, e 1 1, e 2 2, e 1 2, e 2 1]
    rw [h00] at hm
    exact mul_left_cancel₀ (mul_ne_zero hX0 hY0) hm
  have hdetAll : U.det * V.det * W.det = X.det * Y.det * Z.det := by
    have hd := congrArg Matrix.det h
    simp only [L, R, Matrix.det_mul, emb12_det, emb13_det, emb23_det] at hd
    linear_combination hd
  have hdetV : V.det = Y.det := by
    rw [hdetU, hdetW] at hdetAll
    have h1 : X.det * V.det = X.det * Y.det := mul_right_cancel₀ hZd hdetAll
    exact mul_left_cancel₀ hXd h1
  exact ⟨hdetU, hdetV, hdetW⟩

end EqualDiagDet

/-! ### Formal power series contraction at `ρ = 1` over any field of characteristic `≠ 2` -/

section Contraction

variable {k : Type*} [Field k]

abbrev Series (k : Type*) [Field k] := PowerSeries k
abbrev Parameters (k : Type*) [Field k] := Fin 9 → Series k
abbrev BlockParameters (k : Type*) [Field k] := Fin 3 → Series k
abbrev Matrix3 (k : Type*) [Field k] := Matrix (Fin 3) (Fin 3) (Series k)

/-- The formal-series block at `ρ = 1`: `[[1 + t a, t b], [t c, 1 + t a]]`. -/
def block (x : BlockParameters k) : Matrix (Fin 2) (Fin 2) (Series k) :=
  !![1 + X * x 0, X * x 1; X * x 2, 1 + X * x 0]

def first (v : Parameters k) : Matrix3 k := !![v 0, v 1, 0; v 2, v 0, 0; 0, 0, 0]
def second (v : Parameters k) : Matrix3 k := !![v 3, 0, v 4; 0, 0, 0; v 5, 0, v 3]
def third (v : Parameters k) : Matrix3 k := !![0, 0, 0; 0, v 6, v 7; 0, v 8, v 6]

def linear (v : Parameters k) : Matrix3 k := first v + second v + third v

/-- Inverse of the first-order linearization at `ρ = 1` (valid whenever `(2 : k) ≠ 0`). -/
def inverseLinear (m : Matrix3 k) : Parameters k :=
  let inv2 : Series k := C (2 : k)⁻¹
  ![inv2 * (m 0 0 + m 1 1 - m 2 2), m 0 1, m 1 0,
    inv2 * (m 0 0 - m 1 1 + m 2 2), m 0 2, m 2 0,
    inv2 * (-m 0 0 + m 1 1 + m 2 2), m 1 2, m 2 1]

private theorem C_inv_two_mul_two (h2 : (2 : k) ≠ 0) :
    (C (2 : k)⁻¹ : Series k) * 2 = 1 := by
  have h2C : (2 : Series k) = C (2 : k) := by rw [map_ofNat]
  rw [h2C, ← map_mul, inv_mul_cancel₀ h2, map_one]

theorem inverseLinear_linear (h2 : (2 : k) ≠ 0) (v : Parameters k) :
    inverseLinear (linear v) = v := by
  have hinv := C_inv_two_mul_two h2
  funext i
  fin_cases i <;> simp [inverseLinear, linear, first, second, third]
  · linear_combination (v 0) * hinv
  · linear_combination (v 3) * hinv
  · linear_combination (v 6) * hinv

theorem linear_inverseLinear (h2 : (2 : k) ≠ 0) (m : Matrix3 k) :
    linear (inverseLinear m) = m := by
  have hinv := C_inv_two_mul_two h2
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inverseLinear, linear, first, second, third]
  · linear_combination (m 0 0) * hinv
  · linear_combination (m 1 1) * hinv
  · linear_combination (m 2 2) * hinv

theorem linear_injective (h2 : (2 : k) ≠ 0) : Function.Injective (linear (k := k)) :=
  fun _ _ h ↦ by simpa only [inverseLinear_linear h2] using congrArg inverseLinear h

def quadraticForward (v : Parameters k) : Matrix3 k :=
  first v * second v + first v * third v + second v * third v

def quadraticReverse (v : Parameters k) : Matrix3 k :=
  third v * second v + third v * first v + second v * first v

def cubicForward (v : Parameters k) : Matrix3 k := first v * second v * third v

def cubicReverse (v : Parameters k) : Matrix3 k := third v * second v * first v

/-- Forward contraction step for outputs `p` given inputs `q`. -/
def nonlinear (q p : Parameters k) : Parameters k :=
  inverseLinear (quadraticReverse q - quadraticForward p +
    (X : Series k) • (cubicReverse q - cubicForward p))

def step (q p : Parameters k) : Parameters k := fun i ↦ q i + X * nonlinear q p i

/-- Reverse contraction step for inputs `q` given outputs `p`. -/
def nonlinearRev (p q : Parameters k) : Parameters k :=
  inverseLinear (quadraticForward p - quadraticReverse q +
    (X : Series k) • (cubicForward p - cubicReverse q))

def stepRev (p q : Parameters k) : Parameters k := fun i ↦ p i + X * nonlinearRev p q i

theorem nonlinear_preservesPrefix (q : Parameters k) : PreservesPrefix (nonlinear q) := by
  intro n u v h i
  change CoeffEq n _ _
  fin_cases i <;>
    simp [nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third]
  all_goals gcongr
  all_goals first | exact CoeffEq.refl _ _ | exact h _

theorem step_raisesPrefix (q : Parameters k) : RaisesPrefix (step q) :=
  raisesPrefix_X_mul q (nonlinear q) (nonlinear_preservesPrefix q)

theorem nonlinearRev_preservesPrefix (p : Parameters k) : PreservesPrefix (nonlinearRev p) := by
  intro n u v h i
  change CoeffEq n _ _
  fin_cases i <;>
    simp [nonlinearRev, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third]
  all_goals gcongr
  all_goals first | exact CoeffEq.refl _ _ | exact h _

theorem stepRev_raisesPrefix (p : Parameters k) : RaisesPrefix (stepRev p) :=
  raisesPrefix_X_mul p (nonlinearRev p) (nonlinearRev_preservesPrefix p)

def localLift (q : Parameters k) : Parameters k := fixedPoint (step q)
def localLiftRev (p : Parameters k) : Parameters k := fixedPoint (stepRev p)

theorem localLift_fixed (q : Parameters k) : step q (localLift q) = localLift q :=
  fixedPoint_eq (step q) (step_raisesPrefix q)

theorem localLift_unique (q p : Parameters k) (h : step q p = p) : p = localLift q :=
  fixedPoint_unique (step q) (step_raisesPrefix q) p h

theorem localLiftRev_fixed (p : Parameters k) : stepRev p (localLiftRev p) = localLiftRev p :=
  fixedPoint_eq (stepRev p) (stepRev_raisesPrefix p)

theorem localLiftRev_unique (p q : Parameters k) (h : stepRev p q = q) : q = localLiftRev p :=
  fixedPoint_unique (stepRev p) (stepRev_raisesPrefix p) q h

/-! ### Exact Lax realization over `S = k[[t]]` -/

def forward (p : Parameters k) : Matrix3 k :=
  (1 + (X : Series k) • first p) * (1 + (X : Series k) • second p) *
    (1 + (X : Series k) • third p)

def backward (q : Parameters k) : Matrix3 k :=
  (1 + (X : Series k) • third q) * (1 + (X : Series k) • second q) *
    (1 + (X : Series k) • first q)

theorem linear_add_smul (p q : Parameters k) (a : Series k) :
    linear (p + a • q) = linear p + a • linear q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [linear, first, second, third] <;> ring

private lemma linear_step (h2 : (2 : k) ≠ 0) (q p : Parameters k) :
    linear (step q p) = linear q + (X : Series k) •
      (quadraticReverse q - quadraticForward p +
        (X : Series k) • (cubicReverse q - cubicForward p)) := by
  change linear (q + (X : Series k) • nonlinear q p) = _
  rw [linear_add_smul, nonlinear, linear_inverseLinear h2]

private lemma linear_stepRev (h2 : (2 : k) ≠ 0) (p q : Parameters k) :
    linear (stepRev p q) = linear p + (X : Series k) •
      (quadraticForward p - quadraticReverse q +
        (X : Series k) • (cubicForward p - cubicReverse q)) := by
  change linear (p + (X : Series k) • nonlinearRev p q) = _
  rw [linear_add_smul, nonlinearRev, linear_inverseLinear h2]

theorem products_sub (q p : Parameters k) :
    forward p - backward q = (X : Series k) •
      (linear p - (linear q + (X : Series k) •
        (quadraticReverse q - quadraticForward p +
          (X : Series k) • (cubicReverse q - cubicForward p)))) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, linear, quadraticReverse, quadraticForward,
      cubicReverse, cubicForward, first, second, third, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ] <;> ring

theorem products_sub_rev (q p : Parameters k) :
    backward q - forward p = (X : Series k) •
      (linear q - (linear p + (X : Series k) •
        (quadraticForward p - quadraticReverse q +
          (X : Series k) • (cubicForward p - cubicReverse q)))) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, linear, quadraticReverse, quadraticForward,
      cubicReverse, cubicForward, first, second, third, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ] <;> ring

theorem forward_eq_backward_iff (h2 : (2 : k) ≠ 0) (q p : Parameters k) :
    forward p = backward q ↔ step q p = p := by
  rw [← sub_eq_zero, products_sub, ← linear_step h2]
  constructor
  · intro h
    apply Eq.symm
    apply linear_injective h2
    apply Matrix.ext
    intro i j
    have he : (X : Series k) * (linear p i j - linear (step q p) i j) = 0 :=
      congrFun (congrFun h i) j
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero)
  · intro h
    simp [h]

theorem forward_eq_backward_iff_rev (h2 : (2 : k) ≠ 0) (q p : Parameters k) :
    forward p = backward q ↔ stepRev p q = q := by
  rw [eq_comm, ← sub_eq_zero, products_sub_rev, ← linear_stepRev h2]
  constructor
  · intro h
    apply Eq.symm
    apply linear_injective h2
    apply Matrix.ext
    intro i j
    have he : (X : Series k) * (linear q i j - linear (stepRev p q) i j) = 0 :=
      congrFun (congrFun h i) j
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero)
  · intro h
    simp [h]

def pack (q : Triple (BlockParameters k)) : Parameters k :=
  ![q.1 0, q.1 1, q.1 2, q.2.1 0, q.2.1 1, q.2.1 2, q.2.2 0, q.2.2 1, q.2.2 2]

def unpack (p : Parameters k) : Triple (BlockParameters k) :=
  (![p 0, p 1, p 2], ![p 3, p 4, p 5], ![p 6, p 7, p 8])

@[simp] theorem pack_unpack (p : Parameters k) : pack (unpack p) = p := by
  funext i; fin_cases i <;> rfl

@[simp] theorem unpack_pack (q : Triple (BlockParameters k)) : unpack (pack q) = q := by
  rcases q with ⟨x, y, z⟩
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem emb_first (p : Parameters k) :
    emb12 (block (unpack p).1) = 1 + (X : Series k) • first p := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [emb12, block, unpack, first]

theorem emb_second (p : Parameters k) :
    emb13 (block (unpack p).2.1) = 1 + (X : Series k) • second p := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [emb13, block, unpack, second]

theorem emb_third (p : Parameters k) :
    emb23 (block (unpack p).2.2) = 1 + (X : Series k) • third p := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [emb23, block, unpack, third]

theorem localEquation_packed (q p : Triple (BlockParameters k)) :
    LocalEquation (block (k := k)) q p ↔ forward (pack p) = backward (pack q) := by
  have hu : ∀ q' p' : Parameters k,
      LocalEquation (block (k := k)) (unpack q') (unpack p') ↔ forward p' = backward q' := by
    intro q' p'
    simp only [LocalEquation, emb_first, emb_second, emb_third, forward, backward]
  simpa only [unpack_pack] using hu (pack q) (pack p)

/-- The forward local map on triples of formal-series labels at `ρ = 1`. -/
def map (q : Triple (BlockParameters k)) : Triple (BlockParameters k) :=
  unpack (localLift (pack q))

/-- The inverse local map on triples of formal-series labels at `ρ = 1`. -/
def invMap (p : Triple (BlockParameters k)) : Triple (BlockParameters k) :=
  unpack (localLiftRev (pack p))

/-- Global local output uniqueness over `S = k[[t]]`. -/
theorem local_iff (h2 : (2 : k) ≠ 0) (q p : Triple (BlockParameters k)) :
    LocalEquation (block (k := k)) q p ↔ p = map q := by
  rw [localEquation_packed, forward_eq_backward_iff h2]
  constructor
  · intro h
    simpa only [unpack_pack, map] using congrArg unpack (localLift_unique (pack q) (pack p) h)
  · rintro rfl
    simpa only [map, pack_unpack] using localLift_fixed (pack q)

/-- Global local input uniqueness over `S = k[[t]]`. -/
theorem local_input_iff (h2 : (2 : k) ≠ 0) (q p : Triple (BlockParameters k)) :
    LocalEquation (block (k := k)) q p ↔ q = invMap p := by
  rw [localEquation_packed, forward_eq_backward_iff_rev h2]
  constructor
  · intro h
    simpa only [unpack_pack, invMap] using congrArg unpack (localLiftRev_unique (pack p) (pack q) h)
  · rintro rfl
    simpa only [invMap, pack_unpack] using localLiftRev_fixed (pack p)

theorem invMap_map (h2 : (2 : k) ≠ 0) (q : Triple (BlockParameters k)) :
    invMap (map q) = q :=
  ((local_input_iff h2 q (map q)).mp ((local_iff h2 q (map q)).mpr rfl)).symm

theorem map_invMap (h2 : (2 : k) ≠ 0) (p : Triple (BlockParameters k)) :
    map (invMap p) = p :=
  ((local_iff h2 (invMap p) p).mp ((local_input_iff h2 (invMap p) p).mpr rfl)).symm

/-- `map` is a bijection on `(k[[t]]³)³` whenever `(2 : k) ≠ 0`. -/
theorem map_bijective (h2 : (2 : k) ≠ 0) : Function.Bijective (map (k := k)) :=
  Function.bijective_iff_has_inverse.mpr ⟨invMap, invMap_map h2, map_invMap h2⟩

/-! ### Field-valued embedding into `K = Frac(k[[t]])` -/

abbrev CoeffField (k : Type*) [Field k] := FractionRing (Series k)
abbrev embedding (k : Type*) [Field k] : Series k →+* CoeffField k :=
  algebraMap (Series k) (CoeffField k)

/-- The `ρ = 1` formal block over the field `K = Frac(k[[t]])`. -/
def fieldBlock (x : BlockParameters k) : Matrix (Fin 2) (Fin 2) (CoeffField k) :=
  (block x).map (embedding k)

theorem block_det_constantCoeff (x : BlockParameters k) :
    constantCoeff (block x).det = 1 := by
  simp [block, Matrix.det_fin_two]

theorem block_00_constantCoeff (x : BlockParameters k) :
    constantCoeff (block x 0 0) = 1 := by
  simp [block]

theorem fieldBlock_det_ne_zero (x : BlockParameters k) : (fieldBlock x).det ≠ 0 := by
  intro h
  have hd : (block x).det = 0 := (IsFractionRing.injective (Series k) (CoeffField k))
    (by simpa [fieldBlock, RingHom.map_det] using h)
  have he := congrArg constantCoeff hd
  rw [block_det_constantCoeff, map_zero] at he
  exact one_ne_zero he

theorem fieldBlock_00_ne_zero (x : BlockParameters k) : fieldBlock x 0 0 ≠ 0 := by
  intro h
  have h0 : block x 0 0 = 0 := (IsFractionRing.injective (Series k) (CoeffField k))
    (by simpa [fieldBlock] using h)
  have he := congrArg constantCoeff h0
  rw [block_00_constantCoeff, map_zero] at he
  exact one_ne_zero he

theorem fieldBlock_eq_diag (x : BlockParameters k) : fieldBlock x 1 1 = fieldBlock x 0 0 := rfl

private theorem embedding_emb12 (m : Matrix (Fin 2) (Fin 2) (Series k)) :
    (emb12 m).map (embedding k) = emb12 (m.map (embedding k)) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [emb12, Matrix.map_apply]

private theorem embedding_emb13 (m : Matrix (Fin 2) (Fin 2) (Series k)) :
    (emb13 m).map (embedding k) = emb13 (m.map (embedding k)) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [emb13, Matrix.map_apply]

private theorem embedding_emb23 (m : Matrix (Fin 2) (Fin 2) (Series k)) :
    (emb23 m).map (embedding k) = emb23 (m.map (embedding k)) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [emb23, Matrix.map_apply]

theorem field_localEquation_iff (q p : Triple (BlockParameters k)) :
    LocalEquation (fieldBlock (k := k)) q p ↔ LocalEquation (block (k := k)) q p := by
  have hm : Function.Injective (fun m : Matrix3 k ↦ m.map (embedding k)) := by
    intro m n h
    apply Matrix.ext; intro i j
    exact IsFractionRing.injective (Series k) (CoeffField k) (congrFun (congrFun h i) j)
  unfold LocalEquation fieldBlock
  rw [← embedding_emb12, ← embedding_emb13, ← embedding_emb23,
    ← embedding_emb23, ← embedding_emb13, ← embedding_emb12,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  exact hm.eq_iff

/-- Exact global local output uniqueness over `K = Frac(k[[t]])`. -/
theorem field_local_iff (h2 : (2 : k) ≠ 0) (q p : Triple (BlockParameters k)) :
    LocalEquation (fieldBlock (k := k)) q p ↔ p = map q :=
  (field_localEquation_iff q p).trans (local_iff h2 q p)

/-- Exact global local input uniqueness over `K = Frac(k[[t]])`. -/
theorem field_local_input_iff (h2 : (2 : k) ≠ 0) (q p : Triple (BlockParameters k)) :
    LocalEquation (fieldBlock (k := k)) q p ↔ q = invMap p :=
  (field_localEquation_iff q p).trans (local_input_iff h2 q p)

/-! ### Yang–Baxter subquotient verification and proof of the tetrahedron equation -/

/-- Every local call of `map` preserves all three block determinants individually. -/
theorem map_det_eq (h2 : (2 : k) ≠ 0) (q : Triple (BlockParameters k)) :
    (fieldBlock (map q).1).det = (fieldBlock q.1).det ∧
    (fieldBlock (map q).2.1).det = (fieldBlock q.2.1).det ∧
    (fieldBlock (map q).2.2).det = (fieldBlock q.2.2).det := by
  have hloc : LocalEquation (fieldBlock (k := k)) q (map q) := (field_local_iff h2 q (map q)).mpr rfl
  exact det_eq_of_localEquation_eq_diag
    (fieldBlock_eq_diag _) (fieldBlock_eq_diag _) (fieldBlock_eq_diag _)
    (fieldBlock_eq_diag _) (fieldBlock_eq_diag _) (fieldBlock_eq_diag _)
    (fieldBlock_00_ne_zero _) (fieldBlock_00_ne_zero _) (fieldBlock_00_ne_zero _)
    (fieldBlock_det_ne_zero _) (fieldBlock_det_ne_zero _) hloc

/-- Slots `(2, 3)` of `map` descend along `π(x) = det(fieldBlock x)` to the identity pair map. -/
theorem descendsRight_det (h2 : (2 : k) ≠ 0) :
    DescendsRight (map (k := k)) (fun _ ↦ True) (fun x ↦ (fieldBlock x).det) id := by
  intro q _
  obtain ⟨-, h2', h3'⟩ := map_det_eq h2 q
  exact ⟨h2', h3'⟩

/-- The identity pair map is a Yang–Baxter map. -/
theorem isYangBaxterMap_id {Z : Type*} : NSimplex.IsYangBaxterMap (id : Z × Z → Z × Z) := by
  intro z
  have hon : ∀ (i j : Fin 3) (w : Fin 3 → Z), onPair (id : Z × Z → Z × Z) i j w = w := by
    intro i j w
    funext r
    simp only [onPair, readPair, id_eq, Function.update_apply]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rfl
  simp [hon]

/-- **Fibre left-rigidity along `det`:** a left diagonal gauge move on `fieldBlock` preserving
`det` must be the identity when `(2 : k) ≠ 0`. -/
theorem fibreLeftRigidAt_det (h2 : (2 : k) ≠ 0) (x : BlockParameters k) :
    FibreLeftRigidAt (fieldBlock (k := k)) (fun p ↦ (fieldBlock p).det) x := by
  intro y α β hdet hmat
  dsimp only at hdet
  have h00 : fieldBlock y 0 0 = (α : CoeffField k) * fieldBlock x 0 0 := by
    have h := congrFun (congrFun hmat 0) 0
    simpa [dg, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11 : fieldBlock y 1 1 = (β : CoeffField k) * fieldBlock x 1 1 := by
    have h := congrFun (congrFun hmat 1) 1
    simpa [dg, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hαβ : (α : CoeffField k) = (β : CoeffField k) := by
    apply mul_right_cancel₀ (fieldBlock_00_ne_zero x)
    calc (α : CoeffField k) * fieldBlock x 0 0 = fieldBlock y 0 0 := h00.symm
      _ = fieldBlock y 1 1 := (fieldBlock_eq_diag y).symm
      _ = (β : CoeffField k) * fieldBlock x 1 1 := h11
      _ = (β : CoeffField k) * fieldBlock x 0 0 := by rw [fieldBlock_eq_diag x]
  have hsq : (α : CoeffField k) * (α : CoeffField k) = 1 := by
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_mul, hdet] at hd
    have hdg : (dg (α : CoeffField k) (β : CoeffField k)).det =
        (α : CoeffField k) * (β : CoeffField k) := by
      simp [dg, Matrix.det_fin_two]
    rw [hdg, ← hαβ] at hd
    exact mul_right_cancel₀ (fieldBlock_det_ne_zero x) (by linear_combination -hd)
  have hpm : (α : CoeffField k) = 1 ∨ (α : CoeffField k) = -1 := by
    have hfac : ((α : CoeffField k) - 1) * ((α : CoeffField k) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
  have hα1 : (α : CoeffField k) = 1 := by
    rcases hpm with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1, neg_one_mul] at h00
      have hser : block y 0 0 = -block x 0 0 :=
        IsFractionRing.injective (Series k) (CoeffField k) (by
          simpa [fieldBlock, map_neg] using h00)
      have hc := congrArg constantCoeff hser
      rw [map_neg, block_00_constantCoeff, block_00_constantCoeff] at hc
      exact h2 (by linear_combination hc)
  have hαu : α = 1 := Units.ext hα1
  have hβu : β = 1 := Units.ext (hαβ.symm.trans hα1)
  exact ⟨hαu, hβu⟩

/-- Every state of `fieldBlock` lies in `Omega6`. -/
theorem omega6_fieldBlock (s : State (BlockParameters k)) :
    Omega6 (labels (fieldBlock (k := k)) s) :=
  ⟨fun i ↦ fieldBlock_det_ne_zero (s i),
    fieldBlock_00_ne_zero (s 1), fieldBlock_00_ne_zero (s 1),
    fieldBlock_00_ne_zero (s 3), fieldBlock_00_ne_zero (s 3),
    fieldBlock_00_ne_zero (s 4), fieldBlock_00_ne_zero (s 4)⟩

/-- **Resolution of Open Problem 5 (`ρ = 1`):** over every field `k` with `(2 : k) ≠ 0`, the
formal-series family `A(a, b, c) = [[1 + t a, t b], [t c, 1 + t a]]` satisfies the full
functional tetrahedron equation globally on `(k[[t]]³)⁶`. -/
theorem isTetrahedronMap (h2 : (2 : k) ≠ 0) : IsTetrahedronMap (map (k := k)) := fun s ↦
  paths_eq_of_isYangBaxterMap_right (fieldBlock (k := k)) (map (k := k)) (fun _ ↦ True)
    (fun q _ q' ↦ field_local_iff h2 q q') id (descendsRight_det h2) isYangBaxterMap_id s
    (fun _ ↦ ⟨trivial, trivial⟩) (omega6_fieldBlock _) (fun _ ↦ fieldBlock_det_ne_zero _)
    (fibreLeftRigidAt_det h2 _) (fibreLeftRigidAt_det h2 _) (fibreLeftRigidAt_det h2 _)

/-- Corollary over `ℚ[[t]]`: the `ρ = 1` formal-series family is a bijective tetrahedron map. -/
theorem isTetrahedronMap_rat : IsTetrahedronMap (map (k := ℚ)) :=
  isTetrahedronMap (by norm_num)

end Contraction

end IntegrableSystems.Simplex.FormalRhoOne
