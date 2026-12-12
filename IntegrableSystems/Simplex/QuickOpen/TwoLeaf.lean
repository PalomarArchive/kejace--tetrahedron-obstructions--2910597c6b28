module

public import IntegrableSystems.Simplex.QuickOpen.Leaf
public import IntegrableSystems.Simplex.GaugeClass4.LocalGauge

/-!
# The reducible two-leaf family: leaves, leaf preservation and the local map

Write a `2 × 2` matrix as `M = [[a, b], [c, d]]`. The set

    X = {M | (d - 1) (d - 2) = 0, det M = d + 1}

is the union of two leaves, `{d = 1, det = 2}` and `{d = 2, det = 3}`. This file assumes `2 ≠ 0`
and `3 ≠ 0` in the field `K` where it is needed, and no other hypothesis on `K`.

*Labels.* A label is `(ℓ, (b, c)) : Lab K = Bool × (K × K)`. The flag `ℓ` is the leaf: `false` is
the leaf `d = 1`, `true` is the leaf `d = 2`. The block is

    blk (ℓ, (b, c)) = [[κ + b c / δ, b], [c, δ]],   (κ, δ) = (2, 1) for ℓ = false, (3/2, 2) for true.

`labEquiv` is the bijection `Lab K ≃ X K` (`blk_mem_X`, `exists_blk_eq`, `blk_injective`).

*One leaf equation.* `gblock κ δ (b, c) = [[κ + b c / δ, b], [c, δ]] = diag(κ, δ) · L₁(b / κ, c / δ)`,
where `L₁ = Leaf.block 1`. For three parameter pairs, the two triple products of the local equation
are `diag(κ₁ κ₂, δ₁ κ₃, δ₂ δ₃)` times the triple products of `L₁` at rescaled labels
(`mixed_forward`, `mixed_reverse`). So the equation with blocks of leaves `(1, 2, 3)` on both sides
is the local equation of `L₁` at rescaled labels (`mixed_iff`). The rescaling of the input
(`rinG`) and of the output (`routG`) are different.

*Leaf preservation* (`leaves_eq_of_localEquation`). In every solution of the local equation
`LocalEquation blk q q'`, the output has the same leaf as the input in each of the three slots.
The proof uses three of the diagonal identities `GaugeClass4.localEquation_diag`.

*The local map* (`localMap`, `Domain`, `local_iff`, `invMap`, `InvDomain`, `inverse_local_iff`).
For every input `q` in `Domain` (one guard polynomial in the coordinates, for each leaf triple),
a candidate output solves the local equation if and only if it is `localMap q`. For every output
`q'` in `InvDomain`, a candidate input solves the local equation if and only if it is `invMap q'`.
`localMap` keeps the leaf of each slot for every input (`leaves_localMap`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.TwoLeaf

open Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

variable {K : Type*} [Field K]

/-! ### One leaf with parameters `(κ, δ)` -/

/-- The block `[[κ + b c / δ, b], [c, δ]]`. It has `d = δ` and determinant `κ δ`. -/
def gblock (κ δ : K) (l : K × K) : Matrix (Fin 2) (Fin 2) K :=
  !![κ + l.1 * l.2 / δ, l.1; l.2, δ]

theorem gblock_det {κ δ : K} (hδ : δ ≠ 0) (l : K × K) : (gblock κ δ l).det = κ * δ := by
  simp only [gblock, Matrix.det_fin_two_of]
  field_simp
  ring

@[simp] theorem gblock_one_one (κ δ : K) (l : K × K) : gblock κ δ l 1 1 = δ := by
  simp [gblock]

/-- Exchange the two coordinates. -/
def swap (l : K × K) : K × K := (l.2, l.1)

theorem gblock_swap (κ δ : K) (l : K × K) : gblock κ δ (swap l) = (gblock κ δ l)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gblock, swap, mul_comm]

/-- Scale the two coordinates. -/
def sc (s t : K) (l : K × K) : K × K := (l.1 * s, l.2 * t)

section Mixed

variable (κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ : K)

/-- The rescaling of the input triple. -/
def rinG (q : Triple (K × K)) : Triple (K × K) :=
  (sc (1 / κ₁) (1 / δ₁) q.1, sc (1 / (κ₁ * κ₂)) (κ₁ / δ₂) q.2.1,
    sc (δ₂ / (κ₃ * δ₁)) (δ₁ / (δ₂ * δ₃)) q.2.2)

/-- The rescaling of the output triple. -/
def routG (q' : Triple (K × K)) : Triple (K × K) :=
  (sc (κ₃ / (κ₁ * κ₂)) (κ₂ / (δ₁ * κ₃)) q'.1, sc (δ₃ / κ₂) (1 / (δ₂ * δ₃)) q'.2.1,
    sc (1 / κ₃) (1 / δ₃) q'.2.2)

/-- The inverse of the rescaling of the output triple. -/
def routInvG (r : Triple (K × K)) : Triple (K × K) :=
  (sc (κ₁ * κ₂ / κ₃) (δ₁ * κ₃ / κ₂) r.1, sc (κ₂ / δ₃) (δ₂ * δ₃) r.2.1, sc κ₃ δ₃ r.2.2)

variable {κ₁ δ₁ κ₂ δ₂ κ₃ δ₃}

theorem routG_routInvG (hκ₁ : κ₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hκ₃ : κ₃ ≠ 0) (hδ₃ : δ₃ ≠ 0) (r : Triple (K × K)) :
    routG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ (routInvG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ r) = r := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := r
  simp only [routG, routInvG, sc, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp

theorem routInvG_routG (hκ₁ : κ₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hκ₃ : κ₃ ≠ 0) (hδ₃ : δ₃ ≠ 0) (q' : Triple (K × K)) :
    routInvG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ (routG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ q') = q' := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q'
  simp only [routG, routInvG, sc, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp

/-- The forward product of three leaves is a diagonal matrix times the forward product of `L₁` at
the rescaled output. -/
theorem mixed_forward (hκ₁ : κ₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hκ₃ : κ₃ ≠ 0) (hδ₃ : δ₃ ≠ 0) (q' : Triple (K × K)) :
    emb12 (gblock κ₁ δ₁ q'.1) * emb13 (gblock κ₂ δ₂ q'.2.1) * emb23 (gblock κ₃ δ₃ q'.2.2) =
      Matrix.diagonal ![κ₁ * κ₂, δ₁ * κ₃, δ₂ * δ₃] *
        Leaf.fwdMat 1 (routG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ q') := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gblock, Leaf.fwdMat, Leaf.forward, Leaf.fwd11, routG, sc, emb12, emb13, emb23,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

/-- The reverse product of three leaves is the same diagonal matrix times the reverse product of
`L₁` at the rescaled input. -/
theorem mixed_reverse (hκ₁ : κ₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hκ₃ : κ₃ ≠ 0) (hδ₃ : δ₃ ≠ 0) (q : Triple (K × K)) :
    emb23 (gblock κ₃ δ₃ q.2.2) * emb13 (gblock κ₂ δ₂ q.2.1) * emb12 (gblock κ₁ δ₁ q.1) =
      Matrix.diagonal ![κ₁ * κ₂, δ₁ * κ₃, δ₂ * δ₃] *
        Leaf.revMat 1 (rinG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ q) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gblock, Leaf.revMat, Leaf.reverse, Leaf.rev11, rinG, sc, emb12, emb13, emb23,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem diagonal_mul_cancel {d : Fin 3 → K} (hd : ∀ i, d i ≠ 0)
    {M N : Matrix (Fin 3) (Fin 3) K} : Matrix.diagonal d * M = Matrix.diagonal d * N ↔ M = N := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i j
  have hij := congrFun (congrFun h i) j
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul] at hij
  exact mul_left_cancel₀ (hd i) hij

/-- **The equation of three leaves is the equation of `L₁` at rescaled labels.** -/
theorem mixed_iff (hκ₁ : κ₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hκ₃ : κ₃ ≠ 0) (hδ₃ : δ₃ ≠ 0) (q q' : Triple (K × K)) :
    emb12 (gblock κ₁ δ₁ q'.1) * emb13 (gblock κ₂ δ₂ q'.2.1) * emb23 (gblock κ₃ δ₃ q'.2.2) =
        emb23 (gblock κ₃ δ₃ q.2.2) * emb13 (gblock κ₂ δ₂ q.2.1) * emb12 (gblock κ₁ δ₁ q.1) ↔
      LocalEquation (Leaf.block 1) (rinG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ q) (routG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ q') := by
  rw [mixed_forward hκ₁ hδ₁ hκ₂ hδ₂ hκ₃ hδ₃, mixed_reverse hκ₁ hδ₁ hκ₂ hδ₂ hκ₃ hδ₃,
    Leaf.localEquation_iff]
  refine diagonal_mul_cancel fun i ↦ ?_
  fin_cases i
  exacts [mul_ne_zero hκ₁ hκ₂, mul_ne_zero hδ₁ hκ₃, mul_ne_zero hδ₂ hδ₃]

end Mixed

/-! ### The two leaves -/

variable (K) in
/-- The parameter `κ` of a leaf: `2` on the leaf `d = 1`, `3/2` on the leaf `d = 2`. -/
def kap (ℓ : Bool) : K := cond ℓ (3 / 2) 2

variable (K) in
/-- The entry `d` of a leaf: `1` on the leaf `false`, `2` on the leaf `true`. -/
def del (ℓ : Bool) : K := cond ℓ 2 1

@[simp] theorem kap_false : kap K false = 2 := rfl
@[simp] theorem kap_true : kap K true = 3 / 2 := rfl
@[simp] theorem del_false : del K false = 1 := rfl
@[simp] theorem del_true : del K true = 2 := rfl

theorem del_ne_zero (h2 : (2 : K) ≠ 0) (ℓ : Bool) : del K ℓ ≠ 0 := by
  cases ℓ
  · exact one_ne_zero
  · exact h2

theorem kap_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ℓ : Bool) : kap K ℓ ≠ 0 := by
  cases ℓ
  · exact h2
  · exact div_ne_zero h3 h2

theorem kap_mul_del (h2 : (2 : K) ≠ 0) (ℓ : Bool) : kap K ℓ * del K ℓ = del K ℓ + 1 := by
  cases ℓ
  · simp only [kap_false, del_false]
    ring
  · simp only [kap_true, del_true]
    field_simp
    ring

theorem del_injective : Function.Injective (del K) := by
  intro a b h
  cases a <;> cases b <;> simp only [del_false, del_true] at h
  · rfl
  · exact absurd (by linear_combination -h : (1 : K) = 0) one_ne_zero
  · exact absurd (by linear_combination h : (1 : K) = 0) one_ne_zero
  · rfl

/-- A label of the two-leaf family: the leaf and the coordinates `(b, c)`. -/
abbrev Lab (K : Type*) := Bool × (K × K)

/-- The block of a label: `[[κ + b c / δ, b], [c, δ]]` with `(κ, δ)` the parameters of the leaf. -/
def blk (x : Lab K) : Matrix (Fin 2) (Fin 2) K := gblock (kap K x.1) (del K x.1) x.2

@[simp] theorem blk_one_one (x : Lab K) : blk x 1 1 = del K x.1 := gblock_one_one _ _ _

@[simp] theorem blk_zero_one (x : Lab K) : blk x 0 1 = x.2.1 := by simp [blk, gblock]

@[simp] theorem blk_one_zero (x : Lab K) : blk x 1 0 = x.2.2 := by simp [blk, gblock]

theorem blk_zero_zero (x : Lab K) :
    blk x 0 0 = kap K x.1 + x.2.1 * x.2.2 / del K x.1 := by simp [blk, gblock]

theorem blk_det (h2 : (2 : K) ≠ 0) (x : Lab K) : (blk x).det = del K x.1 + 1 := by
  rw [blk, gblock_det (del_ne_zero h2 _), kap_mul_del h2]

theorem blk_det_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) : (blk x).det ≠ 0 := by
  rw [blk, gblock_det (del_ne_zero h2 _)]
  exact mul_ne_zero (kap_ne_zero h2 h3 _) (del_ne_zero h2 _)

theorem blk_injective : Function.Injective (blk (K := K)) := by
  rintro ⟨ℓ, b, c⟩ ⟨ℓ', b', c'⟩ h
  have h11 := congrArg (fun M ↦ M 1 1) h
  have h01 := congrArg (fun M ↦ M 0 1) h
  have h10 := congrArg (fun M ↦ M 1 0) h
  simp only [blk_one_one, blk_zero_one, blk_one_zero] at h11 h01 h10
  rw [del_injective h11, h01, h10]

/-- The leaves of a triple of labels. -/
def leaves (q : Triple (Lab K)) : Triple Bool := (q.1.1, q.2.1.1, q.2.2.1)

/-- The coordinates of a triple of labels. -/
def coords (q : Triple (Lab K)) : Triple (K × K) := (q.1.2, q.2.1.2, q.2.2.2)

/-- The triple of labels with given leaves and coordinates. -/
def attach (σ : Triple Bool) (p : Triple (K × K)) : Triple (Lab K) :=
  ((σ.1, p.1), (σ.2.1, p.2.1), (σ.2.2, p.2.2))

omit [Field K] in
@[simp] theorem attach_leaves_coords (q : Triple (Lab K)) : attach (leaves q) (coords q) = q := rfl

omit [Field K] in
@[simp] theorem leaves_attach (σ : Triple Bool) (p : Triple (K × K)) : leaves (attach σ p) = σ :=
  rfl

omit [Field K] in
@[simp] theorem coords_attach (σ : Triple Bool) (p : Triple (K × K)) : coords (attach σ p) = p :=
  rfl

/-! ### Leaf preservation -/

/-- The three diagonal identities that involve only `d` and `det` fix the leaf of every slot. -/
theorem bool_leaves (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y z u v w : Bool}
    (e2 : del K y * del K z = del K v * del K w)
    (e4 : del K x * del K y * (del K z + 1) = del K u * del K v * (del K w + 1))
    (e5 : (del K x + 1) * (del K y + 1) * (del K z + 1) =
      (del K u + 1) * (del K v + 1) * (del K w + 1)) :
    u = x ∧ v = y ∧ w = z := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h3
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;>
    simp only [del_false, del_true] at e2 e4 e5 <;>
    first
    | exact ⟨rfl, rfl, rfl⟩
    | exact absurd (by linear_combination e2) h1
    | exact absurd (by linear_combination -e2) h1
    | exact absurd (by linear_combination e2) h2
    | exact absurd (by linear_combination -e2) h2
    | exact absurd (by linear_combination e2) h3
    | exact absurd (by linear_combination -e2) h3
    | exact absurd (by linear_combination e4) h1
    | exact absurd (by linear_combination -e4) h1
    | exact absurd (by linear_combination e4) h2
    | exact absurd (by linear_combination -e4) h2
    | exact absurd (by linear_combination e4) h3
    | exact absurd (by linear_combination -e4) h3
    | exact absurd (by linear_combination e4) h4
    | exact absurd (by linear_combination -e4) h4
    | exact absurd (by linear_combination e4) h6
    | exact absurd (by linear_combination -e4) h6
    | exact absurd (by linear_combination e5) h6
    | exact absurd (by linear_combination -e5) h6

/-- **Leaf preservation.** In every solution of the local equation, the output has the same leaf
as the input in each slot. -/
theorem leaves_eq_of_localEquation (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {q q' : Triple (Lab K)}
    (h : LocalEquation blk q q') : leaves q' = leaves q := by
  obtain ⟨-, e2, -, e4, e5⟩ := GaugeClass4.localEquation_diag blk h
  simp only [blk_one_one, blk_det h2] at e2 e4 e5
  obtain ⟨hu, hv, hw⟩ := bool_leaves h2 h3 e2 e4 e5
  exact Prod.ext hu (Prod.ext hv hw)

/-! ### The local map -/

/-- The rescaling of the input of a leaf triple. -/
def rin (σ : Triple Bool) : Triple (K × K) → Triple (K × K) :=
  rinG (kap K σ.1) (del K σ.1) (kap K σ.2.1) (del K σ.2.1) (kap K σ.2.2) (del K σ.2.2)

/-- The rescaling of the output of a leaf triple. -/
def rout (σ : Triple Bool) : Triple (K × K) → Triple (K × K) :=
  routG (kap K σ.1) (del K σ.1) (kap K σ.2.1) (del K σ.2.1) (kap K σ.2.2) (del K σ.2.2)

/-- The inverse of `rout`. -/
def routInv (σ : Triple Bool) : Triple (K × K) → Triple (K × K) :=
  routInvG (kap K σ.1) (del K σ.1) (kap K σ.2.1) (del K σ.2.1) (kap K σ.2.2) (del K σ.2.2)

theorem rout_routInv (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Triple Bool)
    (r : Triple (K × K)) : rout σ (routInv σ r) = r :=
  routG_routInvG (kap_ne_zero h2 h3 _) (del_ne_zero h2 _) (kap_ne_zero h2 h3 _)
    (del_ne_zero h2 _) (kap_ne_zero h2 h3 _) (del_ne_zero h2 _) r

theorem routInv_rout (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Triple Bool)
    (q' : Triple (K × K)) : routInv σ (rout σ q') = q' :=
  routInvG_routG (kap_ne_zero h2 h3 _) (del_ne_zero h2 _) (kap_ne_zero h2 h3 _)
    (del_ne_zero h2 _) (kap_ne_zero h2 h3 _) (del_ne_zero h2 _) q'

/-- With equal leaves in each slot, the local equation of the two-leaf family is the local equation
of `L₁` at rescaled coordinates. -/
theorem localEquation_iff_of_leaves (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (q q' : Triple (Lab K))
    (hl : leaves q' = leaves q) :
    LocalEquation blk q q' ↔
      LocalEquation (Leaf.block 1) (rin (leaves q) (coords q)) (rout (leaves q) (coords q')) := by
  obtain ⟨⟨ℓ1, x⟩, ⟨ℓ2, y⟩, ⟨ℓ3, z⟩⟩ := q
  obtain ⟨⟨m1, u⟩, ⟨m2, v⟩, ⟨m3, w⟩⟩ := q'
  simp only [leaves, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  exact mixed_iff (kap_ne_zero h2 h3 _) (del_ne_zero h2 _) (kap_ne_zero h2 h3 _)
    (del_ne_zero h2 _) (kap_ne_zero h2 h3 _) (del_ne_zero h2 _) (x, y, z) (u, v, w)

/-- The explicit local map of the two-leaf family. It keeps the leaf of each slot. -/
def localMap (q : Triple (Lab K)) : Triple (Lab K) :=
  attach (leaves q) (routInv (leaves q) (Leaf.localMap 1 (rin (leaves q) (coords q))))

/-- The domain of the local map: the guard of `L₁` at the rescaled input is not zero. -/
def Domain (q : Triple (Lab K)) : Prop := Leaf.Domain 1 (rin (leaves q) (coords q))

@[simp] theorem leaves_localMap (q : Triple (Lab K)) : leaves (localMap q) = leaves q := rfl

/-- **Unique output.** For every input in `Domain`, a candidate output solves the local equation
of the two-leaf family if and only if it is `localMap` of the input. -/
theorem local_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (q : Triple (Lab K)) (hq : Domain q)
    (q' : Triple (Lab K)) : LocalEquation blk q q' ↔ q' = localMap q := by
  constructor
  · intro h
    have hl := leaves_eq_of_localEquation h2 h3 h
    rw [localEquation_iff_of_leaves h2 h3 q q' hl, Leaf.local_iff one_ne_zero _ hq] at h
    rw [localMap, ← h, routInv_rout h2 h3, ← hl, attach_leaves_coords]
  · rintro rfl
    rw [localEquation_iff_of_leaves h2 h3 q _ (leaves_localMap q), Leaf.local_iff one_ne_zero _ hq,
      localMap, coords_attach, rout_routInv h2 h3]

/-- On its domain the explicit map solves the local equation. -/
theorem localMap_spec (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (q : Triple (Lab K)) (hq : Domain q) :
    LocalEquation blk q (localMap q) :=
  (local_iff h2 h3 q hq _).mpr rfl

/-! ### The inverse local map -/

/-- Exchange `b` and `c` in a label: `blk (swapLab x) = (blk x)ᵀ`. -/
def swapLab (x : Lab K) : Lab K := (x.1, swap x.2)

/-- Exchange `b` and `c` in all three labels. -/
def swapTriple (q : Triple (Lab K)) : Triple (Lab K) := (swapLab q.1, swapLab q.2.1, swapLab q.2.2)

omit [Field K] in
@[simp] theorem swapTriple_swapTriple (q : Triple (Lab K)) : swapTriple (swapTriple q) = q := rfl

theorem blk_swapLab (x : Lab K) : blk (swapLab x) = (blk x)ᵀ := gblock_swap _ _ _

theorem localEquation_swap (q q' : Triple (Lab K)) :
    LocalEquation blk q q' ↔ LocalEquation blk (swapTriple q') (swapTriple q) := by
  have hT : (fun x : Lab K ↦ (blk x)ᵀ) = fun x ↦ blk (swapLab x) := by
    funext x
    rw [blk_swapLab]
  rw [← TGL2BirCurve.localEquation_transpose, hT]
  rfl

/-- The explicit inverse local map: `s ∘ localMap ∘ s`, with `s = swapTriple`. -/
def invMap (q' : Triple (Lab K)) : Triple (Lab K) := swapTriple (localMap (swapTriple q'))

/-- The domain of the inverse local map. -/
def InvDomain (q' : Triple (Lab K)) : Prop := Domain (swapTriple q')

/-- **Unique input.** For every output in `InvDomain`, a candidate input solves the local equation
of the two-leaf family if and only if it is `invMap` of the output. -/
theorem inverse_local_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (q' : Triple (Lab K))
    (hq' : InvDomain q') (q : Triple (Lab K)) : LocalEquation blk q q' ↔ q = invMap q' := by
  rw [localEquation_swap, local_iff h2 h3 _ hq', invMap]
  constructor
  · intro h
    rw [← h, swapTriple_swapTriple]
  · rintro rfl
    rw [swapTriple_swapTriple]

/-! ### The variety `X` -/

variable (K) in
/-- The two-leaf variety `{(d - 1) (d - 2) = 0, det = d + 1}`. -/
def X : Set (Matrix (Fin 2) (Fin 2) K) :=
  {M | (M 1 1 - 1) * (M 1 1 - 2) = 0 ∧ M.det = M 1 1 + 1}

theorem blk_mem_X (h2 : (2 : K) ≠ 0) (x : Lab K) : blk x ∈ X K := by
  refine ⟨?_, ?_⟩
  · rw [blk_one_one]
    obtain ⟨ℓ, l⟩ := x
    cases ℓ <;> simp
  · rw [blk_det h2, blk_one_one]

/-- Every point of `X` is the block of a label. -/
theorem exists_blk_eq (h2 : (2 : K) ≠ 0) {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ X K) :
    ∃ x : Lab K, blk x = M := by
  obtain ⟨hd, hdet⟩ := hM
  rw [Matrix.det_fin_two] at hdet
  rcases mul_eq_zero.mp hd with h | h
  · have h11 : M 1 1 = 1 := sub_eq_zero.mp h
    rw [h11] at hdet
    refine ⟨(false, (M 0 1, M 1 0)), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blk, gblock, h11]
    linear_combination -hdet
  · have h11 : M 1 1 = 2 := sub_eq_zero.mp h
    rw [h11] at hdet
    refine ⟨(true, (M 0 1, M 1 0)), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blk, gblock, h11]
    field_simp
    linear_combination -hdet

/-- The labels are the points of `X`. -/
noncomputable def labEquiv (h2 : (2 : K) ≠ 0) : Lab K ≃ X K :=
  Equiv.ofBijective (fun x ↦ ⟨blk x, blk_mem_X h2 x⟩)
    ⟨fun _ _ h ↦ blk_injective (congrArg Subtype.val h),
      fun M ↦ (exists_blk_eq h2 M.2).imp fun _ hx ↦ Subtype.ext hx⟩

@[simp] theorem labEquiv_apply (h2 : (2 : K) ≠ 0) (x : Lab K) :
    (labEquiv h2 x : Matrix (Fin 2) (Fin 2) K) = blk x := rfl

theorem blk_labEquiv_symm (h2 : (2 : K) ≠ 0) (M : X K) : blk ((labEquiv h2).symm M) = M := by
  rw [← labEquiv_apply h2, Equiv.apply_symm_apply]

end IntegrableSystems.Simplex.QuickOpen.TwoLeaf

#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.leaves_eq_of_localEquation
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.local_iff
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.inverse_local_iff
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.labEquiv
