module

public import IntegrableSystems.Simplex.TGL2CharZero.Block

/-!
# The total local map of the formal block when six is invertible

The formal fixed point solves the original three-factor matrix equation on
every input, and it is the only solution among all candidate outputs in the
same carrier. The carrier is all of `(k⟦t⟧)³`; no constant term is fixed and
no chart is chosen. The coefficient field `k` only needs `6 ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

variable {k : Type*} [Field k]

/-- The increasing product of the three embedded normalized blocks. -/
def forward (p : Parameters k) : Matrix3 k :=
  (1 + (X : Series k) • first p) * (1 + (X : Series k) • second p) *
    (1 + (X : Series k) • third p)

/-- The decreasing input product, with precisely the original orientation. -/
def backward (q : Parameters k) : Matrix3 k :=
  (1 + (X : Series k) • third q) * (1 + (X : Series k) • second q) *
    (1 + (X : Series k) • first q)

theorem linear_add_smul (p q : Parameters k) (a : Series k) :
    linear (p + a • q) = linear p + a • linear q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [linear, first, second, third] <;> ring

theorem linear_sub (p q : Parameters k) : linear (p - q) = linear p - linear q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [linear, first, second, third] <;> ring

theorem inverseLinear_smul (a : Series k) (m : Matrix3 k) :
    inverseLinear (a • m) = a • inverseLinear m := by
  funext i
  fin_cases i <;> simp [inverseLinear] <;> ring

lemma linear_step [NeZero (6 : k)] (q p : Parameters k) :
    linear (step q p) = linear q + (X : Series k) •
      (quadraticReverse q - quadraticForward p +
        (X : Series k) • (cubicReverse q - cubicForward p)) := by
  change linear (q + (X : Series k) • nonlinear q p) = _
  rw [linear_add_smul, nonlinear, linear_inverseLinear]

/-- The difference of the two products, with the linear part separated. This is a
polynomial identity; it does not use the inverse of six. -/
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

theorem products_sub_step [NeZero (6 : k)] (q p : Parameters k) :
    forward p - backward q = (X : Series k) • (linear p - linear (step q p)) := by
  rw [products_sub, linear_step]

/-- The fixed point equation is exactly the original local product equation. -/
theorem forward_eq_backward_iff [NeZero (6 : k)] (q p : Parameters k) :
    forward p = backward q ↔ step q p = p := by
  rw [← sub_eq_zero, products_sub_step]
  constructor
  · intro h
    apply Eq.symm
    apply linear_injective
    apply Matrix.ext
    intro i j
    have he : X * (linear p i j - linear (step q p) i j) = 0 :=
      congrFun (congrFun h i) j
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero)
  · intro h
    simp [h]

def pack (q : Triple (BlockParameters k)) : Parameters k :=
  ![q.1 0, q.1 1, q.1 2, q.2.1 0, q.2.1 1, q.2.1 2, q.2.2 0, q.2.2 1, q.2.2 2]

def unpack (p : Parameters k) : Triple (BlockParameters k) :=
  (![p 0, p 1, p 2], ![p 3, p 4, p 5], ![p 6, p 7, p 8])

@[simp] theorem pack_unpack (p : Parameters k) : pack (unpack p) = p := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem unpack_pack (q : Triple (BlockParameters k)) : unpack (pack q) = q := by
  rcases q with ⟨x, y, z⟩
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem emb_first (p : Parameters k) :
    emb12 (block (unpack p).1) = 1 + (X : Series k) • first p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, block, unpack, first]; ring

theorem emb_second (p : Parameters k) :
    emb13 (block (unpack p).2.1) = 1 + (X : Series k) • second p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [emb13, block, unpack, second]; ring

theorem emb_third (p : Parameters k) :
    emb23 (block (unpack p).2.2) = 1 + (X : Series k) • third p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [emb23, block, unpack, third]; ring

theorem localEquation_unpacked (q p : Parameters k) :
    LocalEquation block (unpack q) (unpack p) ↔ forward p = backward q := by
  simp only [LocalEquation, emb_first, emb_second, emb_third, forward, backward]

theorem localEquation_packed (q p : Triple (BlockParameters k)) :
    LocalEquation block q p ↔ forward (pack p) = backward (pack q) := by
  simpa only [unpack_pack] using localEquation_unpacked (pack q) (pack p)

/-- The map on triples of arbitrary formal-series labels. -/
def map (q : Triple (BlockParameters k)) : Triple (BlockParameters k) :=
  unpack (localLift (pack q))

/-- Literal global local existence and uniqueness over the power-series ring:
every input `q` and every candidate output `p` in the full carrier. -/
theorem local_iff [NeZero (6 : k)] (q p : Triple (BlockParameters k)) :
    LocalEquation block q p ↔ p = map q := by
  rw [localEquation_packed, forward_eq_backward_iff]
  constructor
  · intro h
    simpa only [unpack_pack, map] using congrArg unpack (localLift_unique (pack q) (pack p) h)
  · rintro rfl
    simpa only [map, pack_unpack] using localLift_fixed (pack q)

end IntegrableSystems.Simplex.TGL2CharZero
