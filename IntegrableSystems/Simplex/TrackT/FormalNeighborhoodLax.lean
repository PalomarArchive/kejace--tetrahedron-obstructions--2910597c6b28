module

public import IntegrableSystems.Simplex.TrackT.FormalNeighborhoodAlgebra

/-!
# Exact local Lax realization of the formal contraction

The formal fixed point solves the original matrix equation on every input,
with uniqueness among every candidate output in the same carrier.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax

open Matrix PowerSeries FormalSeriesFixedPoint
open GroupTetrahedronMaps LocalUniqueness LaxEmbeddingBridge

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The increasing product of the three embedded normalized blocks. -/
def forward (p : Parameters) : Matrix3 :=
  (1 + (X : Series) • first p) * (1 + (X : Series) • second p) *
    (1 + (X : Series) • third p)

/-- The decreasing input product, with precisely the original orientation. -/
def backward (q : Parameters) : Matrix3 :=
  (1 + (X : Series) • third q) * (1 + (X : Series) • second q) *
    (1 + (X : Series) • first q)

theorem linear_add_smul (p q : Parameters) (a : Series) :
    linear (p + a • q) = linear p + a • linear q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [linear, first, second, third] <;> ring
lemma linear_step (q p : Parameters) :
    linear (step q p) = linear q + (X : Series) •
      (quadraticReverse q - quadraticForward p +
        (X : Series) • (cubicReverse q - cubicForward p)) := by
  change linear (q + (X : Series) • nonlinear q p) = _
  rw [linear_add_smul, nonlinear, linear_inverseLinear]

theorem products_sub (q p : Parameters) :
    forward p - backward q = (X : Series) •
      (linear p - (linear q + (X : Series) •
        (quadraticReverse q - quadraticForward p +
          (X : Series) • (cubicReverse q - cubicForward p)))) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, backward, linear, quadraticReverse, quadraticForward,
      cubicReverse, cubicForward, first, second, third, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ] <;> ring

/-- The fixed point equation is exactly the original local product equation. -/
theorem forward_eq_backward_iff (q p : Parameters) :
    forward p = backward q ↔ step q p = p := by
  rw [← sub_eq_zero, products_sub, ← linear_step]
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

def pack (q : Triple BlockParameters) : Parameters :=
  ![q.1 0, q.1 1, q.1 2, q.2.1 0, q.2.1 1, q.2.1 2, q.2.2 0, q.2.2 1, q.2.2 2]

def unpack (p : Parameters) : Triple BlockParameters :=
  (![p 0, p 1, p 2], ![p 3, p 4, p 5], ![p 6, p 7, p 8])

@[simp] theorem pack_unpack (p : Parameters) : pack (unpack p) = p := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem unpack_pack (q : Triple BlockParameters) : unpack (pack q) = q := by
  rcases q with ⟨x, y, z⟩
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem emb_first (p : Parameters) :
    emb12 (block (unpack p).1) = 1 + (X : Series) • first p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, block, unpack, first]; ring

theorem emb_second (p : Parameters) :
    emb13 (block (unpack p).2.1) = 1 + (X : Series) • second p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [emb13, block, unpack, second]; ring

theorem emb_third (p : Parameters) :
    emb23 (block (unpack p).2.2) = 1 + (X : Series) • third p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [emb23, block, unpack, third]; ring

theorem localEquation_unpacked (q p : Parameters) :
    LocalEquation block (unpack q) (unpack p) ↔ forward p = backward q := by
  simp only [LocalEquation, emb_first, emb_second, emb_third, forward, backward]

theorem localEquation_packed (q p : Triple BlockParameters) :
    LocalEquation block q p ↔ forward (pack p) = backward (pack q) := by
  simpa only [unpack_pack] using localEquation_unpacked (pack q) (pack p)

/-- The map on triples of arbitrary formal-series labels. -/
def map (q : Triple BlockParameters) : Triple BlockParameters := unpack (localLift (pack q))

/-- Literal global local existence and uniqueness over the power-series ring. -/
theorem local_iff (q p : Triple BlockParameters) : LocalEquation block q p ↔ p = map q := by
  rw [localEquation_packed, forward_eq_backward_iff]
  constructor
  · intro h
    simpa only [unpack_pack, map] using congrArg unpack (localLift_unique (pack q) (pack p) h)
  · rintro rfl
    simpa only [map, pack_unpack] using localLift_fixed (pack q)

end IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax
