module

public import IntegrableSystems.Simplex.TGL2CharZero.LocalMap

/-!
# The field-valued formal Lax family, in characteristic zero

The formal block is embedded into the fraction field of `k⟦t⟧`. The embedding
preserves and reflects the literal local matrix equation, and every block has a
determinant with constant coefficient one. When `k` has characteristic zero so
does the fraction field. No tetrahedron conclusion is claimed here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

section RingHom

variable {R S X : Type*} [Ring R] [Ring S] (f : R →+* S)

theorem emb12_map (m : Matrix (Fin 2) (Fin 2) R) : (emb12 m).map f = emb12 (m.map f) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [emb12, Matrix.map_apply]

theorem emb13_map (m : Matrix (Fin 2) (Fin 2) R) : (emb13 m).map f = emb13 (m.map f) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [emb13, Matrix.map_apply]

theorem emb23_map (m : Matrix (Fin 2) (Fin 2) R) : (emb23 m).map f = emb23 (m.map f) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [emb23, Matrix.map_apply]

/-- A ring homomorphism sends solutions of the local equation to solutions. -/
theorem localEquation_map (A : X → Matrix (Fin 2) (Fin 2) R) (q p : Triple X)
    (h : LocalEquation A q p) : LocalEquation (fun x ↦ (A x).map f) q p := by
  unfold LocalEquation at h ⊢
  rw [← emb12_map, ← emb13_map, ← emb23_map, ← emb23_map, ← emb13_map, ← emb12_map,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, h]

/-- An injective ring homomorphism preserves and reflects the local equation. -/
theorem localEquation_map_iff (hf : Function.Injective f)
    (A : X → Matrix (Fin 2) (Fin 2) R) (q p : Triple X) :
    LocalEquation (fun x ↦ (A x).map f) q p ↔ LocalEquation A q p := by
  have hm : Function.Injective (fun m : Matrix (Fin 3) (Fin 3) R ↦ m.map f) := by
    intro m n h
    apply Matrix.ext
    intro i j
    exact hf (congrFun (congrFun h i) j)
  unfold LocalEquation
  rw [← emb12_map, ← emb13_map, ← emb23_map, ← emb23_map, ← emb13_map, ← emb12_map,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  exact hm.eq_iff

end RingHom

variable {k : Type*} [Field k]

/-- The coefficient field of the matrices: the fraction field of `k⟦t⟧`. -/
abbrev CoeffField (k : Type*) [Field k] := FractionRing (Series k)

/-- The canonical embedding of the power-series ring into its fraction field. -/
abbrev embedding (k : Type*) [Field k] : Series k →+* CoeffField k :=
  algebraMap (Series k) (CoeffField k)

theorem embedding_injective : Function.Injective (embedding k) :=
  IsFractionRing.injective (Series k) (CoeffField k)

/-- The shared family of two-by-two matrices over the field `Frac(k⟦t⟧)`. -/
def fieldBlock (x : BlockParameters k) : Matrix (Fin 2) (Fin 2) (CoeffField k) :=
  (block x).map (embedding k)

theorem block_det_constantCoeff (x : BlockParameters k) :
    constantCoeff (block x).det = 1 := by
  simp [block, Matrix.det_fin_two]

/-- Every block is invertible over the field: its determinant is a power series
with constant coefficient one. -/
theorem fieldBlock_det_ne_zero (x : BlockParameters k) : (fieldBlock x).det ≠ 0 := by
  intro h
  have hd : (block x).det = 0 := embedding_injective
    (by simpa [fieldBlock, RingHom.map_det] using h)
  have he := congrArg constantCoeff hd
  rw [block_det_constantCoeff, map_zero] at he
  exact one_ne_zero he

theorem field_localEquation_iff (q p : Triple (BlockParameters k)) :
    LocalEquation fieldBlock q p ↔ LocalEquation block q p :=
  localEquation_map_iff (embedding k) embedding_injective block q p

/-- Every block is an invertible matrix over the field. -/
theorem fieldBlock_isUnit (x : BlockParameters k) : IsUnit (fieldBlock x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fieldBlock_det_ne_zero x))

/-- The exact original all-input/all-output local iff over an actual field. -/
theorem field_local_iff [NeZero (6 : k)] (q p : Triple (BlockParameters k)) :
    LocalEquation fieldBlock q p ↔ p = map q :=
  (field_localEquation_iff q p).trans (local_iff q p)

/-- Total local existence: the output of the map solves the local equation,
and it lies in the same carrier `(k⟦t⟧)³`. -/
theorem field_local_exists [NeZero (6 : k)] (q : Triple (BlockParameters k)) :
    LocalEquation fieldBlock q (map q) :=
  (field_local_iff q (map q)).mpr rfl

/-- Uniqueness against every candidate output in the carrier. -/
theorem field_local_unique [NeZero (6 : k)] (q p : Triple (BlockParameters k))
    (h : LocalEquation fieldBlock q p) : p = map q :=
  (field_local_iff q p).mp h

/-- The power-series ring over a field of characteristic zero has characteristic zero. -/
theorem series_charZero [CharZero k] : CharZero (Series k) :=
  charZero_of_injective_ringHom (PowerSeries.C_injective (R := k))

/-- The coefficient field `Frac(k⟦t⟧)` has characteristic zero when `k` does. -/
theorem coeffField_charZero [CharZero k] : CharZero (CoeffField k) :=
  have := series_charZero (k := k)
  charZero_of_injective_ringHom (embedding_injective (k := k))

theorem coeffField_charP_zero [CharZero k] : CharP (CoeffField k) 0 :=
  have := coeffField_charZero (k := k)
  CharP.ofCharZero (CoeffField k)

end IntegrableSystems.Simplex.TGL2CharZero
