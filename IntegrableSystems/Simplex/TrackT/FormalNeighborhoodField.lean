module

public import IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax

/-!
# An everywhere invertible field-valued formal Lax family

Embed the formal-series construction into its fraction field. The embedding
preserves and reflects the literal local matrix equation, and each block has
determinant with constant coefficient one. No tetrahedron conclusion is claimed here.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax
open Matrix PowerSeries GroupTetrahedronMaps LocalUniqueness LaxEmbeddingBridge
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev CoeffField := FractionRing Series
abbrev embedding : Series →+* CoeffField := algebraMap Series CoeffField

def fieldBlock (x : BlockParameters) : Matrix (Fin 2) (Fin 2) CoeffField :=
  (block x).map embedding

theorem block_det_constantCoeff (x : BlockParameters) :
    constantCoeff (block x).det = 1 := by
  simp [block, Matrix.det_fin_two]

theorem fieldBlock_det_ne_zero (x : BlockParameters) : (fieldBlock x).det ≠ 0 := by
  intro h
  have hd : (block x).det = 0 := (IsFractionRing.injective Series CoeffField)
    (by simpa [fieldBlock, RingHom.map_det] using h)
  have he := congrArg constantCoeff hd
  rw [block_det_constantCoeff, map_zero] at he
  exact one_ne_zero he

theorem embedding_emb12 (m : Matrix (Fin 2) (Fin 2) Series) :
    (emb12 m).map embedding = emb12 (m.map embedding) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [emb12, Matrix.map_apply]

theorem embedding_emb13 (m : Matrix (Fin 2) (Fin 2) Series) :
    (emb13 m).map embedding = emb13 (m.map embedding) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [emb13, Matrix.map_apply]

theorem embedding_emb23 (m : Matrix (Fin 2) (Fin 2) Series) :
    (emb23 m).map embedding = emb23 (m.map embedding) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [emb23, Matrix.map_apply]
theorem field_localEquation_iff (q p : Triple BlockParameters) :
    LocalEquation fieldBlock q p ↔ LocalEquation block q p := by
  have hm : Function.Injective (fun m : Matrix3 ↦ m.map embedding) := by
    intro m n h
    apply Matrix.ext
    intro i j
    exact IsFractionRing.injective Series CoeffField (congrFun (congrFun h i) j)
  unfold LocalEquation fieldBlock
  rw [← embedding_emb12, ← embedding_emb13, ← embedding_emb23,
    ← embedding_emb23, ← embedding_emb13, ← embedding_emb12,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  exact hm.eq_iff

/-- The exact original all-input/all-output local iff over an actual field. -/
theorem field_local_iff (q p : Triple BlockParameters) :
    LocalEquation fieldBlock q p ↔ p = map q :=
  (field_localEquation_iff q p).trans (local_iff q p)

end IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax
