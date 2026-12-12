module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.FineGeneric

/-! Nonnegativity follows from the proved coherent-cell volume sum at an
existing fine lifting, including every empty-support case. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem MV_nonneg (A B C : Finset Z3) : 0 ≤ MV A B C := by
  classical
  obtain ⟨h, hfine⟩ := exists_fineHeights (realSupportTriple A B C)
  rw [MV_eq_coherent_mixed_cells A B C h hfine]
  unfold mixedCellSum
  apply Finset.sum_nonneg
  intro D _
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

end IntegrableSystems.Simplex.TetrahedronPolytopes
