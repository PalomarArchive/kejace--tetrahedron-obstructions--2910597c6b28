module

public import IntegrableSystems.Simplex.LocalUniqueness
public import IntegrableSystems.Simplex.RefactorizationCounterexample

/-!
# Track T2: the proposed matrix family does not have global local solutions

The family `RefactorizationCounterexample.matrix` was proposed as a test of the Lax reading of
the folklore claim. At parameter one and three input pairs `(1,1)`, its embedded local equation
has no output over the rationals. This excludes this family from the global existence hypothesis;
it neither proves nor refutes `FolkloreClaimLax` for arbitrary families.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LaxFamilyObstruction

open GroupTetrahedronMaps RefactorizationCounterexample

/-- The proposed local equation at the specified rational input. -/
def WitnessRelation (u v w : Point ℚ) : Prop :=
  emb12 (matrix 1 u) * emb13 (matrix 1 v) * emb23 (matrix 1 w) =
    emb23 (matrix 1 (1, 1)) * emb13 (matrix 1 (1, 1)) * emb12 (matrix 1 (1, 1))

/-- There is no local output at this input, even though each input matrix has determinant two. -/
theorem no_local_output (u v w : Point ℚ) : ¬ WitnessRelation u v w := by
  intro h
  norm_num [WitnessRelation, emb12, emb13, emb23, matrix] at h
  rcases h with ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h21⟩
  rw [h20] at h00 h10
  rw [h21] at h11
  have hw : w.1 = 1 := by linear_combination h11 - 2 * h12
  have hu : u.2 = 6 := by linear_combination h10 - 5 * h12 + 5 * hw
  have hv : v.1 = 0 := by linear_combination (h12 - hw - v.1 * hu) / 6
  simp only [hv, hw, hu, zero_mul, mul_zero, add_zero, mul_one] at h00 h02
  linarith

/-- The family fails the global existence condition, before uniqueness is considered. -/
theorem not_every_input_solvable :
    ¬ ∀ q : Triple (Point ℚ), ∃ out : Triple (Point ℚ),
      emb12 (matrix 1 out.1) * emb13 (matrix 1 out.2.1) * emb23 (matrix 1 out.2.2) =
        emb23 (matrix 1 q.2.2) * emb13 (matrix 1 q.2.1) * emb12 (matrix 1 q.1) := by
  intro h
  exact (h ((1, 1), (1, 1), (1, 1))).elim fun out hout ↦
    no_local_output out.1 out.2.1 out.2.2 hout

/-- The arbitrary-group reading remains an explicit obligation. No conclusion follows from the
failed matrix-family pilot or the finite searches. -/
def GroupFolkloreObligation : Prop :=
  ∀ (X G : Type) [Group G], LocalUniqueness.FolkloreClaim X G

/-- The universal field-valued Lax reading remains an explicit obligation. -/
def FieldLaxFolkloreObligation : Prop :=
  ∀ (K X : Type) [Field K], LocalUniqueness.FolkloreClaimLax K X

end IntegrableSystems.Simplex.TrackT.LaxFamilyObstruction
