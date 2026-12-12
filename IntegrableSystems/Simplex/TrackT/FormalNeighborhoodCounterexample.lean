module

public import IntegrableSystems.Simplex.TrackT.FormalNeighborhoodJetCertificate

/-!
# An invertible shared 2×2 Lax counterexample

The actual tetrahedron paths have different fourth coefficients in a normalized
label coordinate. Their finite jets are transported from kernel-checked local
residual certificates to the full formal-series map. The coefficient field is
the fraction field of F5[[t]], and the original global local iff is retained.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax

open Matrix PowerSeries FormalSeriesFixedPoint RefactorizationPrinciple GroupTetrahedronMaps

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Six constant formal-series labels, in the library's plane order. -/
def witness : State BlockParameters :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

def leftJet1 := onTriple (fun _ ↦ unpack jetOutput0) 0 1 2 witness
def leftJet2 := onTriple (fun _ ↦ unpack jetOutput1) 0 3 4 leftJet1
def leftJet3 := onTriple (fun _ ↦ unpack jetOutput2) 1 3 5 leftJet2
def leftJet4 := onTriple (fun _ ↦ unpack jetOutput3) 2 4 5 leftJet3

def rightJet1 := onTriple (fun _ ↦ unpack jetOutput4) 2 4 5 witness
def rightJet2 := onTriple (fun _ ↦ unpack jetOutput5) 1 3 5 rightJet1
def rightJet3 := onTriple (fun _ ↦ unpack jetOutput6) 0 3 4 rightJet2
def rightJet4 := onTriple (fun _ ↦ unpack jetOutput7) 0 1 2 rightJet3

/-- The actual left tetrahedron path has the certified finite jet. -/
theorem leftPath_prefix : StatePrefix 5 (leftPath map witness) leftJet4 := by
  have h0 : StatePrefix 5 witness witness := fun _ _ _ _ ↦ rfl
  have h1 := onTriple_prefix_of_approx h0 0 1 2 jetInput0 jetOutput0
    (by funext i; fin_cases i <;> rfl) jetPrefix0
  have h2 := onTriple_prefix_of_approx h1 0 3 4 jetInput1 jetOutput1
    (by funext i; fin_cases i <;> rfl) jetPrefix1
  have h3 := onTriple_prefix_of_approx h2 1 3 5 jetInput2 jetOutput2
    (by funext i; fin_cases i <;> rfl) jetPrefix2
  exact onTriple_prefix_of_approx h3 2 4 5 jetInput3 jetOutput3
    (by funext i; fin_cases i <;> rfl) jetPrefix3

/-- The actual right tetrahedron path has the certified finite jet. -/
theorem rightPath_prefix : StatePrefix 5 (rightPath map witness) rightJet4 := by
  have h0 : StatePrefix 5 witness witness := fun _ _ _ _ ↦ rfl
  have h1 := onTriple_prefix_of_approx h0 2 4 5 jetInput4 jetOutput4
    (by funext i; fin_cases i <;> rfl) jetPrefix4
  have h2 := onTriple_prefix_of_approx h1 1 3 5 jetInput5 jetOutput5
    (by funext i; fin_cases i <;> rfl) jetPrefix5
  have h3 := onTriple_prefix_of_approx h2 0 3 4 jetInput6 jetOutput6
    (by funext i; fin_cases i <;> rfl) jetPrefix6
  exact onTriple_prefix_of_approx h3 0 1 2 jetInput7 jetOutput7
    (by funext i; fin_cases i <;> rfl) jetPrefix7

theorem leftPath_coeff : coeff 4 (leftPath map witness 1 0) = 0 := by
  simpa [leftJet4, leftJet3, leftJet2, leftJet1, onTriple, unpack,
    jetOutput0, jetOutput1, jetOutput2, jetOutput3] using
    leftPath_prefix 1 0 4 (by decide)

theorem rightPath_coeff : coeff 4 (rightPath map witness 1 0) = 4 := by
  simpa [rightJet4, rightJet3, rightJet2, rightJet1, onTriple, unpack,
    jetOutput4, jetOutput5, jetOutput6, jetOutput7, coeff_X_pow] using
    rightPath_prefix 1 0 4 (by decide)

/-- The full formal-series map fails the actual tetrahedron equation. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap map := by
  intro h
  have he := congrArg (fun s : State BlockParameters ↦ coeff 4 (s 1 0)) (h witness)
  rw [leftPath_coeff, rightPath_coeff] at he
  exact (by decide : (0 : ZMod 5) ≠ 4) he

/-- Local uniqueness with everywhere invertible shared 2×2 blocks is insufficient,
even over a field and on the entire original input/output carrier. -/
theorem not_invertibleLaxClaim : ¬ InvertibleLax.Claim CoeffField BlockParameters := by
  intro h
  exact not_isTetrahedronMap (h fieldBlock map fieldBlock_det_ne_zero field_local_iff)

/-- Refutation of the exact unrestricted strengthened T-GL2 obligation. -/
theorem not_invertibleLaxObligation : ¬ InvertibleLax.Obligation :=
  fun h ↦ not_invertibleLaxClaim (h CoeffField BlockParameters)

end IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax
