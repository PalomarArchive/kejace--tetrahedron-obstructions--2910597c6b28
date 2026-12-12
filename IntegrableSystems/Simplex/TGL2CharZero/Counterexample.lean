module

public import IntegrableSystems.Simplex.TGL2CharZero.JetCertificate

/-!
# A characteristic-zero invertible shared 2×2 Lax counterexample

Let `k` be a field in which `6 ≠ 0`, for example `ℚ` or any field of
characteristic zero. The label set is `(k⟦t⟧)³`, the coefficient field is
`Frac(k⟦t⟧)`, and the shared block is `[[1+t*a,t*b],[t*c,1+2*t*a]]`. The
original local equation has exactly one output for every input, among all
candidate outputs, and every block is invertible. The two actual tetrahedron
paths of the six constant labels

    (0,0,0), (0,0,3), (0,3,0), (0,3,0), (0,0,3), (3,0,0)

have coefficients `0` and `27` at degree four of the `a`-coordinate of slot 1.
Hence the map is not a tetrahedron map. The finite jets are transported from
the kernel-checked product certificates to the full formal-series map.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT
open IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps

variable (k : Type*) [Field k]

/-- Six constant formal-series labels, in the library's plane order. -/
def witness : State (BlockParameters k) :=
  ![![0, 0, 0], ![0, 0, 3], ![0, 3, 0], ![0, 3, 0], ![0, 0, 3], ![3, 0, 0]]

def leftJet1 := onTriple (fun _ ↦ unpack (jetOutput0 k)) 0 1 2 (witness k)
def leftJet2 := onTriple (fun _ ↦ unpack (jetOutput1 k)) 0 3 4 (leftJet1 k)
def leftJet3 := onTriple (fun _ ↦ unpack (jetOutput2 k)) 1 3 5 (leftJet2 k)
def leftJet4 := onTriple (fun _ ↦ unpack (jetOutput3 k)) 2 4 5 (leftJet3 k)

def rightJet1 := onTriple (fun _ ↦ unpack (jetOutput4 k)) 2 4 5 (witness k)
def rightJet2 := onTriple (fun _ ↦ unpack (jetOutput5 k)) 1 3 5 (rightJet1 k)
def rightJet3 := onTriple (fun _ ↦ unpack (jetOutput6 k)) 0 3 4 (rightJet2 k)
def rightJet4 := onTriple (fun _ ↦ unpack (jetOutput7 k)) 0 1 2 (rightJet3 k)

variable [NeZero (6 : k)]

/-- The actual left tetrahedron path has the certified finite jet. -/
theorem leftPath_prefix : StatePrefix 5 (leftPath map (witness k)) (leftJet4 k) := by
  have h0 : StatePrefix 5 (witness k) (witness k) := fun _ _ _ _ ↦ rfl
  have h1 := onTriple_prefix_of_approx h0 0 1 2 (jetInput0 k) (jetOutput0 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix0 k)
  have h2 := onTriple_prefix_of_approx h1 0 3 4 (jetInput1 k) (jetOutput1 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix1 k)
  have h3 := onTriple_prefix_of_approx h2 1 3 5 (jetInput2 k) (jetOutput2 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix2 k)
  exact onTriple_prefix_of_approx h3 2 4 5 (jetInput3 k) (jetOutput3 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix3 k)

/-- The actual right tetrahedron path has the certified finite jet. -/
theorem rightPath_prefix : StatePrefix 5 (rightPath map (witness k)) (rightJet4 k) := by
  have h0 : StatePrefix 5 (witness k) (witness k) := fun _ _ _ _ ↦ rfl
  have h1 := onTriple_prefix_of_approx h0 2 4 5 (jetInput4 k) (jetOutput4 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix4 k)
  have h2 := onTriple_prefix_of_approx h1 1 3 5 (jetInput5 k) (jetOutput5 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix5 k)
  have h3 := onTriple_prefix_of_approx h2 0 3 4 (jetInput6 k) (jetOutput6 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix6 k)
  exact onTriple_prefix_of_approx h3 0 1 2 (jetInput7 k) (jetOutput7 k)
    (by funext i; fin_cases i <;> rfl) (jetPrefix7 k)

/-- On the left path, the `a`-coordinate of slot 1 has no term of degree four. -/
theorem leftPath_coeff : coeff 4 (leftPath map (witness k) 1 0) = 0 := by
  simpa [leftJet4, leftJet3, leftJet2, leftJet1, onTriple, unpack,
    jetOutput0, jetOutput1, jetOutput2, jetOutput3] using
    leftPath_prefix k 1 0 4 (by decide)

/-- On the right path, the same coordinate has coefficient `27` at degree four. -/
theorem rightPath_coeff : coeff 4 (rightPath map (witness k) 1 0) = 27 := by
  simpa [rightJet4, rightJet3, rightJet2, rightJet1, onTriple, unpack,
    jetOutput4, jetOutput5, jetOutput6, jetOutput7, coeff_X_pow] using
    rightPath_prefix k 1 0 4 (by decide)

omit [NeZero (6 : k)] in
theorem three_ne_zero_of_six [NeZero (6 : k)] : (3 : k) ≠ 0 :=
  fun h3 ↦ NeZero.ne (6 : k) (by linear_combination 2 * h3)

/-- The two actual tetrahedron paths of the explicit state are different. -/
theorem leftPath_ne_rightPath :
    leftPath map (witness k) ≠ rightPath map (witness k) := by
  intro h
  have he := congrArg (fun s : State (BlockParameters k) ↦ coeff 4 (s 1 0)) h
  simp only [leftPath_coeff, rightPath_coeff] at he
  exact pow_ne_zero 3 (three_ne_zero_of_six k) (by linear_combination -he)

/-- The full formal-series map fails the actual tetrahedron equation. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap (map (k := k)) :=
  fun h ↦ leftPath_ne_rightPath k (h (witness k))

/-- Local uniqueness with everywhere invertible shared 2×2 blocks is insufficient
over the field `Frac(k⟦t⟧)` for every field `k` in which `6 ≠ 0`, on the entire
original input/output carrier. -/
theorem not_invertibleLaxClaim :
    ¬ InvertibleLax.Claim (CoeffField k) (BlockParameters k) := by
  intro h
  exact not_isTetrahedronMap k (h fieldBlock map fieldBlock_det_ne_zero field_local_iff)

omit [NeZero (6 : k)] in
/-- The counterexample for every coefficient field of characteristic zero. -/
theorem not_invertibleLaxClaim_of_charZero [CharZero k] :
    ¬ InvertibleLax.Claim (CoeffField k) (BlockParameters k) :=
  have : NeZero (6 : k) := NeZero.charZero_ofNat
  not_invertibleLaxClaim k

/-- The rational instance: `K = Frac(ℚ⟦t⟧)` and `X = (ℚ⟦t⟧)³`. -/
theorem not_invertibleLaxClaim_rat :
    ¬ InvertibleLax.Claim (FractionRing (PowerSeries ℚ)) (Fin 3 → PowerSeries ℚ) :=
  not_invertibleLaxClaim_of_charZero ℚ

/-- The field `Frac(ℚ⟦t⟧)` of the rational instance has characteristic zero. -/
theorem charZero_rat : CharZero (FractionRing (PowerSeries ℚ)) :=
  coeffField_charZero (k := ℚ)

/-- The same fact as a statement about the characteristic. -/
theorem charP_zero_rat : CharP (FractionRing (PowerSeries ℚ)) 0 :=
  coeffField_charP_zero (k := ℚ)

/-- A characteristic-zero instance of the negation of the invertible shared 2×2
claim, with every original quantifier retained. -/
theorem exists_charZero_not_invertibleLaxClaim :
    ∃ (K X : Type) (_ : Field K), CharZero K ∧ ¬ InvertibleLax.Claim K X :=
  ⟨FractionRing (PowerSeries ℚ), Fin 3 → PowerSeries ℚ, inferInstance, charZero_rat,
    not_invertibleLaxClaim_rat⟩

/-- The universal invertible shared 2×2 statement fails even when it is
restricted to fields of characteristic zero. -/
theorem not_charZero_obligation :
    ¬ ∀ (K X : Type) [Field K] [CharZero K], InvertibleLax.Claim K X :=
  fun h ↦ not_invertibleLaxClaim_rat (@h _ _ _ charZero_rat)

omit [NeZero (6 : k)] in
/-- The whole construction for a coefficient field of characteristic zero: the
characteristic of `Frac(k⟦t⟧)`, invertibility of every block, the original local
iff for all inputs and all candidate outputs in `(k⟦t⟧)³`, and two different
actual tetrahedron paths of an explicit state. -/
theorem charZero_counterexample [CharZero k] :
    CharZero (CoeffField k) ∧
    (∀ x : BlockParameters k, (fieldBlock x).det ≠ 0) ∧
    (∀ q p : Triple (BlockParameters k),
      LaxEmbeddingBridge.LocalEquation fieldBlock q p ↔ p = map q) ∧
    leftPath map (witness k) ≠ rightPath map (witness k) :=
  have : NeZero (6 : k) := NeZero.charZero_ofNat
  ⟨coeffField_charZero, fieldBlock_det_ne_zero, field_local_iff, leftPath_ne_rightPath k⟩

end IntegrableSystems.Simplex.TGL2CharZero
