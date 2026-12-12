module

public import IntegrableSystems.Simplex.TrackT.SingularLaxSupport
public import IntegrableSystems.Simplex.TrackT.ReciprocalLaxFolklore
public import IntegrableSystems.Simplex.TrackT.TriangularLaxFolklore
public import IntegrableSystems.Simplex.TrackT.LowerTriangularLaxFolklore
public import Mathlib.Data.ZMod.Basic

/-!
# Unrestricted single-zero diagonal Lax families in positive characteristic

The original global local iff forces the carrier to be a subsingleton whenever exactly
one fixed diagonal vanishes over a field of positive characteristic. Both off-diagonal
labels are arbitrary; in particular no constant-product hypothesis is imposed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SingularLaxPositiveCharacteristic

open GroupTetrahedronMaps RefactorizationPrinciple FixedDiagonalLaxStructure SingularLaxSupport

variable {K X : Type*} [Field K]

/-- With first diagonal zero in positive characteristic, original global local uniqueness
forces carrier collapse. Arbitrary labels, characteristic two and empty carriers are included. -/
theorem subsingleton_zeroFirst (p : ℕ) [CharP K p] (d : K) (b c : X → K)
    (R : Triple X → Triple X) (hp : p ≠ 0) (hd : d ≠ 0)
    (h : ∀ q q', LocalEquation 0 d b c q q' ↔ q' = R q) : Subsingleton X := by
  have hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q' :=
    fun q ↦ ⟨R q, (h q (R q)).mpr rfl⟩
  rcases product_support_dichotomy d b c hd hs with hz | hn
  · rcases axis_dichotomy_of_zero_product d b c hd hs hz with hb | hc
    · apply LowerTriangularLaxFolklore.subsingleton_of_singular 0 d c R (zero_mul d)
      intro q q'
      simpa only [LocalEquation, LowerTriangularLaxFolklore.LocalEquation, matrix,
        LowerTriangularLaxFolklore.matrix, hb] using h q q'
    · apply TriangularLaxFolklore.subsingleton_of_singular 0 d b R (zero_mul d)
      intro q q'
      simpa only [LocalEquation, TriangularLaxFolklore.LocalEquation,
        LaxEmbeddingBridge.LocalEquation, matrix, TriangularLaxFolklore.matrix, hc] using h q q'
  · refine ⟨fun x _ ↦ ?_⟩
    have : CharZero K := charZero_of_solvable_of_nonzero_products d b c hd hs hn x
    have hnat : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
    exact (hnat (CharP.cast_eq_zero K p)).elim

/-- The opposite single-zero diagonal has the same carrier collapse by literal local
reflection. No inverse-map or injective-label hypothesis is added. -/
theorem subsingleton_zeroSecond (p : ℕ) [CharP K p] (a : K) (b c : X → K)
    (R : Triple X → Triple X) (hp : p ≠ 0) (ha : a ≠ 0)
    (h : ∀ q q', LocalEquation a 0 b c q q' ↔ q' = R q) : Subsingleton X := by
  apply subsingleton_zeroFirst p a b c (FirstCompanionEntwining.reflect R) hp ha
  intro q q'
  rw [ReciprocalLaxFolklore.local_reflection_iff, h]
  constructor <;> intro he
  all_goals
    simpa only [FirstCompanionEntwining.reverseTriple, FirstCompanionEntwining.reflect,
      Function.comp_apply] using congrArg FirstCompanionEntwining.reverseTriple he

/-- The literal original Lax implication for every single-zero fixed-diagonal two-label
family in any positive characteristic. The off-diagonal labels are completely arbitrary;
in particular neither a constant product nor nonzero individual labels are assumed. -/
theorem fixedDiagonal_singleZero (p : ℕ) [CharP K p] (a d : K) (b c : X → K)
    (R : Triple X → Triple X) (hp : p ≠ 0)
    (hdiag : (a = 0 ∧ d ≠ 0) ∨ (a ≠ 0 ∧ d = 0))
    (h : ∀ q q' : Triple X,
      emb12 (matrix a d (b q'.1) (c q'.1)) * emb13 (matrix a d (b q'.2.1) (c q'.2.1)) *
          emb23 (matrix a d (b q'.2.2) (c q'.2.2)) =
        emb23 (matrix a d (b q.2.2) (c q.2.2)) * emb13 (matrix a d (b q.2.1) (c q.2.1)) *
          emb12 (matrix a d (b q.1) (c q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  rcases hdiag with ⟨rfl, hd⟩ | ⟨ha, rfl⟩
  · let := subsingleton_zeroFirst p d b c R hp hd h
    intro s
    exact Subsingleton.elim _ _
  · let := subsingleton_zeroSecond p a b c R hp ha h
    intro s
    exact Subsingleton.elim _ _

/-- The hypotheses remain nonvacuous in characteristic two on a singleton carrier. -/
theorem characteristic_two_unit_control (q q' : Triple Unit) :
    LocalEquation (0 : ZMod 2) 1 (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) q q' ↔ q' = q := by
  constructor
  · intro _
    exact Subsingleton.elim _ _
  · intro _
    rw [local_iff]
    simp

end IntegrableSystems.Simplex.TrackT.SingularLaxPositiveCharacteristic
