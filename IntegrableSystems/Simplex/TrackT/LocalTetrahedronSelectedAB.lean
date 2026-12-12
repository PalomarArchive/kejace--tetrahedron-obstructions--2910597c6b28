module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronTauObligation

/-!
# The displayed selected A/B maps and their exact dependencies (Tracks T5c/T5d)

Primary source: Chirkov–Konstantinou-Rizos, arXiv:2403.17070, §4.2,
Propositions 4.3 and 4.4, equations (13) and (16). All formulas are transcribed
below, with their shared denominator factored out as a named expression.

The A map's first three outputs do not depend on its fourth input. Its fourth
output is transported by the scalar 1 × 1 blocks alone. For B, only the fifth
coordinate of the fourth input is used, and it enters only the third output's
fifth coordinate. These dependency theorems do not establish a 4-simplex identity.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- Determinant of a shape A/B coefficient vector's 2 × 2 block. -/
def abDet (x : Fin 5 → K) : K := x 0 * x 3 - x 1 * x 2

/-- The shared expanded denominator in Propositions 4.3 and 4.4. -/
def abDenom (x y z : Fin 5 → K) : K :=
  (x 2 * y 1 * z 2 + x 0 * y 0 * y 3 * z 3) * x 3 * z 0 +
    (x 1 * x 2 * z 0 * z 3 + x 0 * x 1 * y 2 * z 1 * z 3 + x 0 * x 3 * z 1 * z 2) *
      (y 1 * y 2 - y 0 * y 3)

/-- Common first output of the displayed A and B maps. -/
def abU (x y z : Fin 5 → K) : Fin 5 → K :=
  ![x 0 * y 0,
    (x 1 * x 2 - x 0 * x 3) * (x 3 * y 1 * z 2 + x 1 * (y 1 * y 2 - y 0 * y 3) * z 3) /
      abDenom x y z,
    x 2 * z 0 + x 0 * y 2 * z 1,
    x 3 * y 3 * abDet x * abDet z / abDenom x y z,
    x 4]

/-- Common second output of the displayed A and B maps. -/
def abV (x y z : Fin 5 → K) : Fin 5 → K :=
  ![1,
    (x 3 * y 1 * z 0 + x 1 * (y 1 * y 2 - y 0 * y 3) * z 1) / (abDet x * abDet z),
    x 2 * z 2 + x 0 * y 2 * z 3,
    abDenom x y z / (abDet x * abDet z),
    y 4]

/-- Common first four coordinates of the third output, with its fifth coordinate supplied. -/
def abW (x y z : Fin 5 → K) (s : K) : Fin 5 → K :=
  ![y 0 * z 0,
    (x 0 * z 1 * (y 0 * y 3 - y 1 * y 2) - x 2 * y 1 * z 0) / abDet x,
    abDet x * (x 3 * z 2 + x 1 * y 2 * z 3) * abDet z / abDenom x y z,
    abDet x * y 3 * z 3 * abDet z / abDenom x y z,
    s]

/-- The actual selected A formula, Proposition 4.3, equation (13). -/
def selectedA (q : Quadruple (Fin 5 → K)) : Quadruple (Fin 5 → K) :=
  (abU q.1 q.2.1 q.2.2.1, abV q.1 q.2.1 q.2.2.1,
    abW q.1 q.2.1 q.2.2.1 (q.2.2.1 4), aFourth q.1 q.2.1 q.2.2.2)

/-- The actual selected B formula, Proposition 4.4, equation (16). -/
def selectedB (q : Quadruple (Fin 5 → K)) : Quadruple (Fin 5 → K) :=
  (abU q.1 q.2.1 q.2.2.1, abV q.1 q.2.1 q.2.2.1,
    abW q.1 q.2.1 q.2.2.1 (q.2.1 4 * q.2.2.2 4), bFourth q.1 q.2.1 q.2.2.1)

/-- The exact common denominator chart of the two displayed formulas. -/
def ABRegular (x y z : Fin 5 → K) : Prop :=
  abDet x ≠ 0 ∧ abDet z ≠ 0 ∧ abDenom x y z ≠ 0 ∧ x 4 ≠ 0 ∧ y 4 ≠ 0

/-- A's first three output factors are independent of its fourth input. -/
theorem selectedA_firstThree_independent (x y z t t' : Fin 5 → K) :
    ((selectedA (x, y, z, t)).1, (selectedA (x, y, z, t)).2.1,
      (selectedA (x, y, z, t)).2.2.1) =
    ((selectedA (x, y, z, t')).1, (selectedA (x, y, z, t')).2.1,
      (selectedA (x, y, z, t')).2.2.1) := rfl

/-- A's fourth factor is exactly the scalar-block transport found in the local equation. -/
theorem selectedA_fourth (x y z t : Fin 5 → K) :
    (selectedA (x, y, z, t)).2.2.2 =
      ![t 0, t 1 * y 4 / x 4, t 2 * x 4 / y 4, t 3, t 4] := rfl

/-- A's scalar-block outputs are the unchanged scalar-block inputs. -/
theorem selectedA_scalar_blocks (x y z t : Fin 5 → K) :
    ((selectedA (x, y, z, t)).1 4, (selectedA (x, y, z, t)).2.1 4,
      (selectedA (x, y, z, t)).2.2.1 4) = (x 4, y 4, z 4) := rfl

/-- The transport coefficients for A's fourth factor depend only on the two scalar blocks. -/
theorem aFourth_eq_of_scalars (x y x' y' t : Fin 5 → K)
    (hx : x 4 = x' 4) (hy : y 4 = y' 4) : aFourth x y t = aFourth x' y' t := by
  simp [aFourth, hx, hy]

/-- B forgets the first four coordinates of its fourth input entirely. -/
theorem selectedB_eq_of_last_eq (x y z t t' : Fin 5 → K) (ht : t 4 = t' 4) :
    selectedB (x, y, z, t) = selectedB (x, y, z, t') := by
  simp [selectedB, ht]

/-- On `y₅ ≠ 0`, B retains exactly the fifth coordinate of its fourth input. -/
theorem selectedB_eq_iff_last_eq (x y z t t' : Fin 5 → K) (hy : y 4 ≠ 0) :
    selectedB (x, y, z, t) = selectedB (x, y, z, t') ↔ t 4 = t' 4 :=
  ⟨fun h ↦ mul_left_cancel₀ hy
      (congrArg (fun q : Quadruple (Fin 5 → K) ↦ q.2.2.1 4) h),
    selectedB_eq_of_last_eq x y z t t'⟩

/-- B's fourth factor is independent of the whole fourth input. -/
theorem selectedB_fourth (x y z t : Fin 5 → K) :
    (selectedB (x, y, z, t)).2.2.2 =
      ![z 0, y 4 * z 1 / x 4, x 4 * z 2 / y 4, z 3, z 4 / y 4] := rfl

/-- The only use of B's fourth input is `w₅ = y₅ t₅`; its other scalar outputs are explicit. -/
theorem selectedB_scalar_flow (x y z t : Fin 5 → K) :
    ((selectedB (x, y, z, t)).1 4, (selectedB (x, y, z, t)).2.1 4,
      (selectedB (x, y, z, t)).2.2.1 4, (selectedB (x, y, z, t)).2.2.2 4) =
      (x 4, y 4, y 4 * t 4, z 4 / y 4) := rfl

/-- The denominator chart is nonempty over ℚ: all three blocks may be identities. -/
theorem abRegular_rational_control :
    ABRegular ![(1 : ℚ), 0, 0, 1, 1] ![1, 0, 0, 1, 1] ![1, 0, 0, 1, 1] := by
  norm_num [ABRegular, abDet, abDenom]

set_option maxHeartbeats 2000000 in
/-- The shared displayed A/B formulas solve the nine core local equations. -/
theorem abCore_local (x y z : Fin 5 → K) (s : K)
    (hx : abDet x ≠ 0) (hz : abDet z ≠ 0) (hD : abDenom x y z ≠ 0) :
    CoreA x y z (abU x y z) (abV x y z) (abW x y z s) := by
  simp [CoreA, abU, abV, abW]
  field_simp [hx, hz, hD]
  simp only [abDet, abDenom]
  ring_nf
  simp

/-- The actual selected A formula solves its local equation on the denominator chart. -/
theorem selectedA_local (x y z t : Fin 5 → K) (h : ABRegular x y z) :
    LocalEquation shapeA x y z t (selectedA (x, y, z, t)).1
      (selectedA (x, y, z, t)).2.1 (selectedA (x, y, z, t)).2.2.1
      (selectedA (x, y, z, t)).2.2.2 := by
  simpa [localEquation_shapeA_iff, CorrA, CoreA, selectedA, abU, abV, abW, aFourth,
    h.2.2.2.1, h.2.2.2.2] using abCore_local x y z (z 4) h.1 h.2.1 h.2.2.1

/-- The actual selected B formula solves its local equation on the denominator chart. -/
theorem selectedB_local (x y z t : Fin 5 → K) (h : ABRegular x y z) :
    LocalEquation shapeB x y z t (selectedB (x, y, z, t)).1
      (selectedB (x, y, z, t)).2.1 (selectedB (x, y, z, t)).2.2.1
      (selectedB (x, y, z, t)).2.2.2 := by
  simpa [localEquation_shapeB_iff, CorrB, CoreA, selectedB, abU, abV, abW, bFourth,
    h.2.2.2.1, h.2.2.2.2, mul_comm (z 0) (x 4), mul_comm (z 3) (y 4)] using
    abCore_local x y z (y 4 * t 4) h.1 h.2.1 h.2.2.1

/-- A concrete strengthened chart for the still-unproved supplemented uniqueness claims.
It is intentionally not claimed to be the weakest possible chart. -/
def ABUniqueChart (x y z : Fin 5 → K) : Prop :=
  ABRegular x y z ∧ abDet y ≠ 0 ∧
    (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ (∀ i, z i ≠ 0)

/-- The six supplementary equations in the proof of Proposition 4.3. -/
def ASupplement (x y z u v w : Fin 5 → K) : Prop :=
  u 0 = x 0 * y 0 ∧ u 4 = x 4 ∧ v 4 = y 4 ∧ w 4 = z 4 ∧
    u 4 * abDet u = x 4 * abDet x ∧ v 4 * abDet v = y 4 * abDet y

/-- The six supplementary equations in the proof of Proposition 4.4. -/
def BSupplement (x y z t u v w r : Fin 5 → K) : Prop :=
  u 0 = x 0 * y 0 ∧ u 4 = x 4 ∧ v 4 = y 4 ∧ w 4 * r 4 = z 4 * t 4 ∧
    u 4 * abDet u = x 4 * abDet x ∧ v 4 * abDet v = y 4 * abDet y

/-- Named remaining obligation: the supplemented A problem equals the displayed formula
on the specified strengthened chart. This proposition is not asserted as a theorem. -/
def ASupplementedUniqueObligation (K : Type*) [Field K] : Prop :=
  ∀ x y z t : Fin 5 → K, ABUniqueChart x y z → ∀ u v w r : Fin 5 → K,
    (LocalEquation shapeA x y z t u v w r ∧ ASupplement x y z u v w ↔
      (u, v, w, r) = selectedA (x, y, z, t))

/-- Named remaining obligation: the analogous supplemented B uniqueness statement. -/
def BSupplementedUniqueObligation (K : Type*) [Field K] : Prop :=
  ∀ x y z t : Fin 5 → K, ABUniqueChart x y z → ∀ u v w r : Fin 5 → K,
    (LocalEquation shapeB x y z t u v w r ∧ BSupplement x y z t u v w r ↔
      (u, v, w, r) = selectedB (x, y, z, t))

/-- The strengthened A/B uniqueness chart is nonempty over ℚ. -/
theorem abUniqueChart_rational_control :
    ABUniqueChart ![(1 : ℚ), 1, 1, 2, 1] ![1, 1, 1, 2, 1] ![1, 1, 1, 2, 1] := by
  norm_num [ABUniqueChart, ABRegular, abDet, abDenom, Fin.forall_fin_succ]

/-- Named remaining A 4-simplex identity on the ten actual denominator-regular local inputs. -/
def AFourSimplexObligation (K : Type*) [Field K] : Prop :=
  ∀ s : FourSimplex.State (Fin 5 → K),
    FourSimplex.PathsRegular selectedA (fun q ↦ ABRegular q.1 q.2.1 q.2.2.1) s →
      FourSimplex.leftPath selectedA s = FourSimplex.rightPath selectedA s

/-- Named remaining B 4-simplex identity on the ten actual denominator-regular local inputs. -/
def BFourSimplexObligation (K : Type*) [Field K] : Prop :=
  ∀ s : FourSimplex.State (Fin 5 → K),
    FourSimplex.PathsRegular selectedB (fun q ↦ ABRegular q.1 q.2.1 q.2.2.1) s →
      FourSimplex.leftPath selectedB s = FourSimplex.rightPath selectedB s

/-- Five exponent vectors for the eight vertices of one 3-face. -/
abbrev BFaceExponents := Fin 5 → TauVertex 3 → ℤ

/-- The autonomous five-coordinate monomial face encoding for selected B. -/
def bTauFace (e : BFaceExponents) (c : Fin 5 → Kˣ) (τ : TauVertex 4 → Kˣ)
    (i : Fin 4) (b : Bool) : Fin 5 → K :=
  fun k ↦ ((c k * ∏ v : TauVertex 3, (τ (Fin.insertNth i b v)) ^ (e k v) : Kˣ) : K)

/-- Four lower or upper B faces, in direction order. -/
def bTauQuad (e : BFaceExponents) (c : Fin 5 → Kˣ) (τ : TauVertex 4 → Kˣ)
    (b : Bool) : Quadruple (Fin 5 → K) :=
  (bTauFace e c τ 0 b, bTauFace e c τ 1 b, bTauFace e c τ 2 b, bTauFace e c τ 3 b)

/-- Exact remaining B scalarization class: fixed unit-torus face encoding, full-support
irreducible multiaffine scalar relation, and at least one regular solution. -/
structure BMonomialTauLift (K : Type*) [Field K] where
  exponents : BFaceExponents
  coefficients : Fin 5 → Kˣ
  polynomial : MvPolynomial (TauVertex 4) K
  irreducible : Irreducible polynomial
  multiaffine : ∀ i, polynomial.degreeOf i ≤ 1
  fullSupport : polynomial.vars = Finset.univ
  hasRegularSolution : ∃ τ : TauVertex 4 → Kˣ,
    ABRegular (bTauFace exponents coefficients τ 0 false)
      (bTauFace exponents coefficients τ 1 false) (bTauFace exponents coefficients τ 2 false) ∧
      MvPolynomial.eval (fun v ↦ (τ v : K)) polynomial = 0
  equivalent : ∀ τ : TauVertex 4 → Kˣ,
    ABRegular (bTauFace exponents coefficients τ 0 false)
      (bTauFace exponents coefficients τ 1 false) (bTauFace exponents coefficients τ 2 false) →
      (MvPolynomial.eval (fun v ↦ (τ v : K)) polynomial = 0 ↔
        selectedB (bTauQuad exponents coefficients τ false) =
          bTauQuad exponents coefficients τ true)

/-- Named remaining obligation for selected B in this precise rational monomial class. -/
def BMonomialTauLiftObligation : Prop := Nonempty (BMonomialTauLift ℚ)

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
