module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelected
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact remaining scalar τ-lift target for selected C (Track T5d)

This file fixes a search class and records an unproved obligation; no inhabitant
of it is supplied. The selected map is Chirkov–Konstantinou-Rizos,
arXiv:2403.17070, §4.2, Proposition 4.5, (17). A face carries four monomial ratios
of its eight τ-values. The same four exponent arrays and unit coefficients are
used on all eight facets, with coordinates ordered by `Fin.succAbove`.

Even an inhabitant would establish only the stated local scalarization on the
unit torus. It would not establish 5-cube consistency or any BHCC property.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

/-- Boolean vertices of a cube of dimension `n`. -/
abbrev TauVertex (n : ℕ) := Fin n → Bool

variable {K : Type*} [Field K]

/-- Four exponent vectors for the eight vertices of one 3-face. -/
abbrev CFaceExponents := Fin 4 → TauVertex 3 → ℤ

/-- A fixed autonomous monomial encoding on a 3-face of the 4-cube.
Using units makes every integer exponent and denominator explicit and valid. -/
def cTauFace (e : CFaceExponents) (c : Fin 4 → Kˣ) (τ : TauVertex 4 → Kˣ)
    (i : Fin 4) (b : Bool) : Fin 4 → K :=
  fun k ↦ ((c k * ∏ v : TauVertex 3, (τ (Fin.insertNth i b v)) ^ (e k v) : Kˣ) : K)

/-- The four lower or upper facets, in direction order 0, 1, 2, 3. -/
def cTauQuad (e : CFaceExponents) (c : Fin 4 → Kˣ) (τ : TauVertex 4 → Kˣ)
    (b : Bool) : Quadruple (Fin 4 → K) :=
  (cTauFace e c τ 0 b, cTauFace e c τ 1 b, cTauFace e c τ 2 b, cTauFace e c τ 3 b)

/-- The exact scalarization class still to be constructed or excluded.
The witness must have a full-support multiaffine irreducible scalar polynomial,
and at least one regular torus solution, so its equivalence cannot be vacuous. -/
structure CMonomialTauLift (K : Type*) [Field K] where
  exponents : CFaceExponents
  coefficients : Fin 4 → Kˣ
  polynomial : MvPolynomial (TauVertex 4) K
  irreducible : Irreducible polynomial
  multiaffine : ∀ i, polynomial.degreeOf i ≤ 1
  fullSupport : polynomial.vars = Finset.univ
  hasRegularSolution : ∃ τ : TauVertex 4 → Kˣ,
    CUniqueChart (cTauFace exponents coefficients τ 0 false)
      (cTauFace exponents coefficients τ 1 false) (cTauFace exponents coefficients τ 2 false)
      (cTauFace exponents coefficients τ 3 false) ∧
      MvPolynomial.eval (fun v ↦ (τ v : K)) polynomial = 0
  equivalent : ∀ τ : TauVertex 4 → Kˣ,
    CUniqueChart (cTauFace exponents coefficients τ 0 false)
      (cTauFace exponents coefficients τ 1 false) (cTauFace exponents coefficients τ 2 false)
      (cTauFace exponents coefficients τ 3 false) →
      (MvPolynomial.eval (fun v ↦ (τ v : K)) polynomial = 0 ↔
        selectedC (cTauQuad exponents coefficients τ false) =
          cTauQuad exponents coefficients τ true)

/-- Named remaining obligation: find such a lift with rational unit coefficients.
This definition is not a theorem asserting that the lift exists. -/
def CMonomialTauLiftObligation : Prop := Nonempty (CMonomialTauLift ℚ)

/-- Named remaining obligation for the selected C map: the source's 4-simplex claim,
on both actual denominator-regular paths. It is separate from local uniqueness. -/
def CFourSimplexObligation (K : Type*) [Field K] : Prop :=
  ∀ s : FourSimplex.State (Fin 4 → K),
    FourSimplex.PathsRegular selectedC (fun q ↦ CRegular q.1 q.2.1 q.2.2.1 q.2.2.2) s →
      FourSimplex.leftPath selectedC s = FourSimplex.rightPath selectedC s

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
