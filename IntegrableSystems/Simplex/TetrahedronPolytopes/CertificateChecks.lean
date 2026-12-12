module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.CharMatrices

/-!
# Arithmetic checks for the supplied geometric certificates

These checks establish finite, integer conditions only. The connection of
coherent cells, rank certificates, and simplex containments to semantic mixed
volume requires geometric soundness theorems; it is not built into these checks.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- A source-segment determinant witness, including all six source endpoints. -/
structure SegmentWitness where
  support : Finset Z3
  reverse : Bool
  first : Fin 3 → Z3
  last : Fin 3 → Z3

/-- All endpoints belong to the source, and the image determinant has size at
least two. This condition does not itself assert a mixed-volume lower bound. -/
def SegmentWitness.Valid (F R : Fin 3 → Mat3) (c : SegmentWitness) : Prop :=
  (∀ s, c.first s ∈ c.support ∧ c.last s ∈ c.support) ∧
    2 ≤ |detRows
      (rowImage ((if c.reverse then R else F) 0) (c.last 0 - c.first 0))
      (rowImage ((if c.reverse then R else F) 1) (c.last 1 - c.first 1))
      (rowImage ((if c.reverse then R else F) 2) (c.last 2 - c.first 2))|

instance (F R : Fin 3 → Mat3) (c : SegmentWitness) : Decidable (c.Valid F R) :=
  inferInstanceAs (Decidable (_ ∧ _))

def dot3 (u v : Z3) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Two image configurations lie in parallel affine lines, certified by two
independent annihilators. -/
structure RankWitness where
  support : Finset Z3
  reverse : Bool
  base : Z3
  slots : Fin 2 → Fin 3
  normals : Fin 2 → Z3
  testVector : Z3

def RankWitness.Valid (F R : Fin 3 → Mat3) (c : RankWitness) : Prop :=
  c.base ∈ c.support ∧ c.slots 0 ≠ c.slots 1 ∧
    detRows (c.normals 0) (c.normals 1) c.testVector ≠ 0 ∧
    ∀ s : Fin 2, ∀ p ∈ c.support, ∀ n : Fin 2,
      dot3 (rowImage ((if c.reverse then R else F) (c.slots s)) (p - c.base))
        (c.normals n) = 0

instance (F R : Fin 3 → Mat3) (c : RankWitness) : Decidable (c.Valid F R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A fully mixed, strict lower cell in one common height assignment. -/
structure LowerCell where
  first : Fin 3 → Z3
  last : Fin 3 → Z3
  normal : Z3
  level : Fin 3 → ℤ

def LowerCell.Valid (heights : Fin 3 → List (Z3 × ℤ)) (c : LowerCell) : Prop :=
  (∀ s, c.first s ≠ c.last s ∧
    c.first s ∈ (heights s).map Prod.fst ∧ c.last s ∈ (heights s).map Prod.fst) ∧
  (∀ s, ∀ ph ∈ heights s,
    c.level s ≤ ph.2 + dot3 ph.1 c.normal ∧
      (ph.2 + dot3 ph.1 c.normal = c.level s ↔ ph.1 = c.first s ∨ ph.1 = c.last s)) ∧
  |detRows (c.last 0 - c.first 0) (c.last 1 - c.first 1) (c.last 2 - c.first 2)| = 1

instance (heights : Fin 3 → List (Z3 × ℤ)) (c : LowerCell) :
    Decidable (c.Valid heights) := inferInstanceAs (Decidable (_ ∧ _))

structure TwoCellWitness where
  support : Finset Z3
  reverse : Bool
  heights : Fin 3 → List (Z3 × ℤ)
  cells : Fin 2 → LowerCell

def TwoCellWitness.Valid (F R : Fin 3 → Mat3) (c : TwoCellWitness) : Prop :=
  (∀ s, ((c.heights s).map Prod.fst).toFinset =
    c.support.image (rowImage ((if c.reverse then R else F) s))) ∧
  (∀ s, ((c.heights s).map Prod.fst).Nodup) ∧
  (∀ t, (c.cells t).Valid c.heights) ∧
  (∃ s : Fin 3, ({(c.cells 0).first s, (c.cells 0).last s} : Finset Z3) ≠
    {(c.cells 1).first s, (c.cells 1).last s})

instance (F R : Fin 3 → Mat3) (c : TwoCellWitness) : Decidable (c.Valid F R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The translated image supports lie among the four vertices of a unimodular
simplex; all inclusions here are stronger than convex-hull containment. -/
structure SimplexWitness where
  support : Finset Z3
  reverse : Bool
  vertices : Fin 4 → Z3
  translations : Fin 3 → Z3
  first : Fin 3 → Z3
  last : Fin 3 → Z3

def SimplexWitness.Valid (F R : Fin 3 → Mat3) (c : SimplexWitness) : Prop :=
  |detRows (c.vertices 1 - c.vertices 0) (c.vertices 2 - c.vertices 0)
    (c.vertices 3 - c.vertices 0)| = 1 ∧
  (∀ s, ∀ p ∈ c.support,
    rowImage ((if c.reverse then R else F) s) p + c.translations s ∈
      Finset.univ.image c.vertices) ∧
  (∀ s, c.first s ∈ c.support ∧ c.last s ∈ c.support) ∧
  |detRows
    (rowImage ((if c.reverse then R else F) 0) (c.last 0 - c.first 0))
    (rowImage ((if c.reverse then R else F) 1) (c.last 1 - c.first 1))
    (rowImage ((if c.reverse then R else F) 2) (c.last 2 - c.first 2))| = 1

instance (F R : Fin 3 → Mat3) (c : SimplexWitness) : Decidable (c.Valid F R) :=
  inferInstanceAs (Decidable (_ ∧ _))

end IntegrableSystems.Simplex.TetrahedronPolytopes
