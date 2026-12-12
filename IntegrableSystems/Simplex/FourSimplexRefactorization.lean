module

public import IntegrableSystems.Simplex.FourSimplex
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Function

/-!
# Ten-factor refactorization and the functional 4-simplex equation

The ten factor labels are the edges of the complete graph on five vertices,
in lexicographic order. Each local relation reverses the four factors incident
to one vertex. Factors on disjoint edges commute. Both five-step paths turn
the same reversed product into the canonical product of their outputs.

Injectivity of the ten-factor product on the reachable endpoints then gives
the 4-simplex identity. This is an abstract construction principle: a concrete
factor family, its uniqueness domain, and a lattice interpretation are separate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.FourSimplex.Refactorization

variable {X M : Type*} [Monoid M]

/-- The ten edges, in the order used by the five supported maps. -/
def endpoints : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
    (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The two edges have no common vertex. -/
def DisjointEdges (i j : Fin 10) : Prop :=
  (endpoints i).1 ≠ (endpoints j).1 ∧ (endpoints i).1 ≠ (endpoints j).2 ∧
    (endpoints i).2 ≠ (endpoints j).1 ∧ (endpoints i).2 ≠ (endpoints j).2

instance (i j : Fin 10) : Decidable (DisjointEdges i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Only disjoint-edge factors are required to commute. -/
def DisjointCommute (L : Fin 10 → X → M) : Prop :=
  ∀ i j, DisjointEdges i j → ∀ a b, Commute (L i a) (L j b)

/-- A factor product in a specified order. -/
def word (L : Fin 10 → X → M) (x : State X) (order : List (Fin 10)) : M :=
  (order.map fun i ↦ L i (x i)).prod

/-- The product whose factorization must be unique on the endpoint chart. -/
def canonicalProduct (L : Fin 10 → X → M) (x : State X) : M :=
  word L x [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The common initial product for the two refactorization paths. -/
def reverseProduct (L : Fin 10 → X → M) (x : State X) : M :=
  word L x [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- The local four-factor reversal, with output factors in increasing support order. -/
def LocalRefactorization (L : Fin 10 → X → M) (R : Quadruple X → Quadruple X)
    (i j k l : Fin 10) (q : Quadruple X) : Prop :=
  L l q.2.2.2 * L k q.2.2.1 * L j q.2.1 * L i q.1 =
    L i (R q).1 * L j (R q).2.1 * L k (R q).2.2.1 * L l (R q).2.2.2

/-- The same local map refactorizes each of the five incident-edge supports. -/
structure Refactorizes (L : Fin 10 → X → M) (R : Quadruple X → Quadruple X)
    (domain : Quadruple X → Prop) : Prop where
  atA : ∀ q, domain q → LocalRefactorization L R 0 1 2 3 q
  atB : ∀ q, domain q → LocalRefactorization L R 0 4 5 6 q
  atC : ∀ q, domain q → LocalRefactorization L R 1 4 7 8 q
  atD : ∀ q, domain q → LocalRefactorization L R 2 5 7 9 q
  atE : ∀ q, domain q → LocalRefactorization L R 3 6 8 9 q

variable {L : Fin 10 → X → M} {R : Quadruple X → Quadruple X}

private theorem word_swap (hc : DisjointCommute L) (x : State X)
    (before after : List (Fin 10)) (i j : Fin 10) (hij : DisjointEdges i j) :
    word L x (before ++ [i, j] ++ after) = word L x (before ++ [j, i] ++ after) := by
  have h := congrArg (fun z ↦ word L x before * (z * word L x after))
    (hc i j hij (x i) (x j)).eq
  simpa [word, List.map_append, List.prod_append, mul_assoc] using h

private theorem leftA (x : State X)
    (ht : LocalRefactorization L R 0 1 2 3 (readQuadruple x 0 1 2 3)) :
    word L x [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] =
      word L (stepA R x) [9, 8, 7, 6, 5, 4, 0, 1, 2, 3] := by
  have hr : word L x [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] =
      word L (stepA R x) [9, 8, 7, 6, 5, 4, 0, 1, 2, 3] := by
    have he := congrArg (fun z ↦
      L 9 (x 9) * (L 8 (x 8) * (L 7 (x 7) * (L 6 (x 6) * (L 5 (x 5) * (L 4 (x 4) * (z))))))) ht
    simpa [word, LocalRefactorization, stepA, onQuadruple, readQuadruple,
      mul_assoc] using he
  exact hr

private theorem leftB (x : State X)
    (ht : LocalRefactorization L R 0 4 5 6 (readQuadruple x 0 4 5 6)) :
    word L x [9, 8, 7, 6, 5, 4, 0, 1, 2, 3] =
      word L (stepB R x) [9, 8, 7, 0, 4, 5, 6, 1, 2, 3] := by
  have hr : word L x [9, 8, 7, 6, 5, 4, 0, 1, 2, 3] =
      word L (stepB R x) [9, 8, 7, 0, 4, 5, 6, 1, 2, 3] := by
    have he := congrArg (fun z ↦
      L 9 (x 9) * (L 8 (x 8) * (L 7 (x 7) * (z * (L 1 (x 1) * (L 2 (x 2) * (L 3 (x 3)))))))) ht
    simpa [word, LocalRefactorization, stepB, onQuadruple, readQuadruple,
      mul_assoc] using he
  exact hr

private theorem leftC (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 1 4 7 8 (readQuadruple x 1 4 7 8)) :
    word L x [9, 8, 7, 0, 4, 5, 6, 1, 2, 3] =
      word L (stepC R x) [9, 0, 1, 4, 7, 8, 5, 6, 2, 3] := by
  have hr : word L x [9, 0, 8, 7, 4, 1, 5, 6, 2, 3] =
      word L (stepC R x) [9, 0, 1, 4, 7, 8, 5, 6, 2, 3] := by
    have he := congrArg (fun z ↦
      L 9 (x 9) * (L 0 (x 0) * (z * (L 5 (x 5) * (L 6 (x 6) * (L 2 (x 2) * (L 3 (x 3)))))))) ht
    simpa [word, LocalRefactorization, stepC, onQuadruple, readQuadruple,
      mul_assoc] using he
  calc
    word L x [9, 8, 7, 0, 4, 5, 6, 1, 2, 3] = word L x [9, 8, 0, 7, 4, 5, 6, 1, 2, 3] :=
      word_swap hc x [9, 8] [4, 5, 6, 1, 2, 3] 7 0 (by decide)
    _ = word L x [9, 0, 8, 7, 4, 5, 6, 1, 2, 3] :=
      word_swap hc x [9] [7, 4, 5, 6, 1, 2, 3] 8 0 (by decide)
    _ = word L x [9, 0, 8, 7, 4, 5, 1, 6, 2, 3] :=
      word_swap hc x [9, 0, 8, 7, 4, 5] [2, 3] 6 1 (by decide)
    _ = word L x [9, 0, 8, 7, 4, 1, 5, 6, 2, 3] :=
      word_swap hc x [9, 0, 8, 7, 4] [6, 2, 3] 5 1 (by decide)
    _ = word L (stepC R x) [9, 0, 1, 4, 7, 8, 5, 6, 2, 3] := hr

private theorem leftD (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 2 5 7 9 (readQuadruple x 2 5 7 9)) :
    word L x [9, 0, 1, 4, 7, 8, 5, 6, 2, 3] =
      word L (stepD R x) [0, 1, 4, 2, 5, 7, 9, 8, 6, 3] := by
  have hr : word L x [0, 1, 4, 9, 7, 5, 2, 8, 6, 3] =
      word L (stepD R x) [0, 1, 4, 2, 5, 7, 9, 8, 6, 3] := by
    have he := congrArg (fun z ↦
      L 0 (x 0) * (L 1 (x 1) * (L 4 (x 4) * (z * (L 8 (x 8) * (L 6 (x 6) * (L 3 (x 3)))))))) ht
    simpa [word, LocalRefactorization, stepD, onQuadruple, readQuadruple,
      mul_assoc] using he
  calc
    word L x [9, 0, 1, 4, 7, 8, 5, 6, 2, 3] = word L x [0, 9, 1, 4, 7, 8, 5, 6, 2, 3] :=
      word_swap hc x [] [1, 4, 7, 8, 5, 6, 2, 3] 9 0 (by decide)
    _ = word L x [0, 1, 9, 4, 7, 8, 5, 6, 2, 3] :=
      word_swap hc x [0] [4, 7, 8, 5, 6, 2, 3] 9 1 (by decide)
    _ = word L x [0, 1, 4, 9, 7, 8, 5, 6, 2, 3] :=
      word_swap hc x [0, 1] [7, 8, 5, 6, 2, 3] 9 4 (by decide)
    _ = word L x [0, 1, 4, 9, 7, 5, 8, 6, 2, 3] :=
      word_swap hc x [0, 1, 4, 9, 7] [6, 2, 3] 8 5 (by decide)
    _ = word L x [0, 1, 4, 9, 7, 5, 8, 2, 6, 3] :=
      word_swap hc x [0, 1, 4, 9, 7, 5, 8] [3] 6 2 (by decide)
    _ = word L x [0, 1, 4, 9, 7, 5, 2, 8, 6, 3] :=
      word_swap hc x [0, 1, 4, 9, 7, 5] [6, 3] 8 2 (by decide)
    _ = word L (stepD R x) [0, 1, 4, 2, 5, 7, 9, 8, 6, 3] := hr

private theorem leftE (x : State X)
    (ht : LocalRefactorization L R 3 6 8 9 (readQuadruple x 3 6 8 9)) :
    word L x [0, 1, 4, 2, 5, 7, 9, 8, 6, 3] =
      word L (stepE R x) [0, 1, 4, 2, 5, 7, 3, 6, 8, 9] := by
  have hr : word L x [0, 1, 4, 2, 5, 7, 9, 8, 6, 3] =
      word L (stepE R x) [0, 1, 4, 2, 5, 7, 3, 6, 8, 9] := by
    have he := congrArg (fun z ↦
      L 0 (x 0) * (L 1 (x 1) * (L 4 (x 4) * (L 2 (x 2) * (L 5 (x 5) * (L 7 (x 7) * (z))))))) ht
    simpa [word, LocalRefactorization, stepE, onQuadruple, readQuadruple,
      mul_assoc] using he
  exact hr

private theorem left_canonical (hc : DisjointCommute L) (x : State X) :
    word L x [0, 1, 4, 2, 5, 7, 3, 6, 8, 9] = canonicalProduct L x := by
  calc
    word L x [0, 1, 4, 2, 5, 7, 3, 6, 8, 9] = word L x [0, 1, 2, 4, 5, 7, 3, 6, 8, 9] :=
      word_swap hc x [0, 1] [5, 7, 3, 6, 8, 9] 4 2 (by decide)
    _ = word L x [0, 1, 2, 4, 5, 3, 7, 6, 8, 9] :=
      word_swap hc x [0, 1, 2, 4, 5] [6, 8, 9] 7 3 (by decide)
    _ = word L x [0, 1, 2, 4, 3, 5, 7, 6, 8, 9] :=
      word_swap hc x [0, 1, 2, 4] [7, 6, 8, 9] 5 3 (by decide)
    _ = word L x [0, 1, 2, 3, 4, 5, 7, 6, 8, 9] :=
      word_swap hc x [0, 1, 2] [5, 7, 6, 8, 9] 4 3 (by decide)
    _ = word L x [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] :=
      word_swap hc x [0, 1, 2, 3, 4, 5] [8, 9] 7 6 (by decide)
    _ = canonicalProduct L x := rfl

private theorem rightE (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 3 6 8 9 (readQuadruple x 3 6 8 9)) :
    word L x [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] =
      word L (stepE R x) [3, 6, 8, 9, 7, 5, 4, 2, 1, 0] := by
  have hr : word L x [9, 8, 6, 3, 7, 5, 4, 2, 1, 0] =
      word L (stepE R x) [3, 6, 8, 9, 7, 5, 4, 2, 1, 0] := by
    have he := congrArg (fun z ↦
      z * (L 7 (x 7) * (L 5 (x 5) * (L 4 (x 4) * (L 2 (x 2) * (L 1 (x 1) * (L 0 (x 0)))))))) ht
    simpa [word, LocalRefactorization, stepE, onQuadruple, readQuadruple,
      mul_assoc] using he
  calc
    word L x [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] = word L x [9, 8, 6, 7, 5, 4, 3, 2, 1, 0] :=
      word_swap hc x [9, 8] [5, 4, 3, 2, 1, 0] 7 6 (by decide)
    _ = word L x [9, 8, 6, 7, 5, 3, 4, 2, 1, 0] :=
      word_swap hc x [9, 8, 6, 7, 5] [2, 1, 0] 4 3 (by decide)
    _ = word L x [9, 8, 6, 7, 3, 5, 4, 2, 1, 0] :=
      word_swap hc x [9, 8, 6, 7] [4, 2, 1, 0] 5 3 (by decide)
    _ = word L x [9, 8, 6, 3, 7, 5, 4, 2, 1, 0] :=
      word_swap hc x [9, 8, 6] [5, 4, 2, 1, 0] 7 3 (by decide)
    _ = word L (stepE R x) [3, 6, 8, 9, 7, 5, 4, 2, 1, 0] := hr

private theorem rightD (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 2 5 7 9 (readQuadruple x 2 5 7 9)) :
    word L x [3, 6, 8, 9, 7, 5, 4, 2, 1, 0] =
      word L (stepD R x) [3, 6, 8, 2, 5, 7, 9, 4, 1, 0] := by
  have hr : word L x [3, 6, 8, 9, 7, 5, 2, 4, 1, 0] =
      word L (stepD R x) [3, 6, 8, 2, 5, 7, 9, 4, 1, 0] := by
    have he := congrArg (fun z ↦
      L 3 (x 3) * (L 6 (x 6) * (L 8 (x 8) * (z * (L 4 (x 4) * (L 1 (x 1) * (L 0 (x 0)))))))) ht
    simpa [word, LocalRefactorization, stepD, onQuadruple, readQuadruple,
      mul_assoc] using he
  calc
    word L x [3, 6, 8, 9, 7, 5, 4, 2, 1, 0] = word L x [3, 6, 8, 9, 7, 5, 2, 4, 1, 0] :=
      word_swap hc x [3, 6, 8, 9, 7, 5] [1, 0] 4 2 (by decide)
    _ = word L (stepD R x) [3, 6, 8, 2, 5, 7, 9, 4, 1, 0] := hr

private theorem rightC (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 1 4 7 8 (readQuadruple x 1 4 7 8)) :
    word L x [3, 6, 8, 2, 5, 7, 9, 4, 1, 0] =
      word L (stepC R x) [3, 6, 2, 5, 1, 4, 7, 8, 9, 0] := by
  have hr : word L x [3, 6, 2, 5, 8, 7, 4, 1, 9, 0] =
      word L (stepC R x) [3, 6, 2, 5, 1, 4, 7, 8, 9, 0] := by
    have he := congrArg (fun z ↦
      L 3 (x 3) * (L 6 (x 6) * (L 2 (x 2) * (L 5 (x 5) * (z * (L 9 (x 9) * (L 0 (x 0)))))))) ht
    simpa [word, LocalRefactorization, stepC, onQuadruple, readQuadruple,
      mul_assoc] using he
  calc
    word L x [3, 6, 8, 2, 5, 7, 9, 4, 1, 0] = word L x [3, 6, 2, 8, 5, 7, 9, 4, 1, 0] :=
      word_swap hc x [3, 6] [5, 7, 9, 4, 1, 0] 8 2 (by decide)
    _ = word L x [3, 6, 2, 5, 8, 7, 9, 4, 1, 0] :=
      word_swap hc x [3, 6, 2] [7, 9, 4, 1, 0] 8 5 (by decide)
    _ = word L x [3, 6, 2, 5, 8, 7, 4, 9, 1, 0] :=
      word_swap hc x [3, 6, 2, 5, 8, 7] [1, 0] 9 4 (by decide)
    _ = word L x [3, 6, 2, 5, 8, 7, 4, 1, 9, 0] :=
      word_swap hc x [3, 6, 2, 5, 8, 7, 4] [0] 9 1 (by decide)
    _ = word L (stepC R x) [3, 6, 2, 5, 1, 4, 7, 8, 9, 0] := hr

private theorem rightB (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 0 4 5 6 (readQuadruple x 0 4 5 6)) :
    word L x [3, 6, 2, 5, 1, 4, 7, 8, 9, 0] =
      word L (stepB R x) [3, 2, 1, 0, 4, 5, 6, 7, 8, 9] := by
  have hr : word L x [3, 2, 1, 6, 5, 4, 0, 7, 8, 9] =
      word L (stepB R x) [3, 2, 1, 0, 4, 5, 6, 7, 8, 9] := by
    have he := congrArg (fun z ↦
      L 3 (x 3) * (L 2 (x 2) * (L 1 (x 1) * (z * (L 7 (x 7) * (L 8 (x 8) * (L 9 (x 9)))))))) ht
    simpa [word, LocalRefactorization, stepB, onQuadruple, readQuadruple,
      mul_assoc] using he
  calc
    word L x [3, 6, 2, 5, 1, 4, 7, 8, 9, 0] = word L x [3, 2, 6, 5, 1, 4, 7, 8, 9, 0] :=
      word_swap hc x [3] [5, 1, 4, 7, 8, 9, 0] 6 2 (by decide)
    _ = word L x [3, 2, 6, 1, 5, 4, 7, 8, 9, 0] :=
      word_swap hc x [3, 2, 6] [4, 7, 8, 9, 0] 5 1 (by decide)
    _ = word L x [3, 2, 1, 6, 5, 4, 7, 8, 9, 0] :=
      word_swap hc x [3, 2] [5, 4, 7, 8, 9, 0] 6 1 (by decide)
    _ = word L x [3, 2, 1, 6, 5, 4, 7, 8, 0, 9] :=
      word_swap hc x [3, 2, 1, 6, 5, 4, 7, 8] [] 9 0 (by decide)
    _ = word L x [3, 2, 1, 6, 5, 4, 7, 0, 8, 9] :=
      word_swap hc x [3, 2, 1, 6, 5, 4, 7] [9] 8 0 (by decide)
    _ = word L x [3, 2, 1, 6, 5, 4, 0, 7, 8, 9] :=
      word_swap hc x [3, 2, 1, 6, 5, 4] [8, 9] 7 0 (by decide)
    _ = word L (stepB R x) [3, 2, 1, 0, 4, 5, 6, 7, 8, 9] := hr

private theorem rightA (x : State X)
    (ht : LocalRefactorization L R 0 1 2 3 (readQuadruple x 0 1 2 3)) :
    word L x [3, 2, 1, 0, 4, 5, 6, 7, 8, 9] =
      word L (stepA R x) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by
  have hr : word L x [3, 2, 1, 0, 4, 5, 6, 7, 8, 9] =
      word L (stepA R x) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by
    have he := congrArg (fun z ↦
      z * (L 4 (x 4) * (L 5 (x 5) * (L 6 (x 6) * (L 7 (x 7) * (L 8 (x 8) * (L 9 (x 9)))))))) ht
    simpa [word, LocalRefactorization, stepA, onQuadruple, readQuadruple,
      mul_assoc] using he
  exact hr

/-- Local reversals along A, B, C, D, E refactorize the common initial product.
Every local domain test is evaluated on the actual intermediate state. -/
theorem canonicalProduct_leftPath {domain : Quadruple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (x : State X) (hx : PathsRegular R domain x) :
    canonicalProduct L (leftPath R x) = reverseProduct L x := by
  rcases hx with ⟨hA, hB, hC, hD, hE, _⟩
  have ha := leftA x (hf.atA _ hA)
  have hb := leftB (stepA R x) (hf.atB _ hB)
  have hc' := leftC (stepB R (stepA R x)) hc (hf.atC _ hC)
  have hd := leftD (stepC R (stepB R (stepA R x))) hc (hf.atD _ hD)
  have he := leftE (stepD R (stepC R (stepB R (stepA R x)))) (hf.atE _ hE)
  exact (ha.trans (hb.trans (hc'.trans (hd.trans
    (he.trans (left_canonical hc _)))))).symm

/-- The reverse order E, D, C, B, A refactorizes the same initial product. -/
theorem canonicalProduct_rightPath {domain : Quadruple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (x : State X) (hx : PathsRegular R domain x) :
    canonicalProduct L (rightPath R x) = reverseProduct L x := by
  rcases hx with ⟨_, _, _, _, _, hE, hD, hC, hB, hA⟩
  have he := rightE x hc (hf.atE _ hE)
  have hd := rightD (stepE R x) hc (hf.atD _ hD)
  have hc' := rightC (stepD R (stepE R x)) hc (hf.atC _ hC)
  have hb := rightB (stepC R (stepD R (stepE R x))) hc (hf.atB _ hB)
  have ha := rightA (stepB R (stepC R (stepD R (stepE R x)))) (hf.atA _ hA)
  exact (he.trans (hd.trans (hc'.trans (hb.trans ha)))).symm

/-- The two actual endpoints have the same ten-factor product, without assuming
factorization uniqueness or equality of the endpoint states. -/
theorem canonicalProduct_paths {domain : Quadruple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (x : State X) (hx : PathsRegular R domain x) :
    canonicalProduct L (leftPath R x) = canonicalProduct L (rightPath R x) :=
  (canonicalProduct_leftPath hc hf x hx).trans
    (canonicalProduct_rightPath hc hf x hx).symm

/-- Ten-factor uniqueness on a chart containing the two reachable endpoints
turns the derived product equality into the functional 4-simplex equation.
Local four-factor solvability alone does not supply this uniqueness hypothesis. -/
theorem fourSimplex_of_refactorization {domain : Quadruple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (U : Set (State X)) (hU : Set.InjOn (canonicalProduct L) U)
    (x : State X) (hx : PathsRegular R domain x)
    (hleft : leftPath R x ∈ U) (hright : rightPath R x ∈ U) :
    leftPath R x = rightPath R x :=
  hU hleft hright (canonicalProduct_paths hc hf x hx)

/-- Global ten-factor injectivity removes only the two endpoint-chart obligations.
All ten actual local domain tests remain explicit. -/
theorem fourSimplex_of_injective {domain : Quadruple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (hinj : Function.Injective (canonicalProduct L))
    (x : State X) (hx : PathsRegular R domain x) :
    leftPath R x = rightPath R x :=
  hinj (canonicalProduct_paths hc hf x hx)

end IntegrableSystems.Simplex.FourSimplex.Refactorization
