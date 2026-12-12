module

public import IntegrableSystems.Simplex.FourSimplex
public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import IntegrableSystems.Simplex.TGL2Algebraic.Generic

/-!
# Suspending a tetrahedron-type map to a 4-simplex-type map

For a map `T : X³ → X³` let `suspend T : X⁴ → X⁴` apply `T` to the first three labels and
keep the fourth:

    suspend T (x, y, z, t) = (T (x, y, z), t).

In the functional 4-simplex equation (`FourSimplex.lean`, supports `(1234)`, `(1567)`,
`(2589)`, `(368,10)`, `(479,10)`) the first four supports then act by `T` on the six slots
`0, 1, 2, 4, 5, 7` (zero-based) exactly as the four faces `123, 124, 134, 234` of the
tetrahedron equation (`RefactorizationPrinciple.lean`), and the fifth support acts by `T` on
the slots `3, 6, 8`, which no other step reads or writes. Hence (`fourSimplex_iff`):

    the 4-simplex equation of `suspend T` holds at a state
      ⟺ the tetrahedron equation of `T` holds at its restriction to the slots 0, 1, 2, 4, 5, 7.

`pathsRegular_of` lists the domain conditions: the eight tetrahedron-path conditions of `T`,
the domain condition of the triple on slots `3, 6, 8`, and a condition on every label that
appears as a fourth input.

Nothing here depends on a matrix family.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeFourSimplex

open IntegrableSystems.Simplex
open IntegrableSystems.Simplex.FourSimplex (stepA stepB stepC stepD stepE PathsRegular)

variable {X : Type*}

/-- Apply `T` to the first three labels and keep the fourth. -/
def suspend (T : Triple X → Triple X) (q : Quadruple X) : Quadruple X :=
  ((T (q.1, q.2.1, q.2.2.1)).1, (T (q.1, q.2.1, q.2.2.1)).2.1, (T (q.1, q.2.1, q.2.2.1)).2.2,
    q.2.2.2)

theorem eq_suspend_iff (T : Triple X → Triple X) (q q' : Quadruple X) :
    q' = suspend T q ↔
      (q'.1, q'.2.1, q'.2.2.1) = T (q.1, q.2.1, q.2.2.1) ∧ q'.2.2.2 = q.2.2.2 := by
  simp only [suspend, Prod.ext_iff, and_assoc]

/-- The domain of a suspended map: the first three labels lie in `D`, the fourth in `E`. -/
def SuspDomain (D : Triple X → Prop) (E : X → Prop) (q : Quadruple X) : Prop :=
  D (q.1, q.2.1, q.2.2.1) ∧ E q.2.2.2

/-- A 4-simplex state assembled from a tetrahedron state `s` on the slots `0, 1, 2, 4, 5, 7`
and four labels `e` on the slots `3, 6, 8, 9`. -/
def embed (s : RefactorizationPrinciple.State X) (e : Fin 4 → X) : FourSimplex.State X :=
  ![s 0, s 1, s 2, e 0, s 3, s 4, e 1, s 5, e 2, e 3]

/-- The labels on the slots `0, 1, 2, 4, 5, 7`. -/
def restrictS (x : FourSimplex.State X) : RefactorizationPrinciple.State X :=
  ![x 0, x 1, x 2, x 4, x 5, x 7]

/-- The labels on the slots `3, 6, 8, 9`. -/
def restrictE (x : FourSimplex.State X) : Fin 4 → X := ![x 3, x 6, x 8, x 9]

theorem embed_restrict (x : FourSimplex.State X) : embed (restrictS x) (restrictE x) = x := by
  funext i
  fin_cases i <;> rfl

theorem restrictS_embed (s : RefactorizationPrinciple.State X) (e : Fin 4 → X) :
    restrictS (embed s e) = s := by
  funext i
  fin_cases i <;> rfl

theorem restrictE_embed (s : RefactorizationPrinciple.State X) (e : Fin 4 → X) :
    restrictE (embed s e) = e := by
  funext i
  fin_cases i <;> rfl

/-- The fifth support acts by `T` on the slots `3, 6, 8` and keeps slot `9`. -/
def stepRest (T : Triple X → Triple X) (e : Fin 4 → X) : Fin 4 → X :=
  ![(T (e 0, e 1, e 2)).1, (T (e 0, e 1, e 2)).2.1, (T (e 0, e 1, e 2)).2.2, e 3]

variable (T : Triple X → Triple X) (s : RefactorizationPrinciple.State X) (e : Fin 4 → X)

open RefactorizationPrinciple in
theorem stepA_embed : stepA (suspend T) (embed s e) = embed (step₁₂₃ T s) e := by
  funext i
  fin_cases i <;> simp [stepA, onQuadruple, readQuadruple, embed, suspend, step₁₂₃, onTriple,
    readTriple]

open RefactorizationPrinciple in
theorem stepB_embed : stepB (suspend T) (embed s e) = embed (step₁₂₄ T s) e := by
  funext i
  fin_cases i <;> simp [stepB, onQuadruple, readQuadruple, embed, suspend, step₁₂₄, onTriple,
    readTriple]

open RefactorizationPrinciple in
theorem stepC_embed : stepC (suspend T) (embed s e) = embed (step₁₃₄ T s) e := by
  funext i
  fin_cases i <;> simp [stepC, onQuadruple, readQuadruple, embed, suspend, step₁₃₄, onTriple,
    readTriple]

open RefactorizationPrinciple in
theorem stepD_embed : stepD (suspend T) (embed s e) = embed (step₂₃₄ T s) e := by
  funext i
  fin_cases i <;> simp [stepD, onQuadruple, readQuadruple, embed, suspend, step₂₃₄, onTriple,
    readTriple]

theorem stepE_embed : stepE (suspend T) (embed s e) = embed s (stepRest T e) := by
  funext i
  fin_cases i <;> simp [stepE, onQuadruple, readQuadruple, embed, suspend, stepRest]

/-- The left 4-simplex path of `suspend T` is the left tetrahedron path of `T` on the slots
`0, 1, 2, 4, 5, 7`, and `T` on the slots `3, 6, 8`. -/
theorem leftPath_embed :
    FourSimplex.leftPath (suspend T) (embed s e) =
      embed (RefactorizationPrinciple.leftPath T s) (stepRest T e) := by
  rw [FourSimplex.leftPath, stepA_embed, stepB_embed, stepC_embed, stepD_embed, stepE_embed]
  rfl

/-- The right 4-simplex path of `suspend T` is the right tetrahedron path of `T` on the slots
`0, 1, 2, 4, 5, 7`, and `T` on the slots `3, 6, 8`. -/
theorem rightPath_embed :
    FourSimplex.rightPath (suspend T) (embed s e) =
      embed (RefactorizationPrinciple.rightPath T s) (stepRest T e) := by
  rw [FourSimplex.rightPath, stepE_embed, stepD_embed, stepC_embed, stepB_embed, stepA_embed]
  rfl

/-- **Reduction.** The functional 4-simplex equation of `suspend T` at the state `embed s e`
is equivalent to the functional tetrahedron equation of `T` at `s`. -/
theorem fourSimplex_iff :
    FourSimplex.leftPath (suspend T) (embed s e) = FourSimplex.rightPath (suspend T) (embed s e) ↔
      RefactorizationPrinciple.leftPath T s = RefactorizationPrinciple.rightPath T s := by
  rw [leftPath_embed, rightPath_embed]
  constructor
  · intro h
    simpa only [restrictS_embed] using congrArg restrictS h
  · intro h
    rw [h]

/-- The ten local domain conditions of the two 4-simplex paths of `suspend T` at
`embed s e`: the eight tetrahedron-path conditions of `T` at `s`, the condition `D` on the
triple of slots `3, 6, 8`, and the condition `E` on the seven labels that occur as fourth
inputs. -/
theorem pathsRegular_of (D : Triple X → Prop) (E : X → Prop)
    (hs : RefactorizationPrinciple.PathsDomain T D s) (he : D (e 0, e 1, e 2))
    (h0 : E (e 0)) (h1 : E (e 1)) (h2 : E (e 2)) (h3 : E (e 3))
    (h0' : E (T (e 0, e 1, e 2)).1) (h1' : E (T (e 0, e 1, e 2)).2.1)
    (h2' : E (T (e 0, e 1, e 2)).2.2) :
    PathsRegular (suspend T) (SuspDomain D E) (embed s e) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := (TGL2Algebraic.pathsDomain_iff T D s).mp hs
  simp only [readTriple] at a1 a2 a3 a4 b1 b2 b3 b4
  simp only [PathsRegular, SuspDomain, stepA_embed, stepB_embed, stepC_embed, stepD_embed,
    stepE_embed]
  simp only [readQuadruple, embed, stepRest, Matrix.cons_val]
  exact ⟨⟨a1, h0⟩, ⟨a2, h1⟩, ⟨a3, h2⟩, ⟨a4, h3⟩, ⟨he, h3⟩, ⟨he, h3⟩, ⟨b1, h3⟩, ⟨b2, h2'⟩,
    ⟨b3, h1'⟩, ⟨b4, h0'⟩⟩

end IntegrableSystems.Simplex.GaugeFourSimplex
