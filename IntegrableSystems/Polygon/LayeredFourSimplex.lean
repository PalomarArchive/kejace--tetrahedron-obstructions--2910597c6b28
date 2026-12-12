module

public import IntegrableSystems.Polygon.PentagonTetrahedron
public import IntegrableSystems.Simplex.FourSimplex

/-!
# Pair separation in the Kashaev–Sergeev four-factor construction

For arbitrary pair maps `S` and `B`, the direct-map expression
`B₁₃ P₀₁ P₂₃ S₁₃` separates the two alternating coordinate pairs.
This is a statement about the construction in q-alg/9607032, §1, (1.9).
Pair separation is not identified with the distinct C2 slaved-fourth-factor condition.
The four-simplex identity is proved under explicit pentagon/dual/mixed hypotheses.
No scalar 5-cube consistency is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Polygon.LayeredFourSimplex

open IntegrableSystems.Simplex
open IntegrableSystems.Polygon.PentagonTetrahedron

variable {X : Type*}

/-- The direct-map formula `B₁₃ P₀₁ P₂₃ S₁₃` on four coordinates. -/
def construction (S B : PairMap X) : Function.End (Fin 4 → X) :=
  pair B 1 3 * swap 0 1 * swap 2 3 * pair S 1 3

/-- The even output coordinates depend only on odd input coordinates, and conversely. -/
def PairSeparated (F : (Fin 4 → X) → (Fin 4 → X)) : Prop :=
  (∀ x y, x 1 = y 1 → x 3 = y 3 → F x 0 = F y 0 ∧ F x 2 = F y 2) ∧
  (∀ x y, x 0 = y 0 → x 2 = y 2 → F x 1 = F y 1 ∧ F x 3 = F y 3)

/-- The four output coordinates of the KS construction, as a quadruple map. -/
def quadruple (S B : PairMap X) (q : Quadruple X) : Quadruple X :=
  let s := S (q.2.1, q.2.2.2)
  let b := B (q.1, q.2.2.1)
  (s.1, b.1, s.2, b.2)

/-- KS (1.5)–(1.7) imply the four-simplex identity for the separated construction (1.9). -/
theorem fourSimplex_quadruple (S B : PairMap X)
    (hp : Pentagon S) (hd : DualPentagon B) (hm : Mixed S B) (x : FourSimplex.State X) :
    FourSimplex.leftPath (quadruple S B) x = FourSimplex.rightPath (quadruple S B) x := by
  funext i
  have hP := congrFun (hp 0 1 2 (by simp [Distinct3])) ![x 4, x 6, x 9, x 0, x 0, x 0]
  have hD := congrFun (hd 0 1 2 (by simp [Distinct3])) ![x 0, x 2, x 7, x 0, x 0, x 0]
  have hM := congrFun (hm 0 1 2 3 (by simp [Distinct4])) ![x 1, x 5, x 3, x 8, x 0, x 0]
  fin_cases i
  · exact (congrFun hP 0).symm
  · exact (congrFun hM 0).symm
  · exact (congrFun hP 1).symm
  · exact (congrFun hM 1).symm
  · exact congrFun hD 0
  · exact (congrFun hM 2).symm
  · exact congrFun hD 1
  · exact (congrFun hP 2).symm
  · exact (congrFun hM 3).symm
  · exact congrFun hD 2

/-- The two input pairs remain separate in the complete four-coordinate output. -/
theorem construction_apply (S B : PairMap X) (x : Fin 4 → X) :
    construction S B x =
      ![(S (x 1, x 3)).1, (B (x 0, x 2)).1, (S (x 1, x 3)).2, (B (x 0, x 2)).2] := by
  funext i
  fin_cases i <;> rfl

/-- Every member of the KS four-factor construction is pair-separated, without any
pentagon assumptions. This is a restriction on this named construction only. -/
theorem construction_pairSeparated (S B : PairMap X) : PairSeparated (construction S B) := by
  constructor <;> intro x y hx hy <;> simp [construction_apply, hx, hy]

/-- A map with cross-pair coupling cannot be a member of this construction. -/
theorem not_constructible_of_not_pairSeparated
    (F : (Fin 4 → X) → (Fin 4 → X)) (hF : ¬ PairSeparated F) :
    ¬ ∃ S B : PairMap X, construction S B = F :=
  fun ⟨S, B, h⟩ ↦ hF (h ▸ construction_pairSeparated S B)

/-- The quadruple used in the four-simplex theorem is exactly the supported KS formula. -/
theorem construction_eq_onQuadruple (S B : PairMap X) :
    construction S B = onQuadruple (quadruple S B) (0 : Fin 4) 1 2 3 := by
  funext x i
  fin_cases i <;> rfl

end IntegrableSystems.Polygon.LayeredFourSimplex
