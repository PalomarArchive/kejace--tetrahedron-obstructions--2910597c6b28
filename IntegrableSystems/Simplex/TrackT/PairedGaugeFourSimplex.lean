module

public import IntegrableSystems.Simplex.FourSimplex
public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import Mathlib.Tactic

/-!
# Abstract paired gauge lift from a tetrahedron identity to a 4-simplex identity

The finite-word calculation separates the common core map from the two literal
A/B scalar flows. No property of a concrete rational matrix formula is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PairedGaugeFourSimplex

variable {K X : Type*} [Field K]

/-- The six core sites inside the ten-site four-simplex state. -/
def mainBlocks (s : FourSimplex.State (X × K)) : RefactorizationPrinciple.State X :=
  ![(s 0).1, (s 1).1, (s 2).1, (s 4).1, (s 5).1, (s 7).1]

/-- The common core update with either A or B scalar and fourth-block flow. -/
def pairedMap (R : Triple X → Triple X) (G : K → X → X) (isB : Bool)
    (q : Quadruple (X × K)) : Quadruple (X × K) :=
  let r := R (q.1.1, q.2.1.1, q.2.2.1.1)
  ((r.1, q.1.2), (r.2.1, q.2.1.2),
    (r.2.2, if isB then q.2.1.2 * q.2.2.2.2 else q.2.2.1.2),
    (G (q.2.1.2 / q.1.2) (if isB then q.2.2.1.1 else q.2.2.2.1),
      if isB then q.2.2.1.2 / q.2.1.2 else q.2.2.2.2))

/-- Total composition law for the diagonal gauge, including totalized zero inputs. -/
def GaugeMul (G : K → X → X) : Prop :=
  ∀ a b x, G a (G b x) = G (a * b) x

/-- Compatible gauge covariance is required only for nonzero gauge parameters. -/
def GaugeCovariant (R : Triple X → Triple X) (G : K → X → X) : Prop :=
  ∀ a c, a ≠ 0 → c ≠ 0 → ∀ x y z,
    R (G a x, G (a * c) y, G c z) =
      (G a (R (x, y, z)).1, G (a * c) (R (x, y, z)).2.1,
        G c (R (x, y, z)).2.2)

/-- Exactly the initial scalar slots needed to cancel the actual path ratios. -/
def ScalarChart (s : FourSimplex.State (X × K)) : Prop :=
  ∀ i : Fin 7, (s i.castSucc.castSucc.castSucc).2 ≠ 0

/-- The three ungauged inputs of the final tail core update. -/
def tailInputs (isB : Bool) (s : FourSimplex.State (X × K)) : Triple X :=
  if isB then ((s 2).1, (s 5).1, (s 7).1) else ((s 3).1, (s 6).1, (s 8).1)

/-- The common ten-site endpoint once the six core endpoint coordinates are supplied. -/
def normalForm (R : Triple X → Triple X) (G : K → X → X) (isB : Bool)
    (s : FourSimplex.State (X × K)) (p : RefactorizationPrinciple.State X) :
    FourSimplex.State (X × K) :=
  let t := R (tailInputs isB s)
  ![(p 0, (s 0).2),
    (p 1, (s 1).2),
    (p 2, if isB then (s 1).2 * (s 3).2 else (s 2).2),
    (G ((s 1).2 / (s 0).2) t.1, if isB then (s 2).2 / (s 1).2 else (s 3).2),
    (p 3, (s 4).2),
    (p 4, if isB then (s 4).2 * (s 6).2 else (s 5).2),
    (G ((s 4).2 / (s 0).2) t.2.1, if isB then (s 5).2 / (s 4).2 else (s 6).2),
    (p 5, if isB then (s 4).2 * (s 6).2 * (s 9).2 else (s 7).2),
    (G ((s 4).2 / (s 1).2) t.2.2,
      if isB then (s 5).2 * (s 8).2 / ((s 4).2 * (s 6).2) else (s 8).2),
    (if isB then G ((s 5).2 / (s 2).2) (s 7).1
      else G (((s 6).2 / (s 3).2) * ((s 5).2 / (s 2).2)) (s 9).1,
      if isB then (s 7).2 / (s 5).2 else (s 9).2)]

/-- The three ratios occurring in the tail update have precisely the covariance weights. -/
theorem covariance_ratios (R : Triple X → Triple X) (G : K → X → X)
    (hc : GaugeCovariant R G) (a b e : K) (ha : a ≠ 0) (hb : b ≠ 0) (he : e ≠ 0)
    (x y z : X) :
    R (G (b / a) x, G (e / a) y, G (e / b) z) =
      (G (b / a) (R (x, y, z)).1, G (e / a) (R (x, y, z)).2.1,
        G (e / b) (R (x, y, z)).2.2) := by
  have hr : b / a * (e / b) = e / a := by field_simp
  simpa only [hr] using hc (b / a) (e / b) (div_ne_zero hb ha) (div_ne_zero he hb) x y z


/-- The forward five-support path has the displayed endpoint normal form. -/
theorem left_normalForm (R : Triple X → Triple X) (G : K → X → X)
    (hm : GaugeMul G) (hc : GaugeCovariant R G) (isB : Bool)
    (s : FourSimplex.State (X × K)) (hs : ScalarChart s) :
    FourSimplex.leftPath (pairedMap R G isB) s =
      normalForm R G isB s (RefactorizationPrinciple.leftPath R (mainBlocks s)) := by
  dsimp only [GaugeMul] at hm
  have h0 : (s 0).2 ≠ 0 := hs 0
  have h1 : (s 1).2 ≠ 0 := hs 1
  have h2 : (s 2).2 ≠ 0 := hs 2
  have h3 : (s 3).2 ≠ 0 := hs 3
  have h4 : (s 4).2 ≠ 0 := hs 4
  have h5 : (s 5).2 ≠ 0 := hs 5
  have h6 : (s 6).2 ≠ 0 := hs 6
  have hv := covariance_ratios R G hc (s 0).2 (s 1).2 (s 4).2 h0 h1 h4
  cases isB
  all_goals funext i; fin_cases i
  all_goals simp [FourSimplex.leftPath, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE, onQuadruple, readQuadruple,
    pairedMap, normalForm, tailInputs, mainBlocks,
    RefactorizationPrinciple.leftPath, RefactorizationPrinciple.step₁₂₃,
    RefactorizationPrinciple.step₁₂₄, RefactorizationPrinciple.step₁₃₄,
    RefactorizationPrinciple.step₂₃₄, onTriple, readTriple, hv, hm]
  · field_simp
  · constructor
    · congr 1
      field_simp
    · field_simp


/-- The reverse five-support path reaches the same normal form with its core endpoint. -/
theorem right_normalForm (R : Triple X → Triple X) (G : K → X → X)
    (hm : GaugeMul G) (isB : Bool)
    (s : FourSimplex.State (X × K)) (hs : ScalarChart s) :
    FourSimplex.rightPath (pairedMap R G isB) s =
      normalForm R G isB s (RefactorizationPrinciple.rightPath R (mainBlocks s)) := by
  dsimp only [GaugeMul] at hm
  have h0 : (s 0).2 ≠ 0 := hs 0
  have h1 : (s 1).2 ≠ 0 := hs 1
  have h2 : (s 2).2 ≠ 0 := hs 2
  have h3 : (s 3).2 ≠ 0 := hs 3
  have h4 : (s 4).2 ≠ 0 := hs 4
  have h5 : (s 5).2 ≠ 0 := hs 5
  have h6 : (s 6).2 ≠ 0 := hs 6
  cases isB
  all_goals funext i; fin_cases i
  all_goals simp [FourSimplex.rightPath, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE, onQuadruple, readQuadruple,
    pairedMap, normalForm, tailInputs, mainBlocks,
    RefactorizationPrinciple.rightPath, RefactorizationPrinciple.step₁₂₃,
    RefactorizationPrinciple.step₁₂₄, RefactorizationPrinciple.step₁₃₄,
    RefactorizationPrinciple.step₂₃₄, onTriple, readTriple, hm]
  · rw [mul_comm]
  · ring
  · field_simp

/-- A core tetrahedron identity lifts to either selected paired four-simplex word. -/
theorem paired_paths_eq (R : Triple X → Triple X) (G : K → X → X)
    (hm : GaugeMul G) (hc : GaugeCovariant R G) (isB : Bool)
    (s : FourSimplex.State (X × K)) (hs : ScalarChart s)
    (hte : RefactorizationPrinciple.leftPath R (mainBlocks s) =
      RefactorizationPrinciple.rightPath R (mainBlocks s)) :
    FourSimplex.leftPath (pairedMap R G isB) s =
      FourSimplex.rightPath (pairedMap R G isB) s := by
  rw [left_normalForm R G hm hc isB s hs, right_normalForm R G hm isB s hs, hte]

end IntegrableSystems.Simplex.TrackT.PairedGaugeFourSimplex

