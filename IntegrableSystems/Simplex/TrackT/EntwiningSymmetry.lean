module

public import IntegrableSystems.Simplex.TrackT.EntwiningTetrahedron

/-!
# The exact symmetry hypothesis split for first-type entwining equations

Kassotakis, arXiv:2410.06888, §2, Theorem 2.1. The four endpoint
equations use simultaneous symmetry alone. The four mixed equations
require additional hypotheses; they are false in the printed generality,
as the imported finite counterexamples show.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.EntwiningSymmetry

open RefactorizationPrinciple GroupTetrahedronMaps EntwiningTetrahedron

variable {X : Type*}

private def map123 (φ : X → X) (s : State X) : State X :=
  ![φ (s 0), φ (s 1), φ (s 2), s 3, s 4, s 5]

private def map356 (φ : X → X) (s : State X) : State X :=
  ![s 0, s 1, φ (s 2), s 3, φ (s 4), φ (s 5)]

private theorem symmetry_apply (T : Triple X → Triple X) (φ : X → X)
    (hφ : Symmetry T φ) (a b c : X) :
    T (φ a, φ b, φ c) = (φ (T (a, b, c)).1, φ (T (a, b, c)).2.1,
      φ (T (a, b, c)).2.2) := hφ (a, b, c)

/-- Source equation `es1` holds for every simultaneous symmetry on an arbitrary set. -/
theorem es1 (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) :
    Entwining T (pre 0 T φ) (pre 0 T φ) (pre 0 T φ) := by
  intro s
  have hl : EntwiningTetrahedron.leftPath T (pre 0 T φ) (pre 0 T φ) (pre 0 T φ) s =
      RefactorizationPrinciple.leftPath T (map123 φ s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, mapCoordinate, map123, symmetry_apply T φ hφ]
  have hr : EntwiningTetrahedron.rightPath T (pre 0 T φ) (pre 0 T φ) (pre 0 T φ) s =
      RefactorizationPrinciple.rightPath T (map123 φ s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, mapCoordinate, map123]
  rw [hl, hr]
  exact hT _

/-- Source equation `es2` holds without injectivity or surjectivity of the symmetry. -/
theorem es2 (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) :
    Entwining T (post 0 T φ) (post 0 T φ) (post 0 T φ) := by
  intro s
  have hl : EntwiningTetrahedron.leftPath T (post 0 T φ) (post 0 T φ) (post 0 T φ) s =
      map123 φ (RefactorizationPrinciple.leftPath T s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        post, mapCoordinate, map123]
  have hr : EntwiningTetrahedron.rightPath T (post 0 T φ) (post 0 T φ) (post 0 T φ) s =
      map123 φ (RefactorizationPrinciple.rightPath T s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        post, mapCoordinate, map123, symmetry_apply T φ hφ]
  rw [hl, hr, hT s]

/-- Source equation `es5` holds for every simultaneous symmetry. -/
theorem es5 (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) :
    Entwining (pre 2 T φ) (pre 2 T φ) (pre 2 T φ) T := by
  intro s
  have hl : EntwiningTetrahedron.leftPath (pre 2 T φ) (pre 2 T φ) (pre 2 T φ) T s =
      RefactorizationPrinciple.leftPath T (map356 φ s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, mapCoordinate, map356]
  have hr : EntwiningTetrahedron.rightPath (pre 2 T φ) (pre 2 T φ) (pre 2 T φ) T s =
      RefactorizationPrinciple.rightPath T (map356 φ s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, mapCoordinate, map356, symmetry_apply T φ hφ]
  rw [hl, hr]
  exact hT _

/-- Source equation `es8`, correcting its repeated-index typo to placement 145. -/
theorem es8 (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) :
    Entwining (post 2 T φ) (post 2 T φ) (post 2 T φ) T := by
  intro s
  have hl : EntwiningTetrahedron.leftPath (post 2 T φ) (post 2 T φ) (post 2 T φ) T s =
      map356 φ (RefactorizationPrinciple.leftPath T s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        post, mapCoordinate, map356, symmetry_apply T φ hφ]
  have hr : EntwiningTetrahedron.rightPath (post 2 T φ) (post 2 T φ) (post 2 T φ) T s =
      map356 φ (RefactorizationPrinciple.rightPath T s) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        post, mapCoordinate, map356]
  rw [hl, hr, hT s]

private def map1 (φ : X → X) (s : State X) : State X :=
  ![φ (s 0), s 1, s 2, s 3, s 4, s 5]

private def map45 (φ : X → X) (s : State X) : State X :=
  ![s 0, s 1, s 2, φ (s 3), φ (s 4), s 5]

private def map24 (φ : X → X) (s : State X) : State X :=
  ![s 0, φ (s 1), s 2, φ (s 3), s 4, s 5]

private def map6 (φ : X → X) (s : State X) : State X :=
  ![s 0, s 1, s 2, s 3, s 4, φ (s 5)]

private theorem involutive_apply (φ : X → X) (hi : Function.Involutive φ) (a : X) :
    φ (φ a) = a := hi a

private theorem symmetry_twoLast (T : Triple X → Triple X) (φ : X → X)
    (hφ : Symmetry T φ) (hi : Function.Involutive φ) (a b c : X) :
    T (a, φ b, φ c) = (φ (T (φ a, b, c)).1, φ (T (φ a, b, c)).2.1,
      φ (T (φ a, b, c)).2.2) := by
  simpa only [involutive_apply φ hi] using symmetry_apply T φ hφ (φ a) b c

private theorem symmetry_oneFirst (T : Triple X → Triple X) (φ : X → X)
    (hφ : Symmetry T φ) (hi : Function.Involutive φ) (a b c : X) :
    T (φ a, b, c) = (φ (T (a, φ b, φ c)).1, φ (T (a, φ b, φ c)).2.1,
      φ (T (a, φ b, φ c)).2.2) := by
  simpa only [involutive_apply φ hi] using symmetry_apply T φ hφ a (φ b) (φ c)

private theorem symmetry_oneLast (T : Triple X → Triple X) (φ : X → X)
    (hφ : Symmetry T φ) (hi : Function.Involutive φ) (a b c : X) :
    T (a, b, φ c) = (φ (T (φ a, φ b, c)).1, φ (T (φ a, φ b, c)).2.1,
      φ (T (φ a, φ b, c)).2.2) := by
  simpa only [involutive_apply φ hi] using symmetry_apply T φ hφ (φ a) (φ b) c

private theorem symmetry_twoFirst (T : Triple X → Triple X) (φ : X → X)
    (hφ : Symmetry T φ) (hi : Function.Involutive φ) (a b c : X) :
    T (φ a, φ b, c) = (φ (T (a, b, φ c)).1, φ (T (a, b, φ c)).2.1,
      φ (T (a, b, φ c)).2.2) := by
  simpa only [involutive_apply φ hi] using symmetry_apply T φ hφ a b (φ c)

/-- Corrected source `es3`: involutivity is an explicit additional sufficient hypothesis. -/
theorem es3_of_involutive (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) (hi : Function.Involutive φ) :
    Entwining (pre 0 T φ) T (post 1 T φ) (post 1 T φ) := by
  intro s
  have hl : EntwiningTetrahedron.leftPath (pre 0 T φ) T (post 1 T φ) (post 1 T φ) s =
      map45 φ (RefactorizationPrinciple.leftPath T (map1 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map45, map1]
  have hr : EntwiningTetrahedron.rightPath (pre 0 T φ) T (post 1 T φ) (post 1 T φ) s =
      map45 φ (RefactorizationPrinciple.rightPath T (map1 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map45, map1, symmetry_twoLast T φ hφ hi,
        involutive_apply φ hi]
  rw [hl, hr, hT (map1 φ s)]

/-- Corrected source `es4`, under the additional sufficient involutivity hypothesis. -/
theorem es4_of_involutive (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) (hi : Function.Involutive φ) :
    Entwining (pre 1 T φ) (pre 1 T φ) T (post 2 T φ) := by
  intro s
  have hl : EntwiningTetrahedron.leftPath (pre 1 T φ) (pre 1 T φ) T (post 2 T φ) s =
      map6 φ (RefactorizationPrinciple.leftPath T (map24 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map6, map24]
  have hr : EntwiningTetrahedron.rightPath (pre 1 T φ) (pre 1 T φ) T (post 2 T φ) s =
      map6 φ (RefactorizationPrinciple.rightPath T (map24 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map6, map24, symmetry_oneLast T φ hφ hi,
        involutive_apply φ hi]
  rw [hl, hr, hT (map24 φ s)]

/-- Corrected source `es6`, under the additional sufficient involutivity hypothesis. -/
theorem es6_of_involutive (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) (hi : Function.Involutive φ) :
    Entwining (post 0 T φ) T (pre 1 T φ) (pre 1 T φ) := by
  intro s
  have hl : EntwiningTetrahedron.leftPath (post 0 T φ) T (pre 1 T φ) (pre 1 T φ) s =
      map1 φ (RefactorizationPrinciple.leftPath T (map45 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map1, map45, symmetry_oneFirst T φ hφ hi,
        involutive_apply φ hi]
  have hr : EntwiningTetrahedron.rightPath (post 0 T φ) T (pre 1 T φ) (pre 1 T φ) s =
      map1 φ (RefactorizationPrinciple.rightPath T (map45 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map1, map45]
  rw [hl, hr, hT (map45 φ s)]

/-- Corrected source `es7`, under the additional sufficient involutivity hypothesis. -/
theorem es7_of_involutive (T : Triple X → Triple X) (φ : X → X)
    (hT : IsTetrahedronMap T) (hφ : Symmetry T φ) (hi : Function.Involutive φ) :
    Entwining (post 1 T φ) (post 1 T φ) T (pre 2 T φ) := by
  intro s
  have hl : EntwiningTetrahedron.leftPath (post 1 T φ) (post 1 T φ) T (pre 2 T φ) s =
      map24 φ (RefactorizationPrinciple.leftPath T (map6 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.leftPath, RefactorizationPrinciple.leftPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map24, map6, symmetry_twoFirst T φ hφ hi,
        involutive_apply φ hi]
  have hr : EntwiningTetrahedron.rightPath (post 1 T φ) (post 1 T φ) T (pre 2 T φ) s =
      map24 φ (RefactorizationPrinciple.rightPath T (map6 φ s)) := by
    funext i
    fin_cases i <;>
      simp [EntwiningTetrahedron.rightPath, RefactorizationPrinciple.rightPath,
        step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
        pre, post, mapCoordinate, map24, map6]
  rw [hl, hr, hT (map6 φ s)]

end IntegrableSystems.Simplex.TrackT.EntwiningSymmetry
