module

public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import Mathlib.Algebra.Group.End

/-!
# The pentagon / ten-term construction of a tetrahedron map

The supported-map version of Kashaev–Sergeev, q-alg/9607032, §1, (1.5)–(1.8).
Products act rightmost first. The hypotheses below are the literal local identities
on distinct ordered supports in six coordinates. No inverse maps are required.

A tetrahedron identity does not supply a scalar lattice equation or a BHCC bridge.
-/

@[expose] public section

namespace IntegrableSystems.Polygon.PentagonTetrahedron

open IntegrableSystems.Simplex
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps

variable {X : Type*}

/-- A map of an ordered pair. -/
abbrev PairMap (X : Type*) := X × X → X × X

/-- Apply a pair map to two ordered coordinates, leaving the other coordinates fixed. -/
def pair {ι : Type*} [DecidableEq ι] (S : PairMap X) (i j : ι) :
    Function.End (ι → X) := fun x k ↦
  if k = i then (S (x i, x j)).1 else if k = j then (S (x i, x j)).2 else x k

/-- Interchange two coordinates. -/
def swap {ι : Type*} [DecidableEq ι] (i j : ι) : Function.End (ι → X) :=
  fun x k ↦ if k = i then x j else if k = j then x i else x k

/-- Three pairwise distinct ordered supports. -/
def Distinct3 (i j k : Fin 6) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- Four pairwise distinct ordered supports. -/
def Distinct4 (i j k l : Fin 6) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

/-- KS (1.5), on every distinct ordered triple of the six ambient coordinates. -/
def Pentagon (S : PairMap X) : Prop :=
  ∀ i j k : Fin 6, Distinct3 i j k →
    pair S i j * pair S i k * pair S j k = pair S j k * pair S i j

/-- KS (1.6), on every distinct ordered triple of the six ambient coordinates. -/
def DualPentagon (B : PairMap X) : Prop :=
  ∀ i j k : Fin 6, Distinct3 i j k →
    pair B j k * pair B i k * pair B i j = pair B i j * pair B j k

/-- KS (1.7), retaining the order of all five factors on each side. -/
def Mixed (S B : PairMap X) : Prop :=
  ∀ i j k l : Fin 6, Distinct4 i j k l →
    pair B i j * pair S i k * pair B i l * pair S j l * pair B k l =
      pair S j l * pair B k l * pair S i l * pair B i j * pair S i k

/-- The direct-map interpretation of KS (1.8): `B₁₃ P₂₃ S₁₃`. -/
def tetrahedron (S B : PairMap X) (q : Triple X) : Triple X :=
  let s := S (q.1, q.2.2)
  let b := B (s.1, q.2.1)
  (b.1, s.2, b.2)

private theorem word_identity {M : Type*} [Monoid M]
    (s12 s14 s15 s24 s35 b13 b15 b16 b25 b36 : M)
    (hp : s12 * s14 * s24 = s24 * s12)
    (hd : b36 * b16 * b13 = b13 * b36)
    (hm : b13 * s12 * b15 * s35 * b25 = s35 * b25 * s15 * b13 * s12)
    (h1 : Commute s14 b36) (h2 : Commute b15 b36) (h3 : Commute s12 b36)
    (h4 : Commute s14 s35) (h5 : Commute s14 b25)
    (h6 : Commute b16 s35) (h7 : Commute b16 b25)
    (h8 : Commute b13 s24) (h9 : Commute s15 s24) (h10 : Commute b16 s24) :
    b13 * s12 * b15 * s14 * b36 * s35 * b25 * s24 =
      b36 * s35 * b25 * s24 * b16 * s15 * b13 * s12 := by
  have htail := congrArg (fun a : M ↦ a * (s14 * s24)) hm
  simp only [mul_assoc] at *
  rw [h1.left_comm, h2.left_comm, h3.left_comm, h4.left_comm, h5.left_comm]
  rw [← mul_assoc b13 b36, ← hd]
  simp only [mul_assoc]
  rw [htail, h6.left_comm, h7.left_comm, hp, h8.left_comm, h9.left_comm, h10.left_comm]

/-- Supported maps on disjoint pairs commute; no algebraic hypotheses on the maps are needed. -/
theorem pair_commute {ι : Type*} [DecidableEq ι] (S B : PairMap X) (i j k l : ι)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (pair S i j) (pair B k l) := by
  funext x a
  change pair S i j (pair B k l x) a = pair B k l (pair S i j x) a
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hak : a = k <;>
    by_cases hal : a = l <;> simp_all [pair, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]

private def forwardWord (S B : PairMap X) : Function.End (Fin 6 → X) :=
  pair B 0 2 * pair S 0 1 * pair B 0 4 * pair S 0 3 *
    pair B 2 5 * pair S 2 4 * pair B 1 4 * pair S 1 3

private def backwardWord (S B : PairMap X) : Function.End (Fin 6 → X) :=
  pair B 2 5 * pair S 2 4 * pair B 1 4 * pair S 1 3 *
    pair B 0 5 * pair S 0 4 * pair B 0 2 * pair S 0 1

private theorem rightPath_eq_word (S B : PairMap X) (x : Fin 6 → X) :
    rightPath (tetrahedron S B) x =
      (forwardWord S B * swap (X := X) (1 : Fin 6) 2 * swap (X := X) (3 : Fin 6) 5) x := by
  funext i
  fin_cases i <;> rfl

private theorem leftPath_eq_word (S B : PairMap X) (x : Fin 6 → X) :
    leftPath (tetrahedron S B) x =
      (backwardWord S B * swap (X := X) (1 : Fin 6) 2 * swap (X := X) (3 : Fin 6) 5) x := by
  funext i
  fin_cases i <;> rfl

private theorem forwardWord_eq_backwardWord (S B : PairMap X)
    (hp : Pentagon S) (hd : DualPentagon B) (hm : Mixed S B) :
    forwardWord S B = backwardWord S B := by
  apply word_identity
  · exact hp 0 1 3 (by simp [Distinct3])
  · exact hd 0 2 5 (by simp [Distinct3])
  · exact hm 0 2 1 4 (by simp [Distinct4])
  all_goals apply pair_commute <;> decide

/-- KS (1.5)–(1.7) imply the tetrahedron equation for (1.8), for arbitrary set maps.
All hypotheses are explicit local supported identities; invertibility is unnecessary. -/
theorem isTetrahedronMap_tetrahedron (S B : PairMap X)
    (hp : Pentagon S) (hd : DualPentagon B) (hm : Mixed S B) :
    IsTetrahedronMap (tetrahedron S B) := by
  intro x
  rw [leftPath_eq_word, rightPath_eq_word, forwardWord_eq_backwardWord S B hp hd hm]

end IntegrableSystems.Polygon.PentagonTetrahedron
