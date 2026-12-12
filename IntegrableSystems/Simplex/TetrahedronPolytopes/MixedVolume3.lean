module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.CharMatrices
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Semantic mixed volume in dimension three

The ambient space carries product Lebesgue measure. Polarization is performed
in the reals, after taking ordinary volume, without truncated subtraction.
The empty-support convention is explicit. This file does not identify a
certificate checker with geometric mixed volume.
-/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

abbrev R3 := Fin 3 → ℝ

/-- Coordinatewise lattice embedding, as an additive homomorphism. -/
def embed : Z3 →+ R3 where
  toFun p i := (p i : ℝ)
  map_zero' := by ext i; simp
  map_add' p q := by ext i; simp

/-- The actual real convex hull of a finite lattice support. -/
def hull (A : Finset Z3) : Set R3 := convexHull ℝ (embed '' (A : Set Z3))

/-- Ordinary three-dimensional Lebesgue volume, with no factorial factor. -/
def supportVolume (A : Finset Z3) : ℝ := (volume (hull A)).toReal

/-- Real polarization with the paper's normalization: the self-value is six
 times ordinary volume. The empty-support value is zero. -/
def MV (A B C : Finset Z3) : ℝ :=
  if A = ∅ ∨ B = ∅ ∨ C = ∅ then 0 else
    supportVolume (A + B + C) - supportVolume (A + B) -
      supportVolume (A + C) - supportVolume (B + C) +
      supportVolume A + supportVolume B + supportVolume C

theorem hull_add (A B : Finset Z3) : hull (A + B) = hull A + hull B := by
  simp [hull, Finset.coe_add, Set.image_add, convexHull_add]

theorem hull_isCompact (A : Finset Z3) : IsCompact (hull A) :=
  (A.finite_toSet.image embed).isCompact_convexHull ℝ

theorem hull_measurable (A : Finset Z3) : MeasurableSet (hull A) :=
  (hull_isCompact A).measurableSet

theorem hull_volume_lt_top (A : Finset Z3) : volume (hull A) < ⊤ :=
  (hull_isCompact A).measure_lt_top

@[simp] theorem hull_eq_empty_iff (A : Finset Z3) : hull A = ∅ ↔ A = ∅ := by
  simp [hull]

/-- The semantic invariant depends only on the three convex hulls. -/
theorem MV_hull_congr {A B C A' B' C' : Finset Z3}
    (hA : hull A = hull A') (hB : hull B = hull B') (hC : hull C = hull C') :
    MV A B C = MV A' B' C' := by
  simp only [MV, ← hull_eq_empty_iff, supportVolume, hull_add, hA, hB, hC]

theorem hull_add_self (A : Finset Z3) : hull (A + A) = (2 : ℝ) • hull A := by
  rw [hull_add]
  simpa [hull, one_add_one_eq_two] using ((convex_convexHull ℝ (embed '' (A : Set Z3))).add_smul
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)).symm

theorem hull_add_self_add_self (A : Finset Z3) :
    hull (A + A + A) = (3 : ℝ) • hull A := by
  rw [hull_add, hull_add_self]
  simpa [hull, show (2 : ℝ) + 1 = 3 by norm_num] using ((convex_convexHull ℝ (embed '' (A : Set Z3))).add_smul
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)).symm

/-- Lebesgue homogeneity in the actual three-dimensional ambient space. -/
theorem hull_scaled_volume (A : Finset Z3) (r : ℝ) :
    (volume (r • hull A)).toReal = |r| ^ 3 * supportVolume A := by
  simp [Measure.addHaar_smul, ENNReal.toReal_mul, supportVolume, abs_pow]

theorem supportVolume_add_self (A : Finset Z3) :
    supportVolume (A + A) = 8 * supportVolume A := by
  simpa only [supportVolume, hull_add_self, show |(2 : ℝ)| ^ 3 = 8 by norm_num]
    using hull_scaled_volume A 2

theorem supportVolume_add_self_add_self (A : Finset Z3) :
    supportVolume (A + A + A) = 27 * supportVolume A := by
  simpa only [supportVolume, hull_add_self_add_self, show |(3 : ℝ)| ^ 3 = 27 by norm_num]
    using hull_scaled_volume A 3

/-- The normalization follows from actual Lebesgue homogeneity. -/
theorem MV_self (A : Finset Z3) : MV A A A = 6 * supportVolume A := by
  by_cases h : A = ∅
  · subst A
    simp [MV, supportVolume, hull]
  · simp [MV, h, supportVolume_add_self, supportVolume_add_self_add_self]
    ring

theorem supportVolume_translate (A : Finset Z3) (t : Z3) :
    supportVolume ({t} + A) = supportVolume A := by
  unfold supportVolume
  rw [hull_add]
  have ht : hull {t} = {embed t} := by simp [hull]
  rw [ht, Set.singleton_add, Set.image_add_left]
  simp

theorem support_translate_add (A B : Finset Z3) (a b : Z3) :
    ({a} + A) + ({b} + B) = {a + b} + (A + B) := by
  rw [add_add_add_comm]
  simp

/-- Independent translations of the three supports preserve mixed volume. -/
theorem MV_translate (A B C : Finset Z3) (a b c : Z3) :
    MV ({a} + A) ({b} + B) ({c} + C) = MV A B C := by
  simp only [MV, support_translate_add, supportVolume_translate,
    Finset.add_eq_empty, Finset.singleton_ne_empty, false_or]

end IntegrableSystems.Simplex.TetrahedronPolytopes
