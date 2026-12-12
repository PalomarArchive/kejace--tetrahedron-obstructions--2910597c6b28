module

public import IntegrableSystems.Simplex.TrackT.LaxFamilyObstruction
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic

/-!
# Four-label singular rank-one counterexample to `FolkloreClaimLax` (`|X| = 4`)

For any field `K` containing a primitive cube root of unity `ω` (`ω ^ 3 = 1`, `ω ≠ 1`),
the four singular rank-one `2 × 2` matrices
- `A 0 = !![1, 1; 0, 0]`
- `A 1 = !![ω ^ 2, ω; 0, 0]`
- `A 2 = !![ω, ω ^ 2; 0, 0]`
- `A 3 = !![0, ω; 0, 0]`

satisfy the literal global local Lax relation `emb12 (A u) * emb13 (A v) * emb23 (A w) =
emb23 (A z) * emb13 (A y) * emb12 (A x) ↔ (u, v, w) = map (x, y, z)` on all `4³ = 64` triples,
while `map` fails the tetrahedron equation on `![3, 0, 0, 0, 0, 0]`.

This improves the smallest known `T-LAX` counterexample carrier from `|X| = 7` (over `𝔽₂₉` / `ℂ`)
to `|X| = 4` over `𝔽₄ = GaloisField 2 2`, `𝔽₇ = ZMod 7`, and `ℂ` (characteristic `0`).
Combined with `TopRowRankOneLowerBound`, `|X| = 4` is the exact minimum carrier size for
top-row rank-one `T-LAX` counterexamples over every field.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP7Smallest.FourLabelRankOneLaxCounterexample

open GroupTetrahedronMaps RefactorizationPrinciple LocalUniqueness

/-! ## The four-label local map and its tetrahedron failure -/

/-- The unique local output on `Fin 4` (independent of the third input). -/
def map (q : Triple (Fin 4)) : Triple (Fin 4) :=
  match q.1, q.2.1 with
  | 0, 0 => (0, 0, 0)
  | 0, 1 => (0, 1, 1)
  | 0, 2 => (0, 2, 2)
  | 0, 3 => (0, 3, 3)
  | 1, 0 => (2, 2, 1)
  | 1, 1 => (2, 0, 2)
  | 1, 2 => (2, 1, 0)
  | 1, 3 => (0, 3, 3)
  | 2, 0 => (1, 1, 2)
  | 2, 1 => (1, 2, 0)
  | 2, 2 => (1, 0, 1)
  | 2, 3 => (0, 3, 3)
  | 3, 0 => (2, 3, 1)
  | 3, 1 => (2, 3, 2)
  | 3, 2 => (2, 3, 0)
  | 3, 3 => (0, 3, 3)

/-- Left tetrahedron path on `![3, 0, 0, 0, 0, 0]`. -/
theorem left_path_control :
    leftPath map ![3, 0, 0, 0, 0, 0] = ![1, 2, 2, 3, 1, 0] := by
  decide

/-- Right tetrahedron path on the same state. -/
theorem right_path_control :
    rightPath map ![3, 0, 0, 0, 0, 0] = ![1, 1, 2, 3, 1, 0] := by
  decide

/-- The four-label local map fails the tetrahedron equation. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap map := by
  intro h
  have h1 := congrFun (left_path_control.symm.trans ((h _).trans right_path_control)) 1
  exact (by decide : (2 : Fin 4) ≠ 1) h1

/-! ## Uniform realization over any field with a primitive cube root of unity -/

section FieldRealization

variable {K : Type*} [Field K]

/-- First-row entries `a(x)` and `b(x)` for the four rank-one matrices. -/
def entryA (ω : K) : Fin 4 → K
  | 0 => 1
  | 1 => ω ^ 2
  | 2 => ω
  | 3 => 0

def entryB (ω : K) : Fin 4 → K
  | 0 => 1
  | 1 => ω
  | 2 => ω ^ 2
  | 3 => ω

/-- The four singular rank-one `2 × 2` matrices. -/
def matrix (ω : K) (x : Fin 4) : Matrix (Fin 2) (Fin 2) K :=
  !![entryA ω x, entryB ω x; 0, 0]

/-- Every matrix in the family is singular. -/
theorem matrix_det (ω : K) (x : Fin 4) : (matrix ω x).det = 0 := by
  simp [matrix, Matrix.det_fin_two]

/-- The literal `3 × 3` embedded local Lax equation reduces to three scalar equations. -/
theorem local_iff_entries (ω : K) (q q' : Triple (Fin 4)) :
    (emb12 (matrix ω q'.1) * emb13 (matrix ω q'.2.1) * emb23 (matrix ω q'.2.2) =
        emb23 (matrix ω q.2.2) * emb13 (matrix ω q.2.1) * emb12 (matrix ω q.1)) ↔
      entryA ω q'.1 * entryA ω q'.2.1 = entryA ω q.1 * entryA ω q.2.1 ∧
      entryB ω q'.1 * entryA ω q'.2.2 = entryB ω q.1 * entryA ω q.2.1 ∧
      entryB ω q'.1 * entryB ω q'.2.2 = entryB ω q.2.1 := by
  simp [matrix, emb12, emb13, emb23, mul_comm, and_assoc]
  intro _ _ _
  ext i
  fin_cases i <;> rfl

/-- Helper facts for a primitive cube root of unity `ω`. -/
private theorem cubeRoot_facts {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) :
    ω ≠ 0 ∧ ω ^ 2 ≠ 0 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω ∧ ω ^ 4 = ω := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0] at hω3
    norm_num at hω3
  have hω20 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hω21 : ω ^ 2 ≠ 1 := by
    intro h2
    have : ω = 1 := by
      calc
        ω = ω * 1 := (mul_one ω).symm
        _ = ω * ω ^ 2 := by rw [h2]
        _ = ω ^ 3 := by ring
        _ = 1 := hω3
    exact hω1 this
  have hω2ω : ω ^ 2 ≠ ω := by
    intro h2
    exact hω1 (mul_left_cancel₀ hω0 (by simpa [sq] using h2))
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  exact ⟨hω0, hω20, hω21, hω2ω, hω4⟩

/-- The four matrices are pairwise distinct whenever `ω` is a primitive cube root of unity. -/
theorem matrix_injective {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) :
    Function.Injective (matrix ω) := by
  obtain ⟨hω0, hω20, hω21, hω2ω, -⟩ := cubeRoot_facts hω3 hω1
  intro x y hxy
  have hA : entryA ω x = entryA ω y := by
    simpa [matrix] using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hxy
  fin_cases x <;> fin_cases y <;> simp only [entryA] at hA
  all_goals first
    | rfl
    | exact absurd hA one_ne_zero
    | exact absurd hA.symm one_ne_zero
    | exact absurd hA hω1
    | exact absurd hA.symm hω1
    | exact absurd hA hω21
    | exact absurd hA.symm hω21
    | exact absurd hA hω2ω
    | exact absurd hA.symm hω2ω
    | exact absurd hA hω0
    | exact absurd hA.symm hω0
    | exact absurd hA hω20
    | exact absurd hA.symm hω20

/-- Existence: `map q` satisfies the three scalar equations for every input `q`. -/
theorem entries_map {ω : K} (hω3 : ω ^ 3 = 1) (q : Triple (Fin 4)) :
    entryA ω (map q).1 * entryA ω (map q).2.1 = entryA ω q.1 * entryA ω q.2.1 ∧
    entryB ω (map q).1 * entryA ω (map q).2.2 = entryB ω q.1 * entryA ω q.2.1 ∧
    entryB ω (map q).1 * entryB ω (map q).2.2 = entryB ω q.2.1 := by
  have h4 : ω ^ 4 = ω := by
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  rcases q with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> simp [map, entryA, entryB]
  all_goals try constructor
  all_goals try constructor
  all_goals ring_nf
  all_goals simp [hω3, h4]

/-- Explicit value of the ratio `entryA ω w / entryB ω w` on `Fin 4`. -/
private theorem ratio_val {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) (w : Fin 4) :
    entryA ω w / entryB ω w = match w with | 0 => 1 | 1 => ω | 2 => ω ^ 2 | 3 => 0 := by
  obtain ⟨hω0, hω20, -, -, -⟩ := cubeRoot_facts hω3 hω1
  fin_cases w <;> simp only [entryA, entryB]
  · simp
  · field_simp [hω0]
  · field_simp [hω20]; exact hω3.symm
  · simp

/-- Uniqueness: on `Fin 4`, the three scalar equations determine `q'` uniquely from `q`. -/
theorem entries_unique {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) (q q' : Triple (Fin 4))
    (h1 : entryA ω q'.1 * entryA ω q'.2.1 = entryA ω q.1 * entryA ω q.2.1)
    (h2 : entryB ω q'.1 * entryA ω q'.2.2 = entryB ω q.1 * entryA ω q.2.1)
    (h3 : entryB ω q'.1 * entryB ω q'.2.2 = entryB ω q.2.1) : q' = map q := by
  obtain ⟨hω0, hω20, hω21, hω2ω, -⟩ := cubeRoot_facts hω3 hω1
  have hA_inj : Function.Injective (entryA ω) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [entryA] at hab
    all_goals first
      | rfl | exact absurd hab one_ne_zero | exact absurd hab.symm one_ne_zero
      | exact absurd hab hω1 | exact absurd hab.symm hω1
      | exact absurd hab hω21 | exact absurd hab.symm hω21
      | exact absurd hab hω2ω | exact absurd hab.symm hω2ω
      | exact absurd hab hω0 | exact absurd hab.symm hω0
      | exact absurd hab hω20 | exact absurd hab.symm hω20
  have hB_ne : ∀ a : Fin 4, entryB ω a ≠ 0 := by
    intro a; fin_cases a <;> simp only [entryB]
    · exact one_ne_zero
    · exact hω0
    · exact hω20
    · exact hω0
  have hmap := entries_map hω3 q
  set m := map q
  have h1' : entryA ω q'.1 * entryA ω q'.2.1 = entryA ω m.1 * entryA ω m.2.1 := h1.trans hmap.1.symm
  have h2' : entryB ω q'.1 * entryA ω q'.2.2 = entryB ω m.1 * entryA ω m.2.2 := h2.trans hmap.2.1.symm
  have h3' : entryB ω q'.1 * entryB ω q'.2.2 = entryB ω m.1 * entryB ω m.2.2 := h3.trans hmap.2.2.symm
  -- Step 1: deduce `q'.2.2 = m.2.2` from the ratio `entryA / entryB`.
  have hratio : entryA ω q'.2.2 / entryB ω q'.2.2 = entryA ω m.2.2 / entryB ω m.2.2 := by
    have hb1 := hB_ne q'.1
    have hb2 := hB_ne m.1
    have hbw1 := hB_ne q'.2.2
    have hbw2 := hB_ne m.2.2
    field_simp
    apply mul_left_cancel₀ hb1
    apply mul_left_cancel₀ hb2
    linear_combination entryB ω m.2.2 * entryB ω m.1 * h2' - entryA ω m.2.2 * entryB ω m.1 * h3'
  have hw : q'.2.2 = m.2.2 := by
    rw [ratio_val hω3 hω1, ratio_val hω3 hω1] at hratio
    generalize q'.2.2 = w1 at hratio
    generalize m.2.2 = w2 at hratio
    fin_cases w1 <;> fin_cases w2 <;> simp only at hratio
    all_goals first
      | rfl | exact absurd hratio one_ne_zero | exact absurd hratio.symm one_ne_zero
      | exact absurd hratio hω1 | exact absurd hratio.symm hω1
      | exact absurd hratio hω21 | exact absurd hratio.symm hω21
      | exact absurd hratio hω2ω | exact absurd hratio.symm hω2ω
      | exact absurd hratio hω0 | exact absurd hratio.symm hω0
      | exact absurd hratio hω20 | exact absurd hratio.symm hω20
  -- Step 2: deduce `entryB ω q'.1 = entryB ω m.1`.
  have hbu : entryB ω q'.1 = entryB ω m.1 := by
    rw [hw] at h3'
    exact mul_right_cancel₀ (hB_ne m.2.2) h3'
  -- Step 3: deduce `q'.1 = m.1`.
  have hm_u : m.1 ≠ 3 ∧ (m.1 = 1 → m.2.1 ≠ 3) := by
    rcases q with ⟨x, y, z⟩
    fin_cases x <;> fin_cases y <;> simp [m, map]
  have hu : q'.1 = m.1 := by
    have hq1_ne3 : q'.1 ≠ 3 := by
      intro h3u
      rw [h3u] at hbu h1'
      simp only [entryA, entryB, zero_mul] at hbu h1'
      have hm1 : m.1 = 1 := by
        generalize m.1 = u0 at hbu hm_u
        fin_cases u0 <;> simp only at hbu
        · exact absurd hbu hω1
        · rfl
        · exact absurd hbu.symm hω2ω
        · exact absurd rfl hm_u.1
      have hm2 : m.2.1 ≠ 3 := hm_u.2 hm1
      rw [hm1] at h1'
      have ha1 : entryA ω 1 ≠ 0 := by simpa only [entryA] using hω20
      have ha2 : entryA ω m.2.1 ≠ 0 := by
        generalize m.2.1 = v0 at hm2
        fin_cases v0 <;> simp only [entryA]
        · exact one_ne_zero
        · exact hω20
        · exact hω0
        · exact absurd rfl hm2
      exact mul_ne_zero ha1 ha2 h1'.symm
    generalize q'.1 = u1 at hbu hq1_ne3
    generalize m.1 = u2 at hbu hm_u
    fin_cases u1 <;> fin_cases u2 <;> simp only [entryB] at hbu
    all_goals first
      | rfl | exact absurd rfl hq1_ne3 | exact absurd rfl hm_u.1
      | exact absurd hbu hω1 | exact absurd hbu.symm hω1
      | exact absurd hbu hω21 | exact absurd hbu.symm hω21
      | exact absurd hbu hω2ω | exact absurd hbu.symm hω2ω
  -- Step 4: deduce `q'.2.1 = m.2.1`.
  have hau_ne : entryA ω m.1 ≠ 0 := by
    have hne := hm_u.1
    generalize m.1 = u2 at hne
    fin_cases u2 <;> simp only [entryA]
    · exact one_ne_zero
    · exact hω20
    · exact hω0
    · exact absurd rfl hne
  have hv : q'.2.1 = m.2.1 := by
    rw [hu] at h1'
    exact hA_inj (mul_left_cancel₀ hau_ne h1')
  exact Prod.ext hu (Prod.ext hv hw)

/-- The literal global local iff for the four-label singular Lax family. -/
theorem local_iff_map {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) (q q' : Triple (Fin 4)) :
    (emb12 (matrix ω q'.1) * emb13 (matrix ω q'.2.1) * emb23 (matrix ω q'.2.2) =
        emb23 (matrix ω q.2.2) * emb13 (matrix ω q.2.1) * emb12 (matrix ω q.1)) ↔
      q' = map q := by
  rw [local_iff_entries]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact entries_unique hω3 hω1 q q' h1 h2 h3
  · rintro rfl
    exact entries_map hω3 q

/-- `FolkloreClaimLax K (Fin 4)` fails over every field `K` containing a primitive cube root of
unity. -/
theorem not_folkloreClaimLax_of_cubeRoot {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) :
    ¬ FolkloreClaimLax K (Fin 4) :=
  fun h ↦ not_isTetrahedronMap (h (matrix ω) map (local_iff_map hω3 hω1))

end FieldRealization

/-! ## Concrete specializations: `𝔽₇`, `𝔽₄`, and `ℂ` -/

/-- `FolkloreClaimLax` fails on `Fin 4` over the prime field `ZMod 7` (`ω = 2`). -/
theorem not_folkloreClaimLax_zmod7 : ¬ FolkloreClaimLax (ZMod 7) (Fin 4) := by
  have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h21 : (2 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact not_folkloreClaimLax_of_cubeRoot (K := ZMod 7) (ω := 2) h23 h21

/-- `FolkloreClaimLax` fails on `Fin 4` over the four-element field `GaloisField 2 2`. -/
theorem not_folkloreClaimLax_galoisField4 : ¬ FolkloreClaimLax (GaloisField 2 2) (Fin 4) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]
    norm_num
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 2)ˣ) 3
    (by rw [Nat.card_units, hcard])
  have hg3 : (g : GaloisField 2 2) ^ 3 = 1 := by
    have hpow : g ^ 3 = 1 := by rw [← hg, pow_orderOf_eq_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow
  have hg1 : (g : GaloisField 2 2) ≠ 1 := by
    intro h1
    have hg_eq : g = 1 := Units.ext h1
    rw [hg_eq, orderOf_one] at hg
    norm_num at hg
  exact not_folkloreClaimLax_of_cubeRoot hg3 hg1

/-- `FolkloreClaimLax` fails on `Fin 4` over `ℂ` (characteristic zero). -/
theorem not_folkloreClaimLax_complex : ¬ FolkloreClaimLax ℂ (Fin 4) := by
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hω3 : ω ^ 3 = 1 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
      linear_combination (3 / 8 : ℝ) * hsq
    · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
      linear_combination -(Real.sqrt 3 / 8) * hsq
  have hω1 : ω ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [ω] at hre
    norm_num at hre
  exact not_folkloreClaimLax_of_cubeRoot hω3 hω1

end IntegrableSystems.Simplex.OP7Smallest.FourLabelRankOneLaxCounterexample
