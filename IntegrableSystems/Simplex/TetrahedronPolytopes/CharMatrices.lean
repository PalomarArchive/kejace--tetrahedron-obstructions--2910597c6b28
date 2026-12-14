module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Character matrices for the Newton-polytope classification

Coordinates are row vectors `(a, b, c)` on `H_d = {d = 0}` and `(a, c, d)` on `H_b = {b = 0}`.
The three slots have the order `(12, 13, 23)` on both sides. Each triple records the
three-factor gauge-torus characters (`T_F` for forward, `T_R` for reverse; Theorem 3.3 of
the manuscript) after a unimodular change of torus basis (`U ∈ GL₃(ℤ)`, `|det U| = 1`):
`d0F` (`U = !![-1,0,-1; 0,-1,0; 0,0,-1]`), `d0R` (`U = !![1,1,0; 0,0,1; 0,1,0]`),
`b0F` (`U = -1`), and `b0R` (`U = !![1,0,1; 0,1,0; 0,0,1]`).
These are algebraic identities; no mixed-volume evaluation is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

abbrev Z3 := Fin 3 → ℤ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ

def d0F : Fin 3 → Mat3 :=
  ![!![-1, 0, -1; 0, -1, 0; -1, 0, -1], !![1, 0, 1; 1, 0, 0; 0, 0, 0], !![0, 1, 0; 0, 1, 0; 0, 0, 1]]

def d0R : Fin 3 → Mat3 :=
  ![!![-1, -1, 0; -1, -1, 0; 0, 0, -1], !![1, 1, 0; 0, 0, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 0, 0, 1]]

def b0F : Fin 3 → Mat3 :=
  ![!![-1, 0, 0; -1, 0, 0; 0, -1, 0], !![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 0, 1; 0, 0, 1]]

def b0R : Fin 3 → Mat3 :=
  ![!![-1, 0, -1; 0, -1, 0; 0, -1, 0], !![1, 0, 1; 1, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 1, 0; 0, 0, 1]]

/-- Row-vector action of a character matrix. -/
def rowImage (B : Mat3) (m : Z3) : Z3 := Matrix.vecMul m B

/-- Signed determinant of the three image directions of one source segment. -/
def segmentDet (B : Fin 3 → Mat3) (m : Z3) : ℤ :=
  Matrix.det (Matrix.of (fun r c => rowImage (B r) m c))

theorem d0F_segmentDet (i j k : ℤ) :
    segmentDet d0F ![i, j, k] = -i * j * (i + j) := by
  unfold segmentDet
  rw [Matrix.det_fin_three]
  simp [rowImage, d0F, Matrix.vecMul, dotProduct,
    Fin.sum_univ_succ]
  ring

theorem d0R_segmentDet (i j k : ℤ) :
    segmentDet d0R ![i, j, k] = i * k * (i + k) := by
  unfold segmentDet
  rw [Matrix.det_fin_three]
  simp [rowImage, d0R, Matrix.vecMul, dotProduct,
    Fin.sum_univ_succ]
  ring

theorem b0F_segmentDet (i j k : ℤ) :
    segmentDet b0F ![i, j, k] = -i * k * (i - k) := by
  unfold segmentDet
  rw [Matrix.det_fin_three]
  simp [rowImage, b0F, Matrix.vecMul, dotProduct,
    Fin.sum_univ_succ]
  ring

theorem b0R_segmentDet (i j k : ℤ) :
    segmentDet b0R ![i, j, k] = -(i + j) * (i - k) * (j + k) := by
  unfold segmentDet
  rw [Matrix.det_fin_three]
  simp [rowImage, b0R, Matrix.vecMul, dotProduct,
    Fin.sum_univ_succ]
  ring

/-- The two basic integer cubics are even. -/
theorem even_cubic_add (x y : ℤ) : Even (x * y * (x + y)) := by
  simp only [Int.even_mul, Int.even_add]
  tauto

theorem even_cubic_sub (x y : ℤ) : Even (x * y * (x - y)) := by
  simp only [Int.even_mul, Int.even_sub]
  tauto

theorem d0F_segmentDet_even (i j k : ℤ) : Even (segmentDet d0F ![i, j, k]) := by
  simpa [d0F_segmentDet] using (even_cubic_add i j).neg

theorem d0R_segmentDet_even (i j k : ℤ) : Even (segmentDet d0R ![i, j, k]) := by
  simpa [d0R_segmentDet] using even_cubic_add i k

theorem b0F_segmentDet_even (i j k : ℤ) : Even (segmentDet b0F ![i, j, k]) := by
  simpa [b0F_segmentDet] using (even_cubic_sub i k).neg

theorem b0R_segmentDet_even (i j k : ℤ) : Even (segmentDet b0R ![i, j, k]) := by
  convert (even_cubic_sub (i + j) (j + k)).neg using 1
  simp only [b0R_segmentDet]
  ring

/-- Parity excludes both signs of a unit determinant. -/
theorem even_abs_ne_one {n : ℤ} (h : Even n) : |n| ≠ 1 := by
  intro hn
  obtain ⟨a, ha⟩ := h
  rcases le_total 0 n with hpos | hneg
  · rw [abs_of_nonneg hpos] at hn
    omega
  · rw [abs_of_nonpos hneg] at hn
    omega

/-- Coordinate form of the common plane and the four off-plane lines. -/
theorem d0_common_zero (i j k : ℤ) :
    (segmentDet d0F ![i, j, k] = 0 ∧ segmentDet d0R ![i, j, k] = 0) ↔
      i = 0 ∨ (j = 0 ∨ i + j = 0) ∧ (k = 0 ∨ i + k = 0) := by
  rw [d0F_segmentDet, d0R_segmentDet]
  simp only [mul_eq_zero, neg_eq_zero]
  tauto

theorem b0_common_zero (i j k : ℤ) :
    (segmentDet b0F ![i, j, k] = 0 ∧ segmentDet b0R ![i, j, k] = 0) ↔
      i = k ∨ (i = 0 ∨ k = 0) ∧ (i + j = 0 ∨ j + k = 0) := by
  rw [b0F_segmentDet, b0R_segmentDet]
  simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero]
  tauto

/-- Primitive generators of the four exceptional lines for d0. -/
def d0Lines : Fin 4 → Z3 :=
  ![![1, 0, 0], ![1, 0, -1], ![1, -1, 0], ![1, -1, -1]]

/-- Primitive generators of the four exceptional lines for b0. -/
def b0Lines : Fin 4 → Z3 :=
  ![![0, 0, 1], ![0, 1, -1], ![1, -1, 0], ![1, 0, 0]]

/-- Determinant with three explicit row vectors. -/
def detRows (u v w : Z3) : ℤ :=
  Matrix.det (Matrix.of ![u, v, w])

theorem d0Lines_unimodular : ∀ a b c : Fin 4,
    a ≠ b → a ≠ c → b ≠ c → |detRows (d0Lines a) (d0Lines b) (d0Lines c)| = 1 := by
  decide

theorem b0Lines_unimodular : ∀ a b c : Fin 4,
    a ≠ b → a ≠ c → b ≠ c → |detRows (b0Lines a) (b0Lines b) (b0Lines c)| = 1 := by
  decide

def d0Phi (m : Z3) : ℤ := m 0

def b0Phi (m : Z3) : ℤ := m 0 - m 2

theorem d0Lines_off_plane : ∀ a : Fin 4, d0Phi (d0Lines a) ≠ 0 := by decide

theorem b0Lines_off_plane : ∀ a : Fin 4, b0Phi (b0Lines a) ≠ 0 := by decide

end IntegrableSystems.Simplex.TetrahedronPolytopes
