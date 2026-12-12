module

public import IntegrableSystems.Simplex.TrackT.C2EmbeddingObstructions

/-!
# Literal Hirota pair maps in the raw shape-A local relation

The sources are Konstantinou-Rizos, arXiv:2303.13333, sections 4.1 and 4.2,
equations (14)--(16) and (19), with their two distinct displayed generators.
Every denominator chart is recorded before substitution, including the output
embedding pivots. This file asserts local matrix relations, not four-simplex
identities or a uniqueness theorem for the raw correspondence.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.C2HirotaLocal

open LocalTetrahedron3x3 C2EmbeddingObstructions

variable {K : Type*} [Field K]

/-- The denominator in the noninvolutive Hirota map (19). -/
def hirota19Denom (x y z : Pair K) : K := x.1 * x.2 + y.2 * z.1

/-- The literal pair formula (19), in the source's four-factor order. -/
def hirota19 (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := hirota19Denom x y z
  ((x.1 * x.2 * y.1 / d, y.2), (d / x.2, x.2 * z.2),
    (y.1 * y.2 * z.1 / d, 1), (t.1 * x.2 / y.2, t.2 * z.2))

/-- A sufficient input chart for the map and every input embedding denominator. -/
def Hirota19Regular (q : Quadruple (Pair K)) : Prop :=
  PairTorus q ∧ hirota19Denom q.1 q.2.1 q.2.2.1 ≠ 0

/-- The matrix relation using the exact section-4.2 embedding. -/
def Hirota19Local (q o : Quadruple (Pair K)) : Prop :=
  LocalEquation shapeA
    (hirotaNoninvolutiveEmbedding q.1) (hirotaNoninvolutiveEmbedding q.2.1)
    (hirotaNoninvolutiveEmbedding q.2.2.1) (hirotaNoninvolutiveEmbedding q.2.2.2)
    (hirotaNoninvolutiveEmbedding o.1) (hirotaNoninvolutiveEmbedding o.2.1)
    (hirotaNoninvolutiveEmbedding o.2.2.1) (hirotaNoninvolutiveEmbedding o.2.2.2)

/-- Formula (19) solves the full raw local equation on the stated chart. -/
theorem hirota19_local (q : Quadruple (Pair K)) (h : Hirota19Regular q) :
    Hirota19Local q (hirota19 q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp only [Hirota19Local, localEquation_shapeA_iff, CorrA, hirota19,
    hirotaNoninvolutiveEmbedding, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hx₂, hy₂, hz₂, ht₂, hD]
  simp [hirota19Denom, add_comm]

/-- All output pair coordinates, hence all embedding pivots, are nonzero. -/
theorem hirota19_output_torus (q : Quadruple (Pair K)) (h : Hirota19Regular q) :
    PairTorus (hirota19 q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp [PairTorus, hirota19, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD]

/-- The input chart is nonempty over the rationals. -/
theorem hirota19_regular_control : Hirota19Regular (electricOnes (K := ℚ)) := by
  norm_num [Hirota19Regular, PairTorus, electricOnes, hirota19Denom]

/-- Both pair coordinates are recoverable from this source embedding. -/
theorem hirota19_embedding_injective :
    Function.Injective (hirotaNoninvolutiveEmbedding (K := K)) := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 4)

/-- The common denominator for section-4.1 formulas (14)--(16). -/
def hirotaDenom (x z : Pair K) : K := x.2 * z.1 + x.1 * z.2

/-- The recorded torus and denominator chart for formulas (15) and (16). -/
def HirotaRegular (q : Quadruple (Pair K)) : Prop :=
  PairTorus q ∧ hirotaDenom q.1 q.2.2.1 ≠ 0

/-- The one-parameter local correspondence (14), with the output scalar `w₂ = s`. -/
def hirotaLift (s : K) (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := hirotaDenom x z
  ((x.1 * y.1 * z.2 / d, y.2), (d / z.2, x.2),
    (s * x.2 * y.1 * z.1 / (y.2 * d), s),
    (t.1 * x.2 * z.2 / (s * y.2), t.2 * z.2 / s))

/-- The full local matrix equation for the section-4.1 embedding. -/
def HirotaLocal (q o : Quadruple (Pair K)) : Prop :=
  LocalEquation shapeA
    (hirotaEmbedding q.1) (hirotaEmbedding q.2.1)
    (hirotaEmbedding q.2.2.1) (hirotaEmbedding q.2.2.2)
    (hirotaEmbedding o.1) (hirotaEmbedding o.2.1)
    (hirotaEmbedding o.2.2.1) (hirotaEmbedding o.2.2.2)

/-- Every nonzero choice of the free scalar in (14) solves the raw local equation. -/
theorem hirotaLift_local (s : K) (hs : s ≠ 0)
    (q : Quadruple (Pair K)) (h : HirotaRegular q) :
    HirotaLocal q (hirotaLift s q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp only [HirotaLocal, localEquation_shapeA_iff, CorrA, hirotaLift,
    hirotaEmbedding, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hx₂, hy₂, hz₂, ht₂, hD, hs]
  simp [hirotaDenom, mul_comm]

/-- The entire one-parameter family has nonzero output pairs on this chart. -/
theorem hirotaLift_output_torus (s : K) (hs : s ≠ 0)
    (q : Quadruple (Pair K)) (h : HirotaRegular q) :
    PairTorus (hirotaLift s q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp [PairTorus, hirotaLift, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD, hs]

/-- The literal first section-4.1 map, equation (15). -/
def hirota15 (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := hirotaDenom x z
  ((x.1 * y.1 * z.2 / d, y.2), (d / z.2, x.2),
    (t.2 * x.2 * y.1 * z.1 / (y.2 * d), t.2),
    (t.1 * x.2 * z.2 / (t.2 * y.2), z.2))

/-- The literal second section-4.1 map, equation (16). -/
def hirota16 (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := hirotaDenom x z
  ((x.1 * y.1 * z.2 / d, y.2), (d / z.2, x.2),
    (x.2 * y.1 * z.1 * z.2 / (y.2 * d), z.2), (t.1 * x.2 / y.2, t.2))

/-- Formula (15) is the free local family with `s = t₂`, on its exact cancellation chart. -/
theorem hirota15_eq_lift (q : Quadruple (Pair K)) (ht : q.2.2.2.2 ≠ 0) :
    hirota15 q = hirotaLift q.2.2.2.2 q := by
  simp [hirota15, hirotaLift, ht]

/-- Formula (16) chooses `s = z₂` in the free local family. -/
theorem hirota16_eq_lift (q : Quadruple (Pair K)) (hz : q.2.2.1.2 ≠ 0) :
    hirota16 q = hirotaLift q.2.2.1.2 q := by
  simp [hirota16, hirotaLift, hz, mul_comm, mul_left_comm]
  simpa only [mul_assoc] using
    (mul_div_mul_right (q.1.2 * q.2.2.2.1) q.2.1.2 hz).symm

/-- Literal map (15) satisfies the full local relation. -/
theorem hirota15_local (q : Quadruple (Pair K)) (h : HirotaRegular q) :
    HirotaLocal q (hirota15 q) := by
  have ht := h.1.2.2.2.2.2.2.2
  rw [hirota15_eq_lift q ht]
  exact hirotaLift_local _ ht q h

/-- Literal map (16) satisfies the full local relation. -/
theorem hirota16_local (q : Quadruple (Pair K)) (h : HirotaRegular q) :
    HirotaLocal q (hirota16 q) := by
  have hz := h.1.2.2.2.2.2.1
  rw [hirota16_eq_lift q hz]
  exact hirotaLift_local _ hz q h

/-- Formula (15) has nonzero output embedding denominators and pair coordinates. -/
theorem hirota15_output_torus (q : Quadruple (Pair K)) (h : HirotaRegular q) :
    PairTorus (hirota15 q) := by
  have ht := h.1.2.2.2.2.2.2.2
  rw [hirota15_eq_lift q ht]
  exact hirotaLift_output_torus _ ht q h

/-- Formula (16) has nonzero output embedding denominators and pair coordinates. -/
theorem hirota16_output_torus (q : Quadruple (Pair K)) (h : HirotaRegular q) :
    PairTorus (hirota16 q) := by
  have hz := h.1.2.2.2.2.2.1
  rw [hirota16_eq_lift q hz]
  exact hirotaLift_output_torus _ hz q h

/-- The common section-4.1 chart is nonempty over the rationals. -/
theorem hirota_regular_control : HirotaRegular (electricOnes (K := ℚ)) := by
  norm_num [HirotaRegular, PairTorus, electricOnes, hirotaDenom]

/-- The free local parameter is recoverable as the second coordinate of the third output. -/
theorem hirotaLift_injective (q : Quadruple (Pair K)) :
    Function.Injective (fun s : K ↦ hirotaLift s q) := by
  intro s t h
  exact congrArg (fun o : Quadruple (Pair K) ↦ o.2.2.1.2) h

end IntegrableSystems.Simplex.TrackT.C2HirotaLocal
