module

public import IntegrableSystems.Simplex.TrackT.C2EmbeddingObstructions

/-!
# The two literal C2 Sergeev maps in the raw shape-A local relation

Source: Konstantinou-Rizos, arXiv:2303.13333, section 3.1, equations (10)
and (11), with generator `(1,p/q,k/p,0,q)`. We use those literal maps;
the intervening unnumbered Step III display has a separate printed `w₁`
versus `w₂` discrepancy. Only the full local matrix relation is proved here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.C2SergeevLocal

open LocalTetrahedron3x3 C2EmbeddingObstructions

variable {K : Type*} [Field K]

/-- The denominator common to the two literal section-3.1 maps. -/
def sergeevDenom (x y z : Pair K) : K := x.1 * z.1 + y.1 * z.2

/-- The literal first Sergeev pair map, equation (10). -/
def sergeev10 (k : K) (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := sergeevDenom x y z
  ((x.1 * y.1 * z.2 / d, x.2), (x.1 * z.1 / k, y.2 * z.2 / t.2),
    (x.2 * t.2 * d / (x.1 * y.2 * z.2), t.2),
    (t.1 * y.2 * z.2 / (x.2 * t.2), z.2))

/-- The literal second Sergeev pair map, equation (11). -/
def sergeev11 (k : K) (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := sergeevDenom x y z
  ((x.1 * y.1 * z.2 / d, x.2), (x.1 * z.1 / k, z.2),
    (x.2 * d / (x.1 * z.2), y.2), (t.1 * z.2 / x.2, t.2 * z.2 / y.2))

/-- The nonzero parameter, pair torus, and common denominator chart. -/
def SergeevRegular (k : K) (q : Quadruple (Pair K)) : Prop :=
  k ≠ 0 ∧ PairTorus q ∧ sergeevDenom q.1 q.2.1 q.2.2.1 ≠ 0

/-- The actual shape-A local equation with the exact section-3.1 generator. -/
def SergeevLocal (k : K) (q o : Quadruple (Pair K)) : Prop :=
  LocalEquation shapeA
    (sergeevEmbedding k q.1) (sergeevEmbedding k q.2.1)
    (sergeevEmbedding k q.2.2.1) (sergeevEmbedding k q.2.2.2)
    (sergeevEmbedding k o.1) (sergeevEmbedding k o.2.1)
    (sergeevEmbedding k o.2.2.1) (sergeevEmbedding k o.2.2.2)

/-- Literal map (10) solves the full local matrix relation on its recorded chart. -/
theorem sergeev10_local (k : K) (q : Quadruple (Pair K)) (h : SergeevRegular k q) :
    SergeevLocal k q (sergeev10 k q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨hk, ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp only [SergeevLocal, localEquation_shapeA_iff, CorrA, sergeev10,
    sergeevEmbedding, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hk, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD]
  simp [sergeevDenom, add_comm]

/-- Literal map (11) solves the same full local relation. -/
theorem sergeev11_local (k : K) (q : Quadruple (Pair K)) (h : SergeevRegular k q) :
    SergeevLocal k q (sergeev11 k q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨hk, ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp only [SergeevLocal, localEquation_shapeA_iff, CorrA, sergeev11,
    sergeevEmbedding, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hk, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD]
  simp [sergeevDenom, add_comm]

/-- Formula (10) has nonzero output coordinates, including every embedding pivot. -/
theorem sergeev10_output_torus (k : K) (q : Quadruple (Pair K))
    (h : SergeevRegular k q) : PairTorus (sergeev10 k q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨hk, ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp [PairTorus, sergeev10, hk, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD]

/-- Formula (11) has the same output nonzero guarantee on the common chart. -/
theorem sergeev11_output_torus (k : K) (q : Quadruple (Pair K))
    (h : SergeevRegular k q) : PairTorus (sergeev11 k q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨hk, ⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp [PairTorus, sergeev11, hk, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD]

/-- At parameter one, the rational all-ones input belongs to the actual chart. -/
theorem sergeev_regular_control : SergeevRegular (1 : ℚ) electricOnes := by
  norm_num [SergeevRegular, PairTorus, electricOnes, sergeevDenom]

/-- The literal `w₁` equation in the unnumbered Step III display, before (10). -/
def PrintedIntermediateW1 (q o : Quadruple (Pair K)) : Prop :=
  o.2.2.1.1 = o.2.2.1.1 * q.1.2 * sergeevDenom q.1 q.2.1 q.2.2.1 /
    (q.1.1 * q.2.1.2 * q.2.2.1.2)

/-- Both valid local outputs violate the separate printed intermediate `w₁` equation. -/
theorem printed_intermediate_counterexample :
    ¬ PrintedIntermediateW1 (electricOnes (K := ℚ)) (sergeev10 1 electricOnes) ∧
    ¬ PrintedIntermediateW1 (electricOnes (K := ℚ)) (sergeev11 1 electricOnes) := by
  norm_num [PrintedIntermediateW1, electricOnes, sergeev10, sergeev11, sergeevDenom]

end IntegrableSystems.Simplex.TrackT.C2SergeevLocal
