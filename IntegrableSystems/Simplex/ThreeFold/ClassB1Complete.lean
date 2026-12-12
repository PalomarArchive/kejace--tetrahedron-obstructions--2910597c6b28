module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Line1
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA
public import IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenA
public import IntegrableSystems.Simplex.ThreeFold.ClassB1GenD

/-!
# Unconditional Elimination of Arbitrary-Degree Class `B₁` Three-Folds in `GL₂` (`Open Problem 1`)

This module combines the equal-valuation theorem `ClassB1Arb.classB1_eqVal_arb_fails_TE_and_PGL2`
with the exhaustive partition of all unequal valuation triples `(v₁, v₂, v₃) ∈ ℤ³ \ {(0, 0, 0)}`
(after normalizing `v₀ = 0, c₀ = c₃ = 1` via `ClassB1Jet.transport_b1_arb`):

- **Equal valuations (`v₁ = v₂ = v₃ = v₀`):** `ClassB1Arb.classB1_eqVal_arb_fails_TE_and_PGL2`.
- **Line 1 (`v₁ = v₂, v₃ = 0, v₁ ≠ 0`):** `ClassB1Line1.classB1_line1_norm`
  (covering `(-1, -1, 0)`, `v ≥ 1`, and `v ≤ -2`, both `c₁ ≠ c₂` and `c₁ = c₂`).
- **Plane A (`v₁ = v₂, 0 ≤ v₁, v₃ ≠ 0`):** `ClassB1PlaneA.classB1_planeA_norm` (12 chambers).
- **Plane B (`v₃ = 0, v₂ ≤ -2, v₁ ≠ v₂`):** `ClassB1PlaneB.classB1_planeB_norm` (12 chambers).
- **Generic half-space A (`v₃ ≤ v₁`, off Line 1 / Plane A / Plane B):** `ClassB1GenA.classB1_genA_norm`
  (12 generic chambers + 11 chambers on the intrinsic hyperplane `H_A : 2v₁ - v₂ - v₃ + 1 = 0`).
- **Generic half-space D (`v₁ < v₃`, off Line 1 / Plane A / Plane B):** `ClassB1GenD.classB1_genD_norm`
  (20 generic chambers + 22 chambers on the three intrinsic hyperplanes `H_D1, H_D2, H_D3`).

Main result: `classB1_arb_fails_TE_and_PGL2`, proving unconditionally (with ZERO valuation or
degree hypotheses) that every arbitrary-degree Class `B₁` three-fold over any characteristic-zero
field `K` fails both `GL₂`-TE and `PGL₂`-TE directly over `RatFunc K`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.ClassB1Complete

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge GaugeClass
open IntegrableSystems.Simplex.ThreeFold
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
open IntegrableSystems.Simplex.ThreeFold.ClassB1Jet
open IntegrableSystems.Simplex.ThreeFold.ClassB1Staged
open IntegrableSystems.Simplex.ThreeFold.ClassB1Line1
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneA
open IntegrableSystems.Simplex.ThreeFold.ClassB1PlaneB
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenA
open IntegrableSystems.Simplex.ThreeFold.ClassB1GenD

universe u

/-- Exhaustive normalized unequal-valuation elimination on `ℤ³ \ {(0, 0, 0)}`. -/
theorem classB1_uneq_norm {K : Type u} [Field K] [CharZero K]
    {F₀ F₁ F₂ F₃ : RatFunc K} {v₁ v₂ v₃ : ℤ} {c₁ c₂ : K}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hF₀ : HasOrdVal F₀ 0 1) (hF₁ : HasOrdVal F₁ v₁ c₁)
    (hF₂ : HasOrdVal F₂ v₂ c₂) (hF₃ : HasOrdVal F₃ v₃ 1)
    (hne : ¬(v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0)) :
    B1NormGoal F₀ F₁ F₂ F₃ := by
  by_cases hL1 : v₁ = v₂ ∧ v₃ = 0
  · exact classB1_line1_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hL1.1.symm hL1.2 (fun h ↦ hne ⟨h, by omega, hL1.2⟩)
  · by_cases hPA : v₁ = v₂ ∧ 0 ≤ v₁
    · exact classB1_planeA_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hPA.2 hPA.1.symm (fun h ↦ hL1 ⟨hPA.1, h⟩)
    · by_cases hPB : v₃ = 0 ∧ v₂ ≤ -2
      · exact classB1_planeB_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hPB.2 hPB.1 (fun h ↦ hL1 ⟨h, hPB.1⟩)
      · by_cases hd : v₃ ≤ v₁
        · exact classB1_genA_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hL1 hPA hPB hd
        · exact classB1_genD_norm hc1 hc2 hF₀ hF₁ hF₂ hF₃ hL1 hPA hPB (by omega)

/-- **Master Theorem (Open Problem 1, Unconditional):**
For EVERY field `K` of characteristic zero and EVERY four nonzero rational functions
`F₀, F₁, F₂, F₃ : RatFunc K` (with ZERO valuation or degree assumptions), the Class `B₁`
local refactorization map `localMapB1` fails BOTH the `GL₂` tetrahedron equation AND the
projective `PGL₂` tetrahedron equation directly over `RatFunc K`. -/
theorem classB1_arb_fails_TE_and_PGL2 {K : Type u} [Field K] [CharZero K]
    (F₀ F₁ F₂ F₃ : RatFunc K)
    (h0 : F₀ ≠ 0) (h1 : F₁ ≠ 0) (h2 : F₂ ≠ 0) (h3 : F₃ ≠ 0) :
    let ι := RatFunc.C.comp (RingHom.id K)
    let R := localMapB1 ι F₀ F₁ F₂ F₃
    ∃ st : State (Matrix (Fin 2) (Fin 2) (RatFunc K)),
      (∀ i, OnB1 ι F₀ F₁ F₂ F₃ (st i)) ∧
      PathsDomain R (B1Domain ι F₀ F₁ F₂ F₃) st ∧
      leftPath R st ≠ rightPath R st ∧
      ∃ slot : Fin 6, ∀ lam : RatFunc K, rightPath R st slot ≠ lam • leftPath R st slot := by
  obtain ⟨v₀, c₀, hF₀⟩ := ratFunc_exists_hasOrdVal h0
  obtain ⟨v₁, c₁, hF₁⟩ := ratFunc_exists_hasOrdVal h1
  obtain ⟨v₂, c₂, hF₂⟩ := ratFunc_exists_hasOrdVal h2
  obtain ⟨v₃, c₃, hF₃⟩ := ratFunc_exists_hasOrdVal h3
  by_cases heq : v₁ - v₀ = 0 ∧ v₂ - v₀ = 0 ∧ v₃ - v₀ = 0
  · have h1v : v₁ = v₀ := by omega
    have h2v : v₂ = v₀ := by omega
    have h3v : v₃ = v₀ := by omega
    rw [h1v] at hF₁; rw [h2v] at hF₂; rw [h3v] at hF₃
    exact classB1_eqVal_arb_fails_TE_and_PGL2 hF₀ hF₁ hF₂ hF₃
  · exact transport_b1_arb hF₀ hF₁ hF₂ hF₃ fun hG₀ hG₁ hG₂ hG₃ ↦
      classB1_uneq_norm (div_ne_zero hF₁.1 hF₃.1) (div_ne_zero hF₂.1 hF₀.1)
        hG₀ hG₁ hG₂ hG₃ heq

end IntegrableSystems.Simplex.ThreeFold.ClassB1Complete
