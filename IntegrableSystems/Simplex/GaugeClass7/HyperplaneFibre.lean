module

public import IntegrableSystems.Simplex.GaugeClass4.LocalGauge

/-!
# Inside `{b = 0}` and `{d = 0}` the fibres of the triple product are forward-torus orbits

For blocks in the hyperplane `{b = 0}` (lower triangular) or `{d = 0}` (zero corner) with nonzero
remaining entries, two output triples with the same forward product
`A₁₂(u) A₁₃(v) A₂₃(w)` differ by an element of the forward torus of `GaugeClass4`:

    u' = u diag(e₁, e₂),   v' = diag(1/e₁, 1) v diag(1, f),   w' = diag(1/e₂, 1/f) w

(`fwd_fibre_lower`, `fwd_fibre_corner`; the converse is `GaugeClass4.fwd_prod_move`). So for a
label surface inside one of these hyperplanes the outputs of an input are the points of one
forward-torus orbit that lie in `X³`; this is the starting point of the mixed-volume count of
`docs/conjectures/s-rigid-hyperplanes.md`. Every field.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7

open Matrix GroupTetrahedronMaps GaugeClass

variable {K : Type*} [Field K]

/-- Forward fibres in the hyperplane `{b = 0}`. -/
theorem fwd_fibre_lower {U V W U' V' W' : Matrix (Fin 2) (Fin 2) K}
    (hU : U 0 1 = 0) (hV : V 0 1 = 0) (hW : W 0 1 = 0)
    (hU' : U' 0 1 = 0) (hV' : V' 0 1 = 0) (hW' : W' 0 1 = 0)
    (ha : U 0 0 ≠ 0) (hd : U 1 1 ≠ 0) (hA : V 0 0 ≠ 0) (hD : V 1 1 ≠ 0)
    (ha' : U' 0 0 ≠ 0) (hd' : U' 1 1 ≠ 0) (hD' : V' 1 1 ≠ 0)
    (h : emb12 U' * emb13 V' * emb23 W' = emb12 U * emb13 V * emb23 W) :
    ∃ e₁ e₂ f : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ f ≠ 0 ∧ U' = U * dg e₁ e₂ ∧
      V' = dg e₁⁻¹ 1 * V * dg 1 f ∧ W' = dg e₂⁻¹ f⁻¹ * W := by
  have e := fun i j ↦ congrFun (congrFun h i) j
  have h00 := e 0 0
  have h10 := e 1 0
  have h11 := e 1 1
  have h20 := e 2 0
  have h21 := e 2 1
  have h22 := e 2 2
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, hU, hV, hW, hU', hV', hW']
    at h00 h10 h11 h20 h21 h22
  have hc : U' 1 0 * U 0 0 = U 1 0 * U' 0 0 := by
    have : V 0 0 * (U' 1 0 * U 0 0 - U 1 0 * U' 0 0) = 0 := by
      linear_combination (-(U' 1 0)) * h00 + U' 0 0 * h10
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA
    · linear_combination h
  refine ⟨U' 0 0 / U 0 0, U' 1 1 / U 1 1, V' 1 1 / V 1 1, div_ne_zero ha' ha,
    div_ne_zero hd' hd, div_ne_zero hD' hD, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, hU, hU', hV,
        hV', hW, hW']
    all_goals (try field_simp)
    all_goals first
        | ring1
        | linear_combination hc
        | linear_combination h00
        | linear_combination h11
        | linear_combination h20
        | linear_combination h21
        | linear_combination h22
        | linear_combination -hc
        | linear_combination -h00
        | linear_combination -h11
        | linear_combination -h20
        | linear_combination -h21
        | linear_combination -h22

/-- Forward fibres in the hyperplane `{d = 0}`. -/
theorem fwd_fibre_corner {U V W U' V' W' : Matrix (Fin 2) (Fin 2) K}
    (hU : U 1 1 = 0) (hV : V 1 1 = 0) (hW : W 1 1 = 0)
    (hU' : U' 1 1 = 0) (hV' : V' 1 1 = 0) (hW' : W' 1 1 = 0)
    (ha : U 0 0 ≠ 0) (hb : U 0 1 ≠ 0) (hc0 : U 1 0 ≠ 0) (hA : V 0 0 ≠ 0)
    (hγ : W 1 0 ≠ 0)
    (ha' : U' 0 0 ≠ 0) (hb' : U' 0 1 ≠ 0) (hγ' : W' 1 0 ≠ 0)
    (h : emb12 U' * emb13 V' * emb23 W' = emb12 U * emb13 V * emb23 W) :
    ∃ e₁ e₂ f : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ f ≠ 0 ∧ U' = U * dg e₁ e₂ ∧
      V' = dg e₁⁻¹ 1 * V * dg 1 f ∧ W' = dg e₂⁻¹ f⁻¹ * W := by
  have e := fun i j ↦ congrFun (congrFun h i) j
  have h00 := e 0 0
  have h01 := e 0 1
  have h02 := e 0 2
  have h10 := e 1 0
  have h11 := e 1 1
  have h20 := e 2 0
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, hU, hV, hW, hU', hV', hW']
    at h00 h01 h02 h10 h11 h20
  have hc : U' 1 0 * U 0 0 = U 1 0 * U' 0 0 := by
    have : V 0 0 * (U' 1 0 * U 0 0 - U 1 0 * U' 0 0) = 0 := by
      linear_combination (-(U' 1 0)) * h00 + U' 0 0 * h10
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA
    · linear_combination h
  have hB : V' 0 1 * W' 1 0 * U' 0 0 = V 0 1 * W 1 0 * U 0 0 := by
    have : U 1 0 * (V' 0 1 * W' 1 0 * U' 0 0 - V 0 1 * W 1 0 * U 0 0) = 0 := by
      linear_combination (-(V' 0 1 * W' 1 0)) * hc + U 0 0 * h11
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc0
    · linear_combination h
  have hα : W' 0 0 * U' 0 1 = W 0 0 * U 0 1 := by linear_combination h01 - hB
  refine ⟨U' 0 0 / U 0 0, U' 0 1 / U 0 1, W 1 0 / W' 1 0, div_ne_zero ha' ha,
    div_ne_zero hb' hb, div_ne_zero hγ hγ', ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, hU, hU', hV,
        hV', hW, hW']
    all_goals (try field_simp)
    all_goals first
        | ring1
        | linear_combination hc
        | linear_combination hB
        | linear_combination hα
        | linear_combination h00
        | linear_combination h02
        | linear_combination h20
        | linear_combination -hc
        | linear_combination -hB
        | linear_combination -hα
        | linear_combination -h00
        | linear_combination -h02
        | linear_combination -h20

end IntegrableSystems.Simplex.GaugeClass7
