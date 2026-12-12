module

public import IntegrableSystems.Simplex.GaugeClass.Tetrahedron
public import IntegrableSystems.Simplex.TGL2Birational.Witness

/-!
# The gauge element of the hyperplane counterexample

For the birational hyperplane family `[[b + c, b], [c, d]]` of `TGL2Birational` and its witness
state, the two tetrahedron endpoints `left4 ≠ right4` have labels related by the explicit gauge
element `witnessGauge` with

    p = (1/3, 1/3, -1, 1),   q = (1, 1, -1/3, -1/3),

over every field of characteristic zero (`witness_endpoint_gauge`). The left endpoint lies in
`Omega6` (`witness_omega6`), so this is the unique gauge element relating the endpoints, and it is
nontrivial (`witnessGauge_ne_one`), as the criterion `leftPath_eq_rightPath_iff` requires. The
failure of the tetrahedron equation is a residual global gauge: the local section meets each
three-factor torus orbit once, but the six-factor fibre through the endpoints meets the family
in at least two points.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TGL2Birational

variable (K : Type*) [Field K] [CharZero K]

/-- The gauge element relating the two endpoints of the witness. -/
noncomputable def witnessGauge : Gauge6 K :=
  (![Units.mk0 (1 / 3) (by norm_num), Units.mk0 (1 / 3) (by norm_num), Units.mk0 (-1) (by norm_num),
      1],
    ![1, 1, Units.mk0 (-1 / 3) (by norm_num), Units.mk0 (-1 / 3) (by norm_num)])

/-- The labels of the right endpoint are the gauge transform of the labels of the left endpoint.
-/
theorem witness_endpoint_gauge :
    labels block (rightPath (localMap (K := K)) (witness K)) =
      act6 (witnessGauge K) (labels block (leftPath (localMap (K := K)) (witness K))) := by
  rw [leftPath_witness, rightPath_witness]
  funext k
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [labels, act6, block, left4, right4, witnessGauge, dg] <;> norm_num

/-- The left endpoint of the witness lies in the open set of the six-factor gauge theorem. -/
theorem witness_omega6 : Omega6 (labels block (leftPath (localMap (K := K)) (witness K))) := by
  rw [leftPath_witness]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [labels, block, left4, Matrix.det_fin_two] <;> norm_num
  all_goals simp [labels, block, left4] <;> norm_num

/-- The relating gauge element is not trivial. -/
theorem witnessGauge_ne_one : witnessGauge K ≠ 1 := by
  intro h
  have := congrArg (fun g : Gauge6 K ↦ ((g.1 0 : Kˣ) : K)) h
  simp [witnessGauge] at this

/-- It is the only gauge element relating the endpoints. -/
theorem witness_gauge_unique (g : Gauge6 K)
    (hg : labels block (rightPath (localMap (K := K)) (witness K)) =
      act6 g (labels block (leftPath (localMap (K := K)) (witness K)))) :
    g = witnessGauge K :=
  act6_injective (witness_omega6 K).det_ne (hg.symm.trans (witness_endpoint_gauge K))

end IntegrableSystems.Simplex.GaugeClass
