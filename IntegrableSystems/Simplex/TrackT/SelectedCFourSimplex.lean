module

public import IntegrableSystems.Simplex.TrackT.SelectedCPathDenominators

/-!
# The selected C map satisfies the charted 4-simplex equation

Primary source: Chirkov–Konstantinou-Rizos, arXiv:2403.17070, Proposition 4.5.
The proof uses the ten actual local charts and all forty scalar input coordinates.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- The last forward local step reaches the explicit common normal state. -/
theorem cLeftE_step (s : FourSimplex.State (Fin 4 → K)) (h : CPathChart s) :
    FourSimplex.stepE selectedC (cLeft4 s) = cNormalState s := by
  have hd := cLeftE_denom s h
  simp [cLeft4] at hd
  simp [FourSimplex.stepE, onQuadruple, readQuadruple, selectedC, cU, cV, cW, cR,
    hd, cLeft4, cNormalState, Function.update, funext_iff, Fin.forall_fin_succ]
  field_simp [h.h30, h.h02, h.h12, h.h80, h.h32, h.h22, h.h91, h.h33, h.h13,
    h.hp0, h.hp1, h.hp2, h.hp3, h.hp5]
  trivial

set_option maxHeartbeats 2000000 in
/-- Each remaining local step follows its explicit intermediate-state formula. -/
theorem cRemaining_steps (s : FourSimplex.State (Fin 4 → K)) (h : CPathChart s) :
    FourSimplex.stepA selectedC s = cLeft1 s ∧
    FourSimplex.stepB selectedC (cLeft1 s) = cLeft2 s ∧
    FourSimplex.stepC selectedC (cLeft2 s) = cLeft3 s ∧
    FourSimplex.stepD selectedC (cLeft3 s) = cLeft4 s ∧
    FourSimplex.stepE selectedC s = cRight1 s ∧
    FourSimplex.stepD selectedC (cRight1 s) = cRight2 s ∧
    FourSimplex.stepC selectedC (cRight2 s) = cRight3 s ∧
    FourSimplex.stepB selectedC (cRight3 s) = cRight4 s ∧
    FourSimplex.stepA selectedC (cRight4 s) = cNormalState s := by
  have hd := cIntermediate_denoms s h
  simp [cLeft1, cLeft2, cLeft3, cRight1, cRight2, cRight3, cRight4] at hd
  rcases hd with ⟨hLB, hLC, hLD, hRD, hRC, hRB, hRA⟩
  have hLA : cDenom (s 0) (s 1) (s 2) (s 3) = cPathP0 s := rfl
  have hRE : cDenom (s 3) (s 6) (s 8) (s 9) = cPathP4 s := rfl
  simp [FourSimplex.stepA, FourSimplex.stepB, FourSimplex.stepC, FourSimplex.stepD,
    FourSimplex.stepE, onQuadruple, readQuadruple, selectedC, cU, cV, cW, cR,
    hLA, hLB, hLC, hLD, hRE, hRD, hRC, hRB, hRA, cLeft1, cLeft2, cLeft3, cLeft4,
    cRight1, cRight2, cRight3, cRight4, cNormalState, Function.update, funext_iff,
    Fin.forall_fin_succ]
  field_simp [h.h30, h.h02, h.h60, h.h12, h.h80, h.h90, h.h32, h.h22, h.h91, h.h33,
    h.h13, h.hp0, h.hp1, h.hp2, h.hp3, h.hp4, h.hp5]
  trivial

/-- Both five-step compositions equal the same explicit forty-coordinate state. -/
theorem cPaths_eq_normalState (s : FourSimplex.State (Fin 4 → K)) (h : CPathChart s) :
    FourSimplex.leftPath selectedC s = cNormalState s ∧
      FourSimplex.rightPath selectedC s = cNormalState s := by
  rcases cRemaining_steps s h with ⟨hLA, hLB, hLC, hLD, hRE, hRD, hRC, hRB, hRA⟩
  simp [FourSimplex.leftPath, FourSimplex.rightPath, hLA, hLB, hLC, hLD, hRE, hRD,
    hRC, hRB, hRA, cLeftE_step s h]

/-- The displayed selected C map satisfies its named actual-chart 4-simplex obligation. -/
theorem selectedC_fourSimplex : CFourSimplexObligation K :=
  fun s h ↦
    let hn := cPaths_eq_normalState s (cPathChart_of_pathsRegular s h)
    hn.1.trans hn.2.symm

/-- The ten actual selected-C charts are simultaneously nonempty over the rationals. -/
theorem selectedC_pathsRegular_rational_control :
    FourSimplex.PathsRegular selectedC (fun q ↦ CRegular q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun (_ : Fin 10) (_ : Fin 4) ↦ (1 : ℚ)) := by
  norm_num [FourSimplex.PathsRegular, FourSimplex.stepA, FourSimplex.stepB,
    FourSimplex.stepC, FourSimplex.stepD, FourSimplex.stepE, onQuadruple, readQuadruple,
    selectedC, CRegular, cU, cV, cW, cR, cDenom, Function.update]

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.Selected
