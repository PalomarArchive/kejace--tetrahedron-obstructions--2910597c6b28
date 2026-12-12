module

public import IntegrableSystems.Simplex.YBSubquotient.Criterion
public import IntegrableSystems.Simplex.GaugeClass7.TriGeneric

/-!
# Instantiating the Yang–Baxter subquotient criterion on the surface `X_g`

On the lower-triangular surface `X_g = {[[a, 0], [c, d]] : a d = d + g c − (1 + g) c d}` in its
chart `(t, d) ↦ [[1 + g t − (1 + g) t d, 0], [t d, d]]` (`GaugeClass7/TriFamily.lean`), slots
`(2, 3)` of the local map `Tri.localMap g` descend along `π(t, d) = d` to the autonomous pair map

    Y_g(x, y) = (g x y / (g + (1 + g) x (y − 1)),  (g + (1 + g) x (y − 1)) / g),

which equals `(g x y / ((1 + g) x (y − 1) + g), 1 + ((1 + g) / g) x (y − 1))` when `g ≠ 0`.

This file proves:
1. `ybMap_yb_on` and `generically_ybMap_yb`: `Y_g` satisfies the set-theoretic Yang–Baxter
   equation on the explicit open set `YBDomain g`, hence generically on `𝔸³` over every field of
   characteristic zero with `g ≠ 0` and `1 + g ≠ 0`.
2. `xg_descendsRight`: on `Tri.Domain g`, slots `(2, 3)` of `Tri.localMap g` descend along
   `Prod.snd` to `ybMap g`.
3. `xg_fibreLeftRigidAt`: every invertible block of `X_g` is left-rigid along its `d`-fibre.
4. `xg_tetrahedron_of_pathsDomain` and `xg_generically_tetrahedron`: instantiating
   `YBSubquotient.paths_eq_of_ybSubquotient_right` and
   `YBSubquotient.generically_tetrahedron_of_ybSubquotient_right_poly` yields a conceptual proof of
   the tetrahedron identity for `X_g` (both pointwise on `PathsDomain` over every field and
   generically over characteristic zero), reusing `TriFamily` and `TriGeneric` with no duplicated
   local-map boilerplate and no large intermediate polynomials.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.YBSubquotient.Xg

open Matrix MvPolynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open GaugeClass GaugeClass3 GaugeClass7
open TGL2Algebraic (Generically stateOf tripleOf evalBlock pairEquiv pairEquiv_apply mapTriple
  conjMap)

variable {K : Type*} [Field K] (g : K)

/-! ### The autonomous Yang–Baxter map `Y_g` -/

/-- The denominator `E(x, y) = g + (1 + g) x (y − 1)` of `Y_g`. -/
def ybDenom (x y : K) : K := g + (1 + g) * x * (y - 1)

/-- The autonomous pair map `Y_g` on the `d`-coordinate subquotient of `X_g`. -/
def ybMap (p : K × K) : K × K :=
  (g * p.1 * p.2 / ybDenom g p.1 p.2, ybDenom g p.1 p.2 / g)

/-- On `g ≠ 0`, the second component of `ybMap g` is `1 + ((1 + g) / g) * x * (y - 1)`. -/
theorem ybMap_snd_eq {x y : K} (hg : g ≠ 0) :
    (ybMap g (x, y)).2 = 1 + ((1 + g) / g) * x * (y - 1) := by
  simp only [ybMap, ybDenom]
  field_simp

/-- The cubic intermediate denominator `P(x, y, z) = g + (1 + g) x (y z − 1)`. -/
def ybP (x y z : K) : K := g + (1 + g) * x * (y * z - 1)

/-- The cubic intermediate denominator `Q(x, y, z) = g² + (1 + g)² x y (z − 1)`. -/
def ybQ (x y z : K) : K := g ^ 2 + (1 + g) ^ 2 * x * y * (z - 1)

/-- Explicit open domain on which both Yang–Baxter paths of `Y_g` are regular. -/
def YBDomain (z : Fin 3 → K) : Prop :=
  g ≠ 0 ∧ ybDenom g (z 0) (z 1) ≠ 0 ∧ ybDenom g (z 1) (z 2) ≠ 0 ∧
    ybP g (z 0) (z 1) (z 2) ≠ 0 ∧ ybQ g (z 0) (z 1) (z 2) ≠ 0

/-- **`Y_g` satisfies the Yang–Baxter equation on `YBDomain g`.** Holds over every field. -/
theorem ybMap_yb_on {z : Fin 3 → K} (hz : YBDomain g z) :
    ybLeft (ybMap g) z = ybRight (ybMap g) z := by
  obtain ⟨hg, hE01, hE12, hP, hQ⟩ := hz
  set x := z 0
  set y := z 1
  set w := z 2
  set E01 := ybDenom g x y
  set E12 := ybDenom g y w
  set P := ybP g x y w
  set Q := ybQ g x y w
  -- Left YB path: Y₂₃ ∘ Y₁₃ ∘ Y₁₂
  have l1 : onPair (ybMap g) 0 1 z = ![g * x * y / E01, E01 / g, w] := by
    funext i; fin_cases i <;> simp [onPair, readPair, ybMap, E01, x, y, w]
  have hEL2 : ybDenom g (g * x * y / E01) w = g * P / E01 := by
    dsimp only [ybDenom]
    field_simp
    dsimp only [P, ybP, E01, ybDenom]
    ring
  have l2 : onPair (ybMap g) 0 2 (onPair (ybMap g) 0 1 z) =
      ![g * x * y * w / P, E01 / g, P / E01] := by
    rw [l1]
    funext i
    fin_cases i <;> simp [onPair, readPair, ybMap, hEL2] <;> field_simp
  have hEL3 : ybDenom g (E01 / g) (P / E01) = Q / g := by
    dsimp only [ybDenom]
    field_simp
    dsimp only [Q, ybQ, P, ybP, E01, ybDenom]
    ring
  have l3 : ybLeft (ybMap g) z = ![g * x * y * w / P, g * P / Q, Q / g ^ 2] := by
    simp only [ybLeft]
    rw [l2]
    funext i
    fin_cases i <;> simp [onPair, readPair, ybMap, hEL3] <;> field_simp
  -- Right YB path: Y₁₂ ∘ Y₁₃ ∘ Y₂₃
  have r1 : onPair (ybMap g) 1 2 z = ![x, g * y * w / E12, E12 / g] := by
    funext i; fin_cases i <;> simp [onPair, readPair, ybMap, E12, x, y, w]
  have hER2 : ybDenom g x (E12 / g) = Q / g := by
    dsimp only [ybDenom]
    field_simp
    dsimp only [Q, ybQ, E12, ybDenom]
    ring
  have r2 : onPair (ybMap g) 0 2 (onPair (ybMap g) 1 2 z) =
      ![g * x * E12 / Q, g * y * w / E12, Q / g ^ 2] := by
    rw [r1]
    funext i
    fin_cases i <;> simp [onPair, readPair, ybMap, hER2] <;> field_simp
  have hER3 : ybDenom g (g * x * E12 / Q) (g * y * w / E12) = g ^ 2 * P / Q := by
    dsimp only [ybDenom]
    field_simp
    dsimp only [Q, ybQ, P, ybP, E12, ybDenom]
    ring
  have r3 : ybRight (ybMap g) z = ![g * x * y * w / P, g * P / Q, Q / g ^ 2] := by
    simp only [ybRight]
    rw [r2]
    funext i
    fin_cases i <;> simp [onPair, readPair, ybMap, hER3] <;> field_simp
  rw [l3, r3]

/-- The guard polynomial for `YBDomain g` on `𝔸³`. -/
noncomputable def ybGuardPoly : MvPolynomial (Fin 3) K :=
  (C g + C (1 + g) * X 0 * (X 1 - 1)) *
  (C g + C (1 + g) * X 1 * (X 2 - 1)) *
  (C g + C (1 + g) * X 0 * (X 1 * X 2 - 1)) *
  (C (g ^ 2) + C ((1 + g) ^ 2) * X 0 * X 1 * (X 2 - 1))

theorem ybGuardPoly_ne_zero (hg : g ≠ 0) : ybGuardPoly g ≠ 0 := by
  intro h
  have he := congrArg (eval (![0, 0, 0] : Fin 3 → K)) h
  simp only [ybGuardPoly, map_mul, map_add, map_sub, map_one, map_zero, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero] at he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg hg) hg) (pow_ne_zero 2 hg) he

/-- **`Y_g` is a generic Yang–Baxter map on `𝔸³`** over every field with `g ≠ 0`. -/
theorem generically_ybMap_yb (hg : g ≠ 0) :
    Generically fun z : Fin 3 → K ↦ ybLeft (ybMap g) z = ybRight (ybMap g) z := by
  refine ⟨ybGuardPoly g, ybGuardPoly_ne_zero g hg, fun z hz ↦ ybMap_yb_on g ?_⟩
  simp only [ybGuardPoly, map_mul, map_add, map_sub, map_one, eval_C, eval_X,
    mul_ne_zero_iff] at hz
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
  exact ⟨hg, h1, h2, h3, h4⟩

/-! ### Descent and fibre left-rigidity of `X_g` -/

/-- On `Tri.Domain g`, slots `(2, 3)` of `Tri.localMap g` descend along `Prod.snd` to `ybMap g`. -/
theorem xg_descendsRight : DescendsRight (Tri.localMap g) (Tri.Domain g) Prod.snd (ybMap g) := by
  intro q hq
  rw [Tri.localMap_eq g q hq]
  exact ⟨rfl, rfl⟩

/-- Every invertible block of `X_g` is left-rigid along its `d`-fibre. -/
theorem xg_fibreLeftRigidAt {l : Tri.Label K} (hdet : (Tri.block g l).det ≠ 0) :
    FibreLeftRigidAt (Tri.block g) Prod.snd l := by
  intro y α β hd hmat
  have h11 : y.2 = (β : K) * l.2 := by
    have h := congrFun (congrFun hmat 1) 1
    simpa [Tri.block, dg, Matrix.mul_apply, Fin.sum_univ_succ] using h
  have h10 : y.1 * y.2 = (β : K) * (l.1 * l.2) := by
    have h := congrFun (congrFun hmat 1) 0
    simpa [Tri.block, dg, Matrix.mul_apply, Fin.sum_univ_succ] using h
  have h00 : (1 + g * y.1 - (1 + g) * y.1 * y.2) =
      (α : K) * (1 + g * l.1 - (1 + g) * l.1 * l.2) := by
    have h := congrFun (congrFun hmat 0) 0
    simpa [Tri.block, dg, Matrix.mul_apply, Fin.sum_univ_succ] using h
  rw [Tri.block_det, Tri.blockDet, mul_ne_zero_iff] at hdet
  obtain ⟨ha, hl2⟩ := hdet
  have hβ : β = 1 := by
    apply Units.val_eq_one.mp
    rw [hd] at h11
    exact mul_right_cancel₀ hl2 (by linear_combination -h11)
  have ht : y.1 = l.1 := by
    rw [hβ, Units.val_one, one_mul, hd] at h10
    exact mul_right_cancel₀ hl2 h10
  have hα : α = 1 := by
    apply Units.val_eq_one.mp
    rw [ht, hd] at h00
    exact mul_right_cancel₀ ha (by linear_combination -h00)
  exact ⟨hα, hβ⟩

/-! ### Conceptual proof of the tetrahedron identity for `X_g` -/

/-- Every state in `PathsDomain (Tri.localMap g) (Tri.Domain g)` has its `(3, 4, 5)` projection
in `YBDomain g`. -/
theorem ybDomain_of_pathsDomain {s : State (Tri.Label K)}
    (hs : PathsDomain (Tri.localMap g) (Tri.Domain g) s) :
    YBDomain g (proj345 Prod.snd s) := by
  have hl1 : Tri.Domain g (leftInputs (Tri.localMap g) s 1) := (hs 1).1
  have hl2 : Tri.Domain g (leftInputs (Tri.localMap g) s 2) := (hs 2).1
  have hr0 : Tri.Domain g (rightInputs (Tri.localMap g) s 0) := (hs 0).2
  have hr1 : Tri.Domain g (rightInputs (Tri.localMap g) s 1) := (hs 1).2
  obtain ⟨hg, -, -, -, hE34, -⟩ := Tri.domain_facts g _ hl1
  obtain ⟨-, -, -, -, hEl2, -⟩ := Tri.domain_facts g _ hl2
  obtain ⟨-, -, -, -, hE45, -⟩ := Tri.domain_facts g _ hr0
  obtain ⟨-, -, -, -, hEr1, -⟩ := Tri.domain_facts g _ hr1
  have e34 : ybDenom g (s 3).2 (s 4).2 ≠ 0 := by
    simpa [leftInputs, step₁₂₃, onTriple, readTriple, Tri.polyE, ybDenom] using hE34
  have e45 : ybDenom g (s 4).2 (s 5).2 ≠ 0 := by
    simpa [rightInputs, readTriple, Tri.polyE, ybDenom] using hE45
  -- `(leftInputs 2).2.1.2 = (ybMap g ((s 3).2, (s 4).2)).1`, `(leftInputs 2).2.2.2 = (s 5).2`.
  have hstep1 : proj345 Prod.snd (step₁₂₄ (Tri.localMap g) (step₁₂₃ (Tri.localMap g) s)) =
      onPair (ybMap g) 0 1 (proj345 Prod.snd s) := by
    rw [proj345_step124 _ _ _ _ (xg_descendsRight g) hl1, proj345_step123]
  have hd3' : (leftInputs (Tri.localMap g) s 2).2.1.2 =
      g * (s 3).2 * (s 4).2 / ybDenom g (s 3).2 (s 4).2 := by
    have h := congrFun hstep1 0
    simpa [leftInputs, proj345, onPair, readPair, readTriple, ybMap] using h
  have hd5 : (leftInputs (Tri.localMap g) s 2).2.2.2 = (s 5).2 := by
    simp [leftInputs, step₁₂₄, step₁₂₃, onTriple, readTriple]
  have hP : ybP g (s 3).2 (s 4).2 (s 5).2 ≠ 0 := by
    intro hP0
    apply hEl2
    show ybDenom g (leftInputs (Tri.localMap g) s 2).2.1.2
      (leftInputs (Tri.localMap g) s 2).2.2.2 = 0
    rw [hd3', hd5]
    have hEq : ybDenom g (g * (s 3).2 * (s 4).2 / ybDenom g (s 3).2 (s 4).2) (s 5).2 =
        g * ybP g (s 3).2 (s 4).2 (s 5).2 / ybDenom g (s 3).2 (s 4).2 := by
      set E := ybDenom g (s 3).2 (s 4).2
      dsimp only [ybDenom]
      field_simp [e34]
      dsimp only [E, ybDenom, ybP]
      ring
    rw [hEq, hP0, mul_zero, zero_div]
  -- `(rightInputs 1).2.1.2 = (s 3).2`, `(rightInputs 1).2.2.2 = (ybMap g ((s 4).2, (s 5).2)).2`.
  have hstepR0 : proj345 Prod.snd (step₂₃₄ (Tri.localMap g) s) =
      onPair (ybMap g) 1 2 (proj345 Prod.snd s) :=
    proj345_step234 _ _ _ _ (xg_descendsRight g) hr0
  have hd3r : (rightInputs (Tri.localMap g) s 1).2.1.2 = (s 3).2 := by
    simp [rightInputs, step₂₃₄, onTriple, readTriple]
  have hd5' : (rightInputs (Tri.localMap g) s 1).2.2.2 = ybDenom g (s 4).2 (s 5).2 / g := by
    have h := congrFun hstepR0 2
    simpa [rightInputs, proj345, onPair, readPair, readTriple, ybMap] using h
  have hQ : ybQ g (s 3).2 (s 4).2 (s 5).2 ≠ 0 := by
    intro hQ0
    apply hEr1
    show ybDenom g (rightInputs (Tri.localMap g) s 1).2.1.2
      (rightInputs (Tri.localMap g) s 1).2.2.2 = 0
    rw [hd3r, hd5']
    have hEq : ybDenom g (s 3).2 (ybDenom g (s 4).2 (s 5).2 / g) =
        ybQ g (s 3).2 (s 4).2 (s 5).2 / g := by
      dsimp only [ybDenom]
      field_simp [hg]
      dsimp only [ybDenom, ybQ]
      ring
    rw [hEq, hQ0, zero_div]
  exact ⟨hg, e34, e45, hP, hQ⟩

/-- **Pointwise tetrahedron equation for `X_g` via the Yang–Baxter subquotient criterion.**
Holds over every field and for every `g`. -/
theorem xg_tetrahedron_of_pathsDomain (s : State (Tri.Label K))
    (hs : PathsDomain (Tri.localMap g) (Tri.Domain g) s) :
    leftPath (Tri.localMap g) s = rightPath (Tri.localMap g) s := by
  have hL : ∀ i, (Tri.block g (leftPath (Tri.localMap g) s i)).det ≠ 0 := by
    have k1 := Tri.localMap_det_ne_zero g _ (hs 1).1
    have k2 := Tri.localMap_det_ne_zero g _ (hs 2).1
    have k3 := Tri.localMap_det_ne_zero g _ (hs 3).1
    have p0 : leftPath (Tri.localMap g) s 0 = (Tri.localMap g (leftInputs (Tri.localMap g) s 1)).1 := by
      simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, step₁₂₄, onTriple]
    have p1 : leftPath (Tri.localMap g) s 1 = (Tri.localMap g (leftInputs (Tri.localMap g) s 2)).1 := by
      simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, onTriple]
    have p2 : leftPath (Tri.localMap g) s 2 = (Tri.localMap g (leftInputs (Tri.localMap g) s 3)).1 := by
      simp [leftPath, leftInputs, step₂₃₄, onTriple]
    have p3 : leftPath (Tri.localMap g) s 3 = (Tri.localMap g (leftInputs (Tri.localMap g) s 2)).2.1 := by
      simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, onTriple]
    have p4 : leftPath (Tri.localMap g) s 4 = (Tri.localMap g (leftInputs (Tri.localMap g) s 3)).2.1 := by
      simp [leftPath, leftInputs, step₂₃₄, onTriple]
    have p5 : leftPath (Tri.localMap g) s 5 = (Tri.localMap g (leftInputs (Tri.localMap g) s 3)).2.2 := by
      simp [leftPath, leftInputs, step₂₃₄, onTriple]
    intro i
    fin_cases i <;> dsimp
    · rw [p0]; exact k1.1
    · rw [p1]; exact k2.1
    · rw [p2]; exact k3.1
    · rw [p3]; exact k2.2.1
    · rw [p4]; exact k3.2.1
    · rw [p5]; exact k3.2.2
  have hR : ∀ i, (Tri.block g (rightPath (Tri.localMap g) s i)).det ≠ 0 := by
    have k1 := Tri.localMap_det_ne_zero g _ (hs 1).2
    have k2 := Tri.localMap_det_ne_zero g _ (hs 2).2
    have k3 := Tri.localMap_det_ne_zero g _ (hs 3).2
    have p0 : rightPath (Tri.localMap g) s 0 = (Tri.localMap g (rightInputs (Tri.localMap g) s 3)).1 := by
      simp [rightPath, rightInputs, step₁₂₃, onTriple]
    have p1 : rightPath (Tri.localMap g) s 1 = (Tri.localMap g (rightInputs (Tri.localMap g) s 3)).2.1 := by
      simp [rightPath, rightInputs, step₁₂₃, onTriple]
    have p2 : rightPath (Tri.localMap g) s 2 = (Tri.localMap g (rightInputs (Tri.localMap g) s 3)).2.2 := by
      simp [rightPath, rightInputs, step₁₂₃, onTriple]
    have p3 : rightPath (Tri.localMap g) s 3 = (Tri.localMap g (rightInputs (Tri.localMap g) s 2)).2.1 := by
      simp [rightPath, rightInputs, step₁₂₃, step₁₂₄, onTriple]
    have p4 : rightPath (Tri.localMap g) s 4 = (Tri.localMap g (rightInputs (Tri.localMap g) s 2)).2.2 := by
      simp [rightPath, rightInputs, step₁₂₃, step₁₂₄, onTriple]
    have p5 : rightPath (Tri.localMap g) s 5 = (Tri.localMap g (rightInputs (Tri.localMap g) s 1)).2.2 := by
      simp [rightPath, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, onTriple]
    intro i
    fin_cases i <;> dsimp
    · rw [p0]; exact k3.1
    · rw [p1]; exact k3.2.1
    · rw [p2]; exact k3.2.2
    · rw [p3]; exact k2.2.1
    · rw [p4]; exact k2.2.2
    · rw [p5]; exact k1.2.2
  have hdiag (i : Fin 6) :
      Tri.block g (leftPath (Tri.localMap g) s i) 0 0 ≠ 0 ∧
        Tri.block g (leftPath (Tri.localMap g) s i) 1 1 ≠ 0 := by
    have h := hL i
    rw [Tri.block_det, Tri.blockDet, mul_ne_zero_iff] at h
    exact h
  have hΩ : Omega6 (labels (Tri.block g) (leftPath (Tri.localMap g) s)) :=
    ⟨hL, (hdiag 1).1, (hdiag 1).2, (hdiag 3).1, (hdiag 3).2, (hdiag 4).1, (hdiag 4).2⟩
  exact paths_eq_of_ybSubquotient_right (Tri.block g) (Tri.localMap g) (Tri.Domain g)
    (fun q hq q' ↦ Tri.local_iff g q hq q') (ybMap g) (xg_descendsRight g) s hs hΩ hR
    (ybMap_yb_on g (ybDomain_of_pathsDomain g hs))
    (xg_fibreLeftRigidAt g (hL 3)) (xg_fibreLeftRigidAt g (hL 4)) (xg_fibreLeftRigidAt g (hL 5))

/-! ### Generic polynomial instantiation on `Tri.polyBlock g` -/

theorem polyBlock_00_ne_zero : Tri.polyBlock g 0 0 ≠ 0 := by
  intro h
  have he := congrArg (eval (![0, 1] : Fin 2 → K)) h
  simp [Tri.polyBlock] at he

theorem polyBlock_11_ne_zero : Tri.polyBlock g 1 1 ≠ 0 := by
  intro h
  have he := congrArg (eval (![0, 1] : Fin 2 → K)) h
  simp [Tri.polyBlock] at he

/-- **Generic tetrahedron equation for `X_g` via the general polynomial Yang–Baxter subquotient
criterion.** Reuses `TriGeneric.dominantSteps` and `TriGeneric.generically_poly_local_iff`. -/
theorem xg_generically_tetrahedron [CharZero K] (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (Tri.polyMap g) (stateOf x) = rightPath (Tri.polyMap g) (stateOf x) := by
  have hdesc : Generically fun y : Fin 3 × Fin 2 → K ↦
      (Tri.polyMap g (tripleOf y)).2.1 1 =
        (ybMap g ((tripleOf y).2.1 1, (tripleOf y).2.2 1)).1 ∧
      (Tri.polyMap g (tripleOf y)).2.2 1 =
        (ybMap g ((tripleOf y).2.1 1, (tripleOf y).2.2 1)).2 :=
    (Tri.generically_domain g hg hg1).mono fun y hy ↦ xg_descendsRight g _ hy
  have hrig : Generically fun p : Fin 2 → K ↦
      FibreLeftRigidAt (evalBlock (Tri.polyBlock g)) (fun q : Fin 2 → K ↦ q 1) p :=
    (generically_det_ne_zero (Tri.polyBlock_det_ne_zero g)).mono fun p hp y α β hd hmat ↦ by
      simp only [Tri.evalBlock_polyBlock] at hp hmat
      exact xg_fibreLeftRigidAt g hp (pairEquiv K y) α β hd hmat
  exact generically_tetrahedron_of_ybSubquotient_right_poly (Tri.polyBlock g)
    (fun p : Fin 2 → K ↦ p 1) (ybMap g) (Tri.dominantSteps g hg hg1).1
    (Tri.generically_poly_local_iff g hg hg1) (Tri.polyBlock_det_ne_zero g)
    (polyBlock_00_ne_zero g) (polyBlock_11_ne_zero g) hdesc
    (generically_yb_proj345_coord (1 : Fin 2) (generically_ybMap_yb g hg)) hrig

end IntegrableSystems.Simplex.YBSubquotient.Xg
