module

public import IntegrableSystems.Simplex.TGL2CharZero.Counterexample

/-!
# Homogeneity of the formal Lax map and the unit witness

The substitution `t ↦ a*t` is a ring endomorphism of `k⟦t⟧`. It sends the block
of `(x(t))` to the block of `(a*x(a*t))`, so it maps solutions of the local
equation to solutions, and global uniqueness makes the local map commute with
it. The integral witness of `Counterexample` is the image for `a = 3` of the
six constant labels with entries `0` and `1`,

    (0,0,0), (0,0,1), (0,1,0), (0,1,0), (0,0,1), (1,0,0).

Dividing by `3^5` gives the coefficients of the two actual paths of this unit
witness at degree four of the `a`-coordinate of slot 1: `0` and `1/9`. Modulo
five these are `0` and `4`, the values of the characteristic-five theorem.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TrackT.LaxLabelReduction (mapTriple)
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps

section Intertwining

variable {Y Z : Type*}

/-- A label map which commutes with two local updates commutes with each supported update. -/
theorem comp_onTriple (f : Y → Z) (R : Triple Y → Triple Y) (S : Triple Z → Triple Z)
    (h : ∀ q, mapTriple f (R q) = S (mapTriple f q)) (s : State Y) (i j l : Fin 6) :
    f ∘ onTriple R i j l s = onTriple S i j l (f ∘ s) := by
  have he := h (readTriple s i j l)
  simp only [Prod.ext_iff, mapTriple, readTriple] at he
  simp only [onTriple, Function.comp_update, readTriple, Function.comp_apply,
    he.1, he.2.1, he.2.2]

/-- Such a label map intertwines both actual tetrahedron paths. -/
theorem comp_paths (f : Y → Z) (R : Triple Y → Triple Y) (S : Triple Z → Triple Z)
    (h : ∀ q, mapTriple f (R q) = S (mapTriple f q)) (s : State Y) :
    f ∘ leftPath R s = leftPath S (f ∘ s) ∧
      f ∘ rightPath R s = rightPath S (f ∘ s) := by
  constructor <;> simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    comp_onTriple f R S h]

end Intertwining

variable {k : Type*} [Field k]

/-- The action of the substitution `t ↦ a*t` on normalized labels: `x(t) ↦ a*x(a*t)`. -/
def scale (a : k) (x : BlockParameters k) : BlockParameters k :=
  fun i ↦ C a * rescale a (x i)

theorem block_scale (a : k) (x : BlockParameters k) :
    block (scale a x) = (block x).map (rescale a) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block, scale, rescale_X, map_ofNat] <;> ring

theorem coeff_scale (a : k) (x : BlockParameters k) (i : Fin 3) (n : ℕ) :
    coeff n (scale a x i) = a ^ (n + 1) * coeff n (x i) := by
  simp only [scale, coeff_C_mul, coeff_rescale]
  ring

/-- The substitution maps solutions of the local equation to solutions. -/
theorem localEquation_scale (a : k) (q p : Triple (BlockParameters k))
    (h : LocalEquation block q p) :
    LocalEquation block (mapTriple (scale a) q) (mapTriple (scale a) p) := by
  simpa only [LocalEquation, mapTriple, block_scale] using
    localEquation_map (rescale a) block q p h

/-- By global uniqueness, the local map commutes with the substitution. -/
theorem map_scale [NeZero (6 : k)] (a : k) (q : Triple (BlockParameters k)) :
    mapTriple (scale a) (map q) = map (mapTriple (scale a) q) :=
  (local_iff _ _).mp (localEquation_scale a q (map q) ((local_iff q (map q)).mpr rfl))

variable (k)

/-- The six constant labels with entries zero and one. -/
def unitWitness : State (BlockParameters k) :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

theorem scale_unitWitness : scale (3 : k) ∘ unitWitness k = witness k := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [scale, unitWitness, witness, map_ofNat]

variable [NeZero (6 : k)]

/-- On the left path of the unit witness, the `a`-coordinate of slot 1 has no
term of degree four. -/
theorem unit_leftPath_coeff : coeff 4 (leftPath map (unitWitness k) 1 0) = 0 := by
  have h := (comp_paths (scale (3 : k)) map map (map_scale 3) (unitWitness k)).1
  rw [scale_unitWitness] at h
  have hc := leftPath_coeff k
  rw [← h, Function.comp_apply, coeff_scale] at hc
  exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (three_ne_zero_of_six k))

/-- On the right path of the unit witness, the same coefficient is `1/9`. -/
theorem unit_rightPath_coeff : coeff 4 (rightPath map (unitWitness k) 1 0) = 9⁻¹ := by
  have h := (comp_paths (scale (3 : k)) map map (map_scale 3) (unitWitness k)).2
  rw [scale_unitWitness] at h
  have hc := rightPath_coeff k
  rw [← h, Function.comp_apply, coeff_scale] at hc
  have h3 := three_ne_zero_of_six k
  have h9 : (9 : k) ≠ 0 := fun h9 ↦ pow_ne_zero 2 h3 (by linear_combination h9)
  have h27 : (27 : k) ≠ 0 := fun h27 ↦ pow_ne_zero 3 h3 (by linear_combination h27)
  exact eq_inv_of_mul_eq_one_left (mul_left_cancel₀ h27 (by linear_combination hc))

/-- The two actual tetrahedron paths of the unit witness are different. -/
theorem unit_leftPath_ne_rightPath :
    leftPath map (unitWitness k) ≠ rightPath map (unitWitness k) := by
  intro h
  have he := congrArg (fun s : State (BlockParameters k) ↦ coeff 4 (s 1 0)) h
  simp only [unit_leftPath_coeff, unit_rightPath_coeff] at he
  have h3 := three_ne_zero_of_six k
  exact inv_ne_zero (fun h9 : (9 : k) = 0 ↦ pow_ne_zero 2 h3 (by linear_combination h9)) he.symm

end IntegrableSystems.Simplex.TGL2CharZero
