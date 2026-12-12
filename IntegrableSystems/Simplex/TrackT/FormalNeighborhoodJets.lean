module

public import IntegrableSystems.Simplex.TrackT.FormalNeighborhoodField

/-!
# Finite-jet transport for the full formal Lax map

Approximate fixed points determine the same coefficient prefix of the unique
full-series output. This bridges finite polynomial certificates to the map;
the tetrahedron endpoint computation is a separate certificate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
open PowerSeries
variable {ι R : Type*} [Semiring R]
theorem PrefixEq.mono {m n : ℕ} {u v : ι → PowerSeries R}
    (h : PrefixEq n u v) (hm : m ≤ n) : PrefixEq m u v :=
  fun i k hk ↦ h i k (lt_of_lt_of_le hk hm)
theorem PrefixEq.trans {n : ℕ} {u v w : ι → PowerSeries R}
    (h : PrefixEq n u v) (h' : PrefixEq n v w) : PrefixEq n u w :=
  fun i k hk ↦ (h i k hk).trans (h' i k hk)
theorem fixedPoint_prefix_of_approx (T : (ι → PowerSeries R) → ι → PowerSeries R)
    (hT : RaisesPrefix T) (n : ℕ) (u : ι → PowerSeries R)
    (h : PrefixEq n (T u) u) : PrefixEq n (fixedPoint T) u := by
  revert h
  induction n with
  | zero => exact fun _ _ k hk ↦ (Nat.not_lt_zero k hk).elim
  | succ n ih =>
      intro h
      have hp := hT n (fixedPoint T) u (ih (h.mono (Nat.le_succ n)))
      rw [fixedPoint_eq T hT] at hp
      exact hp.trans h
end IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint

namespace IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax

open Matrix PowerSeries FormalSeriesFixedPoint
open GroupTetrahedronMaps LocalUniqueness LaxEmbeddingBridge RefactorizationPrinciple

/-- The nonlinear part also preserves prefixes of the input parameters. -/
theorem nonlinear_input_preservesPrefix (p : Parameters) :
    PreservesPrefix (fun q ↦ nonlinear q p) := by
  intro n u v h i
  change CoeffEq n _ _
  fin_cases i <;>
    simp [nonlinear, inverseLinear, quadraticForward, quadraticReverse, cubicForward,
      cubicReverse, first, second, third]
  all_goals gcongr
  all_goals first | exact CoeffEq.refl _ _ | exact h _

theorem step_input_preservesPrefix (p : Parameters) :
    PreservesPrefix (fun q ↦ step q p) :=
  fun n u v h i ↦ CoeffEq.add (h i)
    ((CoeffEq.refl n X).mul (nonlinear_input_preservesPrefix p n u v h i))

/-- Any approximate local output agrees with the actual full output to the
same order, even when the input is replaced by a matching finite jet. -/
theorem localLift_prefix_of_approx {n : ℕ} (q q₀ p : Parameters)
    (hq : PrefixEq n q q₀) (hp : PrefixEq n (step q₀ p) p) :
    PrefixEq n (localLift q) p :=
  fixedPoint_prefix_of_approx (step q) (step_raisesPrefix q) n p
    ((step_input_preservesPrefix p n q q₀ hq).trans hp)

/-- The full local map preserves every coefficient prefix of its input. -/
theorem localLift_preservesPrefix : PreservesPrefix localLift := by
  intro n u v h
  apply localLift_prefix_of_approx u v (localLift v) h
  rw [localLift_fixed]
  exact fun _ _ _ ↦ rfl

/-- A polynomial residual divisible by t^n is a certified approximate local output. -/
theorem prefix_of_residual {n : ℕ} (q p c : Parameters)
    (h : step q p - p = (X : Series) ^ n • c) : PrefixEq n (step q p) p := by
  intro i k hk
  have hd : (X : Series) ^ n ∣ step q p i - p i := ⟨c i, congrFun h i⟩
  exact sub_eq_zero.mp (by simpa only [map_sub] using (X_pow_dvd_iff.mp hd k hk))

def StatePrefix (n : ℕ) (s t : State BlockParameters) : Prop := ∀ i, PrefixEq n (s i) (t i)

theorem read_prefix {n : ℕ} {s t : State BlockParameters} (h : StatePrefix n s t)
    (i j k : Fin 6) :
    PrefixEq n (pack (readTriple s i j k)) (pack (readTriple t i j k)) := by
  intro a d hd
  fin_cases a <;> exact h _ _ _ hd

theorem unpack_prefix {n : ℕ} {u v : Parameters} (h : PrefixEq n u v) :
    PrefixEq n (unpack u).1 (unpack v).1 ∧
    PrefixEq n (unpack u).2.1 (unpack v).2.1 ∧
    PrefixEq n (unpack u).2.2 (unpack v).2.2 := by
  constructor
  · intro a d hd; fin_cases a <;> exact h _ _ hd
  · constructor <;> intro a d hd <;> fin_cases a <;> exact h _ _ hd

theorem onTriple_prefix_of_approx {n : ℕ} {s t : State BlockParameters}
    (h : StatePrefix n s t) (i j k : Fin 6) (q p : Parameters)
    (hi : pack (readTriple t i j k) = q) (hp : PrefixEq n (step q p) p) :
    StatePrefix n (onTriple map i j k s) (onTriple (fun _ ↦ unpack p) i j k t) := by
  have hr : PrefixEq n (pack (readTriple s i j k)) q := by
    rw [← hi]
    exact read_prefix h i j k
  obtain ⟨ha, hb, hc⟩ := unpack_prefix (localLift_prefix_of_approx _ q p hr hp)
  intro l
  by_cases hk : l = k
  · subst l
    simpa [onTriple, map] using hc
  · by_cases hj : l = j
    · subst l
      simpa [onTriple, map, hk] using hb
    · by_cases hi' : l = i
      · subst l
        simpa [onTriple, map, hk, hj] using ha
      · simpa [onTriple, map, hk, hj, hi'] using h l

end IntegrableSystems.Simplex.TrackT.FormalNeighborhoodLax
