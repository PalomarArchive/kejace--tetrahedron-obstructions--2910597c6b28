module

public import IntegrableSystems.Simplex.TrackT.SlavedFourth
public import IntegrableSystems.Simplex.TrackT.C2HirotaLocal
public import IntegrableSystems.Simplex.TrackT.C2SergeevLocal
public import IntegrableSystems.Simplex.TrackT.ElectricScalarOneLocal

/-!
# The seven historical 4-simplex maps under both readings of slaving

Exact replay of the sampled dependency data of Track C2 (`scripts/cas/stepC/c2_structure.py`), for the seven pair maps of
Konstantinou-Rizos, arXiv:2303.13333. On its stated regular chart, each map is classified:

* strongly slaved: (11), (16), (19);
* weakly slaved but not strongly slaved: (10), (15), (23), (24).

The active pair needs two distinct nonzero values of a coordinate, so the field is assumed to have an element other than `0, 1`.
Each map has a shape-A local relation on the same chart (existing theorems, restated in `catalogue_local`).

This is the finite catalogue only. It is not F-ORIGIN for all published maps, and full 4-simplex identities for these
seven are not part of it.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SlavedCatalogue

open Slaving C2EmbeddingObstructions C2HirotaLocal C2SergeevLocal ElectricScalarOneLocal

variable {K : Type*} [Field K]

/-- A pair, as a coordinate vector. -/
def toVec (p : Pair K) : Fin 2 → K := ![p.1, p.2]

/-- A coordinate vector, as a pair. -/
def ofVec (f : Fin 2 → K) : Pair K := (f 0, f 1)

/-- A quadruple of coordinate vectors, as a quadruple of pairs. -/
def toPairs (q : Quadruple (Fin 2 → K)) : Quadruple (Pair K) := (ofVec q.1, ofVec q.2.1, ofVec q.2.2.1, ofVec q.2.2.2)

/-- A map on pairs, read on coordinate vectors. -/
def lift (S : Quadruple (Pair K) → Quadruple (Pair K)) (q : Quadruple (Fin 2 → K)) : Quadruple (Fin 2 → K) :=
  let o := S (toPairs q)
  (toVec o.1, toVec o.2.1, toVec o.2.2.1, toVec o.2.2.2)

/-- A chart on pairs, read on coordinate vectors. -/
def chart (R : Quadruple (Pair K) → Prop) : Set (Quadruple (Fin 2 → K)) := {q | R (toPairs q)}

/-- A quadruple of pairs, as coordinate vectors. -/
def ofPairs (q : Quadruple (Pair K)) : Quadruple (Fin 2 → K) := (toVec q.1, toVec q.2.1, toVec q.2.2.1, toVec q.2.2.2)

@[simp] theorem toPairs_ofPairs (q : Quadruple (Pair K)) : toPairs (ofPairs q) = q := rfl

variable {S : Quadruple (Pair K) → Quadruple (Pair K)} {R : Quadruple (Pair K) → Prop}

theorem ofVec_eq_of (f g : Fin 2 → K) (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) : ofVec f = ofVec g := by
  simp [ofVec, h₀, h₁]

/-- First three outputs ignoring the fourth input give a closed subsystem. -/
theorem closed_of (h : ∀ x y z t t', (S (x, y, z, t')).1 = (S (x, y, z, t)).1 ∧ (S (x, y, z, t')).2.1 = (S (x, y, z, t)).2.1 ∧
    (S (x, y, z, t')).2.2.1 = (S (x, y, z, t)).2.2.1) : ClosedFirstThree (lift S) (chart R) := by
  rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ rfl rfl rfl
  obtain ⟨h₁, h₂, h₃⟩ := h (ofVec x') (ofVec y') (ofVec z') (ofVec t) (ofVec t')
  exact ⟨congrArg toVec h₁, congrArg toVec h₂, congrArg toVec h₃⟩

/-- First three outputs ignoring the first coordinate of the fourth input. -/
theorem passive_zero_of (h : ∀ x y z a b c, (S (x, y, z, (b, c))).1 = (S (x, y, z, (a, c))).1 ∧
    (S (x, y, z, (b, c))).2.1 = (S (x, y, z, (a, c))).2.1 ∧ (S (x, y, z, (b, c))).2.2.1 = (S (x, y, z, (a, c))).2.2.1) :
    Passive (lift S) (chart R) 0 := by
  rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ ⟨rfl, rfl, rfl, ht⟩
  have h1 : t' 1 = t 1 := ht 1 (by decide)
  obtain ⟨h₁, h₂, h₃⟩ := h (ofVec x') (ofVec y') (ofVec z') (t 0) (t' 0) (t 1)
  have hq : ofVec t' = (t' 0, t 1) := by simp [ofVec, h1]
  have hq₀ : ofVec t = (t 0, t 1) := rfl
  simp only [lift, toPairs, hq, hq₀]
  exact ⟨congrArg toVec h₁, congrArg toVec h₂, congrArg toVec h₃⟩

/-- First three outputs ignoring the second coordinate of the fourth input. -/
theorem passive_one_of (h : ∀ x y z a b c, (S (x, y, z, (c, b))).1 = (S (x, y, z, (c, a))).1 ∧
    (S (x, y, z, (c, b))).2.1 = (S (x, y, z, (c, a))).2.1 ∧ (S (x, y, z, (c, b))).2.2.1 = (S (x, y, z, (c, a))).2.2.1) :
    Passive (lift S) (chart R) 1 := by
  rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ ⟨rfl, rfl, rfl, ht⟩
  have h0 : t' 0 = t 0 := ht 0 (by decide)
  obtain ⟨h₁, h₂, h₃⟩ := h (ofVec x') (ofVec y') (ofVec z') (t 1) (t' 1) (t 0)
  have hq : ofVec t' = (t 0, t' 1) := by simp [ofVec, h0]
  have hq₀ : ofVec t = (t 0, t 1) := rfl
  simp only [lift, toPairs, hq, hq₀]
  exact ⟨congrArg toVec h₁, congrArg toVec h₂, congrArg toVec h₃⟩

/-- Two regular inputs with fourth inputs `(a,c), (b,c)` and different first fourth-output coordinates give an active first coordinate. -/
theorem active_zero_of {x y z : Pair K} {a b c : K} (hr : R (x, y, z, (a, c))) (hr' : R (x, y, z, (b, c)))
    (hne : (S (x, y, z, (b, c))).2.2.2.1 ≠ (S (x, y, z, (a, c))).2.2.2.1) : Active (lift S) (chart R) 0 := by
  refine ⟨ofPairs (x, y, z, (a, c)), hr, ofPairs (x, y, z, (b, c)), hr', ⟨rfl, rfl, rfl, fun l hl => ?_⟩, fun h => hne ?_⟩
  · fin_cases l
    · exact absurd rfl hl
    · rfl
  · have := congrFun h 0
    simpa [lift, toVec] using this

/-- The same for the second coordinate. -/
theorem active_one_of {x y z : Pair K} {a b c : K} (hr : R (x, y, z, (c, a))) (hr' : R (x, y, z, (c, b)))
    (hne : (S (x, y, z, (c, b))).2.2.2.2 ≠ (S (x, y, z, (c, a))).2.2.2.2) : Active (lift S) (chart R) 1 := by
  refine ⟨ofPairs (x, y, z, (c, a)), hr, ofPairs (x, y, z, (c, b)), hr', ⟨rfl, rfl, rfl, fun l hl => ?_⟩, fun h => hne ?_⟩
  · fin_cases l
    · rfl
    · exact absurd rfl hl
  · have := congrFun h 1
    simpa [lift, toVec] using this

/-- A regular pair with different first three outputs refutes a closed subsystem. -/
theorem not_closed_of {x y z t t' : Pair K} (hr : R (x, y, z, t)) (hr' : R (x, y, z, t'))
    (hne : ¬ ((S (x, y, z, t')).1 = (S (x, y, z, t)).1 ∧ (S (x, y, z, t')).2.1 = (S (x, y, z, t)).2.1 ∧
      (S (x, y, z, t')).2.2.1 = (S (x, y, z, t)).2.2.1)) : ¬ ClosedFirstThree (lift S) (chart R) := by
  intro hc
  have h := hc (ofPairs (x, y, z, t)) hr (ofPairs (x, y, z, t')) hr' rfl rfl rfl
  refine hne ?_
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have e₀ := congrFun h₁ 0
    have e₁ := congrFun h₁ 1
    simp [lift, toVec] at e₀ e₁
    exact Prod.ext e₀ e₁
  · have e₀ := congrFun h₂ 0
    have e₁ := congrFun h₂ 1
    simp [lift, toVec] at e₀ e₁
    exact Prod.ext e₀ e₁
  · have e₀ := congrFun h₃ 0
    have e₁ := congrFun h₃ 1
    simp [lift, toVec] at e₀ e₁
    exact Prod.ext e₀ e₁

/-- In a field with an element other than `0, 1` there are nonzero `a, b` with `a + b ≠ 0`. -/
theorem exists_sum_ne_zero (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) : ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 := by
  obtain ⟨u, hu0, hu1⟩ := hK
  by_cases h : (1 : K) + 1 = 0
  · refine ⟨1, u, one_ne_zero, hu0, fun hs => hu1 ?_⟩
    linear_combination hs - h
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, h⟩

/-- The electric denominator can be made nonzero on the torus. -/
theorem exists_electric (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) :
    ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a + b + a * c * b ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_ne_zero hK
  by_cases h : a + b + a * 1 * b = 0
  · obtain ⟨u, hu0, hu1⟩ := hK
    refine ⟨a, b, u, ha, hb, hu0, fun hs => ?_⟩
    have : a * b * (u - 1) = 0 := by linear_combination hs - h
    rcases mul_eq_zero.mp this with h' | h'
    · exact mul_ne_zero ha hb h'
    · exact hu1 (sub_eq_zero.mp h')
  · exact ⟨a, b, 1, ha, hb, one_ne_zero, h⟩

/-- **Map (11) is strongly slaved.** Project-local: thm:seven_slaved. -/
theorem sergeev11_strong (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) {k : K} (hk : k ≠ 0) :
    StronglySlavedFourth (lift (sergeev11 k)) (chart (SergeevRegular k)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_ne_zero hK
  obtain ⟨u, hu0, hu1⟩ := hK
  refine ⟨closed_of fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, 0, active_zero_of (x := (1, 1)) (y := (b, 1)) (z := (a, 1)) (a := 1)
    (b := u) (c := 1) ?_ ?_ ?_⟩
  · simp [SergeevRegular, PairTorus, sergeevDenom, hk, ha, hb, hab]
  · simp [SergeevRegular, PairTorus, sergeevDenom, hk, ha, hb, hab, hu0]
  · simp [sergeev11, hu1]

/-- **Map (16) is strongly slaved.** Project-local: thm:seven_slaved. -/
theorem hirota16_strong (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) :
    StronglySlavedFourth (lift (hirota16 (K := K))) (chart HirotaRegular) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_ne_zero hK
  obtain ⟨u, hu0, hu1⟩ := hK
  have hba : b + a ≠ 0 := by rwa [add_comm]
  refine ⟨closed_of fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, 0, active_zero_of (x := (a, 1)) (y := (1, 1)) (z := (b, 1)) (a := 1)
    (b := u) (c := 1) ?_ ?_ ?_⟩
  · simp [HirotaRegular, PairTorus, hirotaDenom, ha, hb, hba]
  · simp [HirotaRegular, PairTorus, hirotaDenom, ha, hb, hba, hu0]
  · simp [hirota16, hu1]

/-- **Map (19) is strongly slaved.** Project-local: thm:seven_slaved. -/
theorem hirota19_strong (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) :
    StronglySlavedFourth (lift (hirota19 (K := K))) (chart Hirota19Regular) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_ne_zero hK
  obtain ⟨u, hu0, hu1⟩ := hK
  refine ⟨closed_of fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, 0, active_zero_of (x := (a, 1)) (y := (1, 1)) (z := (b, 1)) (a := 1)
    (b := u) (c := 1) ?_ ?_ ?_⟩
  · simp [Hirota19Regular, PairTorus, hirota19Denom, ha, hb, hab]
  · simp [Hirota19Regular, PairTorus, hirota19Denom, ha, hb, hab, hu0]
  · simp [hirota19, hu1]

/-- **Map (10) is weakly but not strongly slaved.** Project-local: thm:seven_slaved. -/
theorem sergeev10_weak_only (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) {k : K} (hk : k ≠ 0) :
    SlavedFourth (lift (sergeev10 k)) (chart (SergeevRegular k)) ∧
      ¬ StronglySlavedFourth (lift (sergeev10 k)) (chart (SergeevRegular k)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_ne_zero hK
  obtain ⟨u, hu0, hu1⟩ := hK
  refine ⟨⟨0, passive_zero_of fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, active_zero_of (x := (1, 1)) (y := (b, 1)) (z := (a, 1))
    (a := 1) (b := u) (c := 1) ?_ ?_ ?_⟩, fun h => not_closed_of (x := (1, 1)) (y := (b, 1)) (z := (a, 1)) (t := (1, 1))
    (t' := (1, u)) ?_ ?_ ?_ h.1⟩
  · simp [SergeevRegular, PairTorus, sergeevDenom, hk, ha, hb, hab]
  · simp [SergeevRegular, PairTorus, sergeevDenom, hk, ha, hb, hab, hu0]
  · simp [sergeev10, hu1]
  · simp [SergeevRegular, PairTorus, sergeevDenom, hk, ha, hb, hab]
  · simp [SergeevRegular, PairTorus, sergeevDenom, hk, ha, hb, hab, hu0]
  · rintro ⟨-, h₂, -⟩
    simp [sergeev10, hu1] at h₂

/-- **Map (15) is weakly but not strongly slaved.** Project-local: thm:seven_slaved. -/
theorem hirota15_weak_only (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) :
    SlavedFourth (lift (hirota15 (K := K))) (chart HirotaRegular) ∧ ¬ StronglySlavedFourth (lift (hirota15 (K := K))) (chart HirotaRegular) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_ne_zero hK
  obtain ⟨u, hu0, hu1⟩ := hK
  have hba : b + a ≠ 0 := by rwa [add_comm]
  refine ⟨⟨0, passive_zero_of fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, active_zero_of (x := (a, 1)) (y := (1, 1)) (z := (b, 1))
    (a := 1) (b := u) (c := 1) ?_ ?_ ?_⟩, fun h => not_closed_of (x := (a, 1)) (y := (1, 1)) (z := (b, 1)) (t := (1, 1))
    (t' := (1, u)) ?_ ?_ ?_ h.1⟩
  · simp [HirotaRegular, PairTorus, hirotaDenom, ha, hb, hba]
  · simp [HirotaRegular, PairTorus, hirotaDenom, ha, hb, hba, hu0]
  · simp [hirota15, hu1]
  · simp [HirotaRegular, PairTorus, hirotaDenom, ha, hb, hba]
  · simp [HirotaRegular, PairTorus, hirotaDenom, ha, hb, hba, hu0]
  · rintro ⟨-, -, h₃⟩
    have := congrArg Prod.snd h₃
    simp [hirota15] at this
    exact hu1 this

/-- **Map (23) is weakly but not strongly slaved.** Project-local: thm:seven_slaved. -/
theorem electric23_weak_only (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) :
    SlavedFourth (lift (electric23 (K := K))) (chart ElectricRegular) ∧
      ¬ StronglySlavedFourth (lift (electric23 (K := K))) (chart ElectricRegular) := by
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := exists_electric hK
  obtain ⟨u, hu0, hu1⟩ := hK
  refine ⟨⟨1, passive_one_of fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, active_one_of (x := (a, 1)) (y := (c, 1)) (z := (b, 1))
    (a := 1) (b := u) (c := 1) ?_ ?_ ?_⟩, fun h => not_closed_of (x := (a, 1)) (y := (c, 1)) (z := (b, 1)) (t := (1, 1))
    (t' := (u, 1)) ?_ ?_ ?_ h.1⟩
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc]
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc, hu0]
  · simp only [electric23, mul_one, one_mul]
    intro h
    rw [div_left_inj' hb] at h
    exact hu1 h
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc]
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc, hu0]
  · rintro ⟨-, -, h₃⟩
    have := congrArg Prod.fst h₃
    simp [electric23] at this
    exact hu1 this

/-- **Map (24) is weakly but not strongly slaved.** Project-local: thm:seven_slaved. -/
theorem electric24_weak_only (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) :
    SlavedFourth (lift (electric24 (K := K))) (chart ElectricRegular) ∧
      ¬ StronglySlavedFourth (lift (electric24 (K := K))) (chart ElectricRegular) := by
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := exists_electric hK
  obtain ⟨u, hu0, hu1⟩ := hK
  refine ⟨⟨1, passive_one_of fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, active_one_of (x := (a, 1)) (y := (c, 1)) (z := (b, 1))
    (a := 1) (b := u) (c := 1) ?_ ?_ ?_⟩, fun h => not_closed_of (x := (a, 1)) (y := (c, 1)) (z := (b, 1)) (t := (1, 1))
    (t' := (u, 1)) ?_ ?_ ?_ h.1⟩
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc]
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc, hu0]
  · simp only [electric24, mul_one, one_mul]
    intro h
    rw [div_left_inj' hb] at h
    exact hu1 h
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc]
  · simp [ElectricRegular, PairTorus, electricDenom, ha, hb, hc, habc, hu0]
  · rintro ⟨-, -, h₃⟩
    have := congrArg Prod.fst h₃
    simp [electric24] at this
    exact hu1 this

/-- **The seven-map catalogue**: each map is slaved in the weak sense, and three are slaved in the strong sense. Combined with
`catalogue_local`, every slaved map in this finite list has a shape-A local relation. Project-local: thm:seven_slaved. -/
theorem catalogue_classification (hK : ∃ u : K, u ≠ 0 ∧ u ≠ 1) {k : K} (hk : k ≠ 0) :
    (StronglySlavedFourth (lift (sergeev11 k)) (chart (SergeevRegular k)) ∧
      StronglySlavedFourth (lift (hirota16 (K := K))) (chart HirotaRegular) ∧
      StronglySlavedFourth (lift (hirota19 (K := K))) (chart Hirota19Regular)) ∧
    (SlavedFourth (lift (sergeev10 k)) (chart (SergeevRegular k)) ∧
      ¬ StronglySlavedFourth (lift (sergeev10 k)) (chart (SergeevRegular k))) ∧
    (SlavedFourth (lift (hirota15 (K := K))) (chart HirotaRegular) ∧
      ¬ StronglySlavedFourth (lift (hirota15 (K := K))) (chart HirotaRegular)) ∧
    (SlavedFourth (lift (electric23 (K := K))) (chart ElectricRegular) ∧
      ¬ StronglySlavedFourth (lift (electric23 (K := K))) (chart ElectricRegular)) ∧
    (SlavedFourth (lift (electric24 (K := K))) (chart ElectricRegular) ∧
      ¬ StronglySlavedFourth (lift (electric24 (K := K))) (chart ElectricRegular)) :=
  ⟨⟨sergeev11_strong hK hk, hirota16_strong hK, hirota19_strong hK⟩, sergeev10_weak_only hK hk, hirota15_weak_only hK,
    electric23_weak_only hK, electric24_weak_only hK⟩

/-- Each of the seven maps satisfies a shape-A local relation on its chart (existing theorems). Project-local: thm:seven_slaved. -/
theorem catalogue_local {k j : K} (hj : j ^ 2 = -1) (q : Quadruple (Pair K)) :
    (SergeevRegular k q → SergeevLocal k q (sergeev10 k q) ∧ SergeevLocal k q (sergeev11 k q)) ∧
    (HirotaRegular q → HirotaLocal q (hirota15 q) ∧ HirotaLocal q (hirota16 q)) ∧
    (Hirota19Regular q → Hirota19Local q (hirota19 q)) ∧
    (ElectricRegular q → ElectricLocal j q (electric23 q) ∧ ElectricLocal j q (electric24 q)) :=
  ⟨fun h => ⟨sergeev10_local k q h, sergeev11_local k q h⟩, fun h => ⟨hirota15_local q h, hirota16_local q h⟩,
    fun h => hirota19_local q h, fun h => ⟨electric23_local j hj q h, electric24_local j hj q h⟩⟩

end IntegrableSystems.Simplex.TrackT.SlavedCatalogue
