module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.D0Data
public import IntegrableSystems.Simplex.TetrahedronPolytopes.B0Data
public import IntegrableSystems.Simplex.TetrahedronPolytopes.D0Exceptions
public import IntegrableSystems.Simplex.TetrahedronPolytopes.B0Exceptions

/-!
# Coverage of the finite certificate data

These theorems check supports and arithmetic certificates. They do not state
that every polytope with unit semantic mixed volumes belongs to the finite
list, or that the certificates imply semantic mixed-volume values.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def d0Survivors : Finset (Finset Z3) :=
  {{![0, 0, 1], ![0, 1, 0], ![1, 0, 0]},
   {![0, 1, 1], ![1, 0, 1], ![1, 1, 0]},
   {![0, 0, 1], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1]},
   {![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 1, 0]}}

theorem d0_candidate_counts :
    d0Candidates.length = 180 ∧
    (d0Candidates.filter (fun A => A.card = 3)).length = 24 ∧
    (d0Candidates.filter (fun A => A.card = 4)).length = 156 ∧
    d0Candidates.Nodup := by decide

theorem d0_certificate_counts :
    d0SegmentWitnesses.length = 166 ∧ d0RankWitnesses.length = 8 ∧
    d0TwoCellWitnesses.length = 2 ∧ d0SimplexWitnesses.length = 8 ∧
    d0Survivors.card = 4 := by decide

theorem d0_certificate_coverage :
    d0Candidates.toFinset =
      (d0SegmentWitnesses.map SegmentWitness.support).toFinset ∪
      (d0RankWitnesses.map RankWitness.support).toFinset ∪
      (d0TwoCellWitnesses.map TwoCellWitness.support).toFinset ∪
      d0Survivors := by decide

def b0Survivors : Finset (Finset Z3) :=
  {{![0, 1, 1], ![0, 2, 0], ![1, 0, 1]},
   {![0, 2, 0], ![1, 0, 1], ![1, 1, 0]},
   {![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]},
   {![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]}}

theorem b0_candidate_counts :
    b0Candidates.length = 180 ∧
    (b0Candidates.filter (fun A => A.card = 3)).length = 24 ∧
    (b0Candidates.filter (fun A => A.card = 4)).length = 156 ∧
    b0Candidates.Nodup := by decide

theorem b0_certificate_counts :
    b0SegmentWitnesses.length = 166 ∧ b0RankWitnesses.length = 8 ∧
    b0TwoCellWitnesses.length = 2 ∧ b0SimplexWitnesses.length = 8 ∧
    b0Survivors.card = 4 := by decide

theorem b0_certificate_coverage :
    b0Candidates.toFinset =
      (b0SegmentWitnesses.map SegmentWitness.support).toFinset ∪
      (b0RankWitnesses.map RankWitness.support).toFinset ∪
      (b0TwoCellWitnesses.map TwoCellWitness.support).toFinset ∪
      b0Survivors := by decide

theorem d0_simplex_coverage :
    (d0SimplexWitnesses.map (fun c => (c.support, c.reverse))).toFinset =
      d0Survivors.product ({false, true} : Finset Bool) := by decide

theorem b0_simplex_coverage :
    (b0SimplexWitnesses.map (fun c => (c.support, c.reverse))).toFinset =
      b0Survivors.product ({false, true} : Finset Bool) := by decide

end IntegrableSystems.Simplex.TetrahedronPolytopes
