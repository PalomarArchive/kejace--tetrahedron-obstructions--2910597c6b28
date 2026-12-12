module

public import IntegrableSystems.Simplex.TGL2CharP.TriangularCast
public import IntegrableSystems.Simplex.TGL2CharP.Hypersurface
public import IntegrableSystems.Simplex.TGL2CharP.Birational
public import IntegrableSystems.Simplex.TGL2Algebraic.HypersurfaceWitness
public import IntegrableSystems.Simplex.TGL2Birational.Witness

/-!
# Certified rational witnesses: every characteristic outside a few small primes

Each certificate below is a Boolean statement about exact rational arithmetic, proved by
kernel evaluation (`decide +kernel`): along the two tetrahedron paths of a rational state, all
eight local steps have nonzero guard, every denominator met (coordinates of inputs and outputs,
inverses of the guards, inverse of one final difference) is accepted by a test `ok`. The test
is either `okPow N k`, "divides `N ^ k`", which is safe in every field with `N ≠ 0`, or
`okPrime p`, "prime to `p`", which is safe in characteristic `p`.

* Triangular family `[[a, a - 1], [0, d]]` (affine plane): the characteristic-zero witness of
  `TGL2Algebraic/TriangularWitness.lean` with `N = 210`; integer witnesses for `p = 5, 7`.
* Hypersurface family `[[a, a - 1], [c, d]]` (affine 3-space): the witness of
  `TGL2Algebraic/HypersurfaceWitness.lean` with `N = 2 · 3 · 5 · 7 · 11 · 31 · 41`; integer
  witnesses for `p = 5, 7, 11, 31, 41`.
* Birational family `[[b + c, b], [c, d]]` (affine 3-space): the witness of
  `TGL2Birational/Witness.lean` with `N = 210`; integer witnesses for `p = 3, 5, 7`; the
  inverse-domain triple `((1, 0, 1), (1, -1, 2), (-1, 0, -1))`, whose inverse guard is `±1`.

The integer witnesses were found by random search over `GF(p)`
(`scripts/cas/tgl2_charp/search_fp.py`); the search is discovery data only.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open IntegrableSystems.Simplex.RefactorizationPrinciple

/-- Accept the divisors of `N ^ k`. -/
def okPow (N k : ℕ) (d : ℕ) : Bool := N ^ k % d == 0

/-- Accept the numbers prime to `p`. -/
def okPrime (p : ℕ) (d : ℕ) : Bool := d % p != 0

variable {K : Type*} [Field K]

theorem okPow_spec {N k : ℕ} (hN : (N : K) ≠ 0) (d : ℕ) (h : okPow N k d = true) :
    (d : K) ≠ 0 := by
  simp only [okPow, beq_iff_eq] at h
  exact natCast_ne_zero_of_dvd (Nat.dvd_of_mod_eq_zero h) (by push_cast; exact pow_ne_zero k hN)

theorem okPrime_spec {p : ℕ} (hp : ringChar K = p) (d : ℕ) (h : okPrime p d = true) :
    (d : K) ≠ 0 := by
  simp only [okPrime, bne_iff_ne, ne_eq] at h
  intro h0
  rw [ringChar.spec, hp] at h0
  exact h (Nat.mod_eq_zero_of_dvd h0)

namespace Tri

open TGL2Algebraic (Label)

/-- An integer witness for characteristic `5`. -/
def witness5 : State (Label ℚ) := ![(1, 4), (2, 1), (1, 2), (4, 3), (4, 4), (3, 1)]

/-- An integer witness for characteristic `7`. -/
def witness7 : State (Label ℚ) := ![(1, 1), (5, 6), (5, 1), (2, 2), (6, 4), (2, 5)]

theorem cert210 : certB (okPow 210 64) (TGL2Algebraic.witness ℚ) = true := by decide +kernel

theorem cert5 : certB (okPrime 5) witness5 = true := by decide +kernel

theorem cert7 : certB (okPrime 7) witness7 = true := by decide +kernel

end Tri

namespace Hyp

open TGL2Algebraic.Hypersurface (Label)

/-- `2 · 3 · 5 · 7 · 11 · 31 · 41`, the bad primes of the characteristic-zero witness. -/
def N : ℕ := 2 * 3 * 5 * 7 * 11 * 31 * 41

/-- An integer witness for characteristic `5`. -/
def witness5 : State (Label ℚ) :=
  ![(2, 0, 1), (3, 3, 3), (2, 0, 3), (4, 0, 4), (3, 4, 2), (1, 3, 2)]

/-- An integer witness for characteristic `7`. -/
def witness7 : State (Label ℚ) :=
  ![(2, 6, 6), (4, 2, 1), (2, 0, 4), (4, 4, 6), (4, 0, 1), (1, 0, 6)]

/-- An integer witness for characteristic `11`. -/
def witness11 : State (Label ℚ) :=
  ![(8, 4, 8), (6, 8, 8), (6, 9, 10), (9, 4, 7), (4, 2, 8), (7, 9, 2)]

/-- An integer witness for characteristic `31`. -/
def witness31 : State (Label ℚ) :=
  ![(29, 17, 29), (20, 3, 5), (20, 23, 27), (9, 3, 23), (10, 28, 23), (22, 16, 29)]

/-- An integer witness for characteristic `41`. -/
def witness41 : State (Label ℚ) :=
  ![(8, 36, 4), (16, 7, 31), (28, 30, 24), (13, 6, 31), (1, 24, 27), (38, 0, 28)]

theorem certN : certB (okPow N 64) (TGL2Algebraic.Hypersurface.witness ℚ) = true := by
  decide +kernel

theorem cert5 : certB (okPrime 5) witness5 = true := by decide +kernel

theorem cert7 : certB (okPrime 7) witness7 = true := by decide +kernel

theorem cert11 : certB (okPrime 11) witness11 = true := by decide +kernel

theorem cert31 : certB (okPrime 31) witness31 = true := by decide +kernel

theorem cert41 : certB (okPrime 41) witness41 = true := by decide +kernel

end Hyp

namespace Bir

/-- A triple in the inverse domain in every characteristic: its inverse guard is `±1`. -/
def invPoint : Triple (TGL2Birational.Label ℚ) := ((1, 0, 1), (1, -1, 2), (-1, 0, -1))

/-- An integer witness for characteristic `3`. -/
def witness3 : State (TGL2Birational.Label ℚ) :=
  ![(1, 0, 2), (1, 0, 2), (1, 2, 1), (1, 2, 2), (2, 1, 0), (2, 2, 0)]

/-- An integer witness for characteristic `5`. -/
def witness5 : State (TGL2Birational.Label ℚ) :=
  ![(4, 3, 3), (1, 0, 1), (1, 4, 0), (0, 3, 1), (0, 1, 4), (0, 1, 4)]

/-- An integer witness for characteristic `7`. -/
def witness7 : State (TGL2Birational.Label ℚ) :=
  ![(5, 0, 1), (0, 4, 4), (3, 0, 5), (4, 3, 0), (1, 6, 1), (5, 6, 6)]

theorem cert210 : certB (okPow 210 64) (TGL2Birational.witness ℚ) invPoint = true := by
  decide +kernel

theorem cert3 : certB (okPrime 3) witness3 invPoint = true := by decide +kernel

theorem cert5 : certB (okPrime 5) witness5 invPoint = true := by decide +kernel

theorem cert7 : certB (okPrime 7) witness7 invPoint = true := by decide +kernel

end Bir

end IntegrableSystems.Simplex.TGL2CharP
