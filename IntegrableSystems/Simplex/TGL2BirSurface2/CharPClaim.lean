module

public import IntegrableSystems.Simplex.TGL2BirSurface2.CharPCert
public import IntegrableSystems.Simplex.TGL2BirSurface2.JmC3

/-!
# T-GL2-BIR is false on the affine plane over every infinite field of characteristic `≠ 2`

`not_birationalClaim_two_of_two_ne_zero`: over every infinite field `K` with `2 ≠ 0`,
`BirationalClaim K 2` is false, witnessed by the linear family `[[p, p - q], [q, 0]]`, whose
image lies in no conjugate of the Borel subgroup when `2 ≠ 0` (`Claim.not_mem_conj_borel`).

| characteristic | witness |
| --- | --- |
| `0` and `p ∉ {2, 3, 5, 7, 11}` | rational witnesses, `CharP.cert1`, `CharP.cert2` |
| `5`, `7`, `11` | integer witnesses, `CharP.cert5`, `CharP.cert7`, `CharP.cert11` |
| `3` | curve over `𝔽₃(t)`, `JmC3` |

Characteristic `2` is not treated: there the family is triangularizable (the vector `(1, 1)`
is a common eigenvector), no state over `𝔽₂` is regular, and the smallest curve witness over
`𝔽₂(t)` found (`scripts/cas/tgl2_bir_surface2/curve_size2.py`) generates about 50 KB of Lean
text; it was not added. Over finite fields the claim holds vacuously
(`TGL2CharP.birationalClaim_of_finite`), so infinity of `K` is needed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirSurface2

open IntegrableSystems.Simplex.TGL2Birational (BirationalClaim)

variable {K : Type*} [Field K] [Infinite K]

/-- **T-GL2-BIR is false on the affine plane in every characteristic other than `2`**, with
the linear family `[[p, p - q], [q, 0]]` outside every Borel subgroup. -/
theorem not_birationalClaim_two_of_two_ne_zero (h2 : (2 : K) ≠ 0) : ¬ BirationalClaim K 2 := by
  by_cases h3 : (3 : K) = 0
  · exact JmC3.not_birationalClaim_two h3
  · exact CharP.not_birationalClaim_two_of_ne h2 h3

end IntegrableSystems.Simplex.TGL2BirSurface2
