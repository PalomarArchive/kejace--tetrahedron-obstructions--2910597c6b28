module

public import Mathlib.Logic.Function.Basic

/-!+# Maps supported on two coordinates

The pair analogue of `SupportedMap.onTriple`, for Yang–Baxter maps and other local
updates. All assertions about reading the two outputs require distinct support sites.
-/

@[expose] public section

namespace IntegrableSystems.Simplex

variable {ι X : Type*} [DecidableEq ι]

/-- Read two indicated coordinates in their specified order. -/
def readPair (x : ι → X) (i j : ι) : X × X := (x i, x j)

/-- Apply a pair map at the two indicated sites. -/
def onPair (R : X × X → X × X) (i j : ι) (x : ι → X) : ι → X :=
  let y := R (readPair x i j)
  Function.update (Function.update x i y.1) j y.2

/-- Coordinates outside the support remain unchanged. -/
theorem onPair_of_ne (R : X × X → X × X) (i j l : ι) (x : ι → X)
    (hli : l ≠ i) (hlj : l ≠ j) : onPair R i j x l = x l := by
  simp [onPair, hli, hlj]

/-- Reading the supported output recovers the pair-map output. -/
theorem onPair_read (R : X × X → X × X) (i j : ι) (x : ι → X) (hij : i ≠ j) :
    readPair (onPair R i j x) i j = R (readPair x i j) := by
  simp [readPair, onPair, hij]

/-- Composition on the same distinct pair agrees with supporting the composed map. -/
theorem onPair_comp (R S : X × X → X × X) (i j : ι) (x : ι → X) (hij : i ≠ j) :
    onPair (R ∘ S) i j x = onPair R i j (onPair S i j x) := by
  funext l
  by_cases hli : l = i <;> by_cases hlj : l = j
  all_goals simp_all [onPair, readPair, Function.comp_apply]

end IntegrableSystems.Simplex
