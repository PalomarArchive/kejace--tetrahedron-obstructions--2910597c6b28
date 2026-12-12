module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Products of rearranged words in a partially commutative setting

Two duplicate-free words that are permutations of each other have the same product when every
pair of letters that occurs in opposite orders in the two words has commuting values. This is
recorded through two order relations `C`: each word is `C`-ordered, and `C` cannot hold in both
directions on a pair of distinct letters that need not commute. This is the only commutation
argument in the N-simplex recovery theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.NSimplex

variable {E M : Type*} [Monoid M]

/-- Rearrangement of a word that keeps the relative order of every non-commuting pair. -/
theorem prod_map_eq_of_perm (g : E → M) (Indep C : E → E → Prop)
    (hcomm : ∀ a b, Indep a b → Commute (g a) (g b))
    (hasymm : ∀ a b, a ≠ b → ¬ Indep a b → C a b → C b a → False) :
    ∀ {l₁ l₂ : List E}, l₁.Perm l₂ → l₁.Nodup → l₁.Pairwise C → l₂.Pairwise C →
      (l₁.map g).prod = (l₂.map g).prod := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hp _ _ _
    rw [List.nil_perm.1 hp]
  | cons a t ih =>
    intro l₂ hp hnd h₁ h₂
    obtain ⟨p, s, rfl⟩ := List.append_of_mem (hp.mem_iff.1 List.mem_cons_self)
    have ht : t.Perm (p ++ s) := (hp.trans List.perm_middle).cons_inv
    have h₂' : (p ++ s).Pairwise C :=
      h₂.sublist ((List.Sublist.refl p).append (List.sublist_cons_self a s))
    rw [List.pairwise_cons] at h₁
    rw [List.nodup_cons] at hnd
    have hcross := (List.pairwise_append.1 h₂).2.2
    have hc : Commute (g a) ((p.map g).prod) := by
      refine Commute.list_prod_right _ _ fun y hy ↦ ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      have hbt : b ∈ t := ht.mem_iff.2 (List.mem_append_left s hb)
      have hab : a ≠ b := fun h ↦ hnd.1 (h ▸ hbt)
      by_cases hi : Indep a b
      · exact hcomm a b hi
      · exact (hasymm a b hab hi (h₁.1 b hbt) (hcross b hb a List.mem_cons_self)).elim
    simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append]
    rw [ih ht hnd.2 h₁.2 h₂', List.map_append, List.prod_append, ← mul_assoc, hc.eq, mul_assoc]

end IntegrableSystems.Simplex.NSimplex
