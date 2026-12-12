module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeSaturation
public import IntegrableSystems.Simplex.TetrahedronPolytopes.Enumeration

/-! Primitive off-plane common-zero directions are signed line generators.
The hypotheses are algebraic and explicit; the mixed-volume lower bounds
needed to deduce the common-zero condition remain a separate obligation. -/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem primitive_int_scalar_eq_unit {u v : Z3} (hu : PrimitiveLatticeVector u)
    {n : ℤ} (h : u = n • v) : n = 1 ∨ n = -1 := by
  rcases le_total 0 n with hn | hn
  · have heq : u = n.toNat • v := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg hn]
      exact h
    have hnat := hu n.toNat v heq
    exact Or.inl (by omega)
  · have heq : u = (-n).toNat • (-v) := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (neg_nonneg.mpr hn),
        neg_smul, smul_neg, neg_neg]
      exact h
    have hnat := hu (-n).toNat (-v) heq
    exact Or.inr (by omega)

theorem primitive_line_mem_signed_generators (G : Fin 4 → Z3) {u : Z3}
    (hu : PrimitiveLatticeVector u) (a : Fin 4) (n : ℤ) (h : u = n • G a) :
    u ∈ signedLineGenerators G := by
  rcases primitive_int_scalar_eq_unit hu h with hn | hn
  · rw [hn, one_smul] at h
    rw [h]
    fin_cases a <;> simp [signedLineGenerators]
  · rw [hn, neg_one_smul] at h
    rw [h]
    fin_cases a <;> simp [signedLineGenerators]

theorem d0_primitive_common_zero_mem_generators (i j k : ℤ)
    (hu : PrimitiveLatticeVector ![i, j, k]) (hoff : i ≠ 0)
    (hF : segmentDet d0F ![i, j, k] = 0)
    (hR : segmentDet d0R ![i, j, k] = 0) :
    ![i, j, k] ∈ signedLineGenerators d0Lines := by
  rcases (d0_common_zero i j k).mp ⟨hF, hR⟩ with hi | ⟨hj, hk⟩
  · exact (hoff hi).elim
  · rcases hj with hj | hj <;> rcases hk with hk | hk
    · apply primitive_line_mem_signed_generators d0Lines hu 0 i
      ext a
      fin_cases a <;> simp [d0Lines, hj, hk]
    · apply primitive_line_mem_signed_generators d0Lines hu 1 i
      ext a
      fin_cases a <;> simp [d0Lines, hj]
      omega
    · apply primitive_line_mem_signed_generators d0Lines hu 2 i
      ext a
      fin_cases a <;> simp [d0Lines, hk]
      omega
    · apply primitive_line_mem_signed_generators d0Lines hu 3 i
      ext a
      fin_cases a <;> simp [d0Lines] <;> omega

theorem b0_primitive_common_zero_mem_generators (i j k : ℤ)
    (hu : PrimitiveLatticeVector ![i, j, k]) (hoff : i ≠ k)
    (hF : segmentDet b0F ![i, j, k] = 0)
    (hR : segmentDet b0R ![i, j, k] = 0) :
    ![i, j, k] ∈ signedLineGenerators b0Lines := by
  rcases (b0_common_zero i j k).mp ⟨hF, hR⟩ with hik | ⟨hik, hj⟩
  · exact (hoff hik).elim
  · rcases hik with hi | hk <;> rcases hj with hj | hj
    · apply primitive_line_mem_signed_generators b0Lines hu 0 k
      ext a
      fin_cases a <;> simp [b0Lines, hi]
      omega
    · apply primitive_line_mem_signed_generators b0Lines hu 1 (-k)
      ext a
      fin_cases a <;> simp [b0Lines, hi]
      omega
    · apply primitive_line_mem_signed_generators b0Lines hu 2 i
      ext a
      fin_cases a <;> simp [b0Lines, hk]
      omega
    · apply primitive_line_mem_signed_generators b0Lines hu 3 i
      ext a
      fin_cases a <;> simp [b0Lines, hk]
      omega

end IntegrableSystems.Simplex.TetrahedronPolytopes
