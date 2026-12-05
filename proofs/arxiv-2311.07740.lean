import OMAStatements.S_arxiv_2311_07740

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ h₁ _ P _ hQ hR
  let m := n₂ / Nat.gcd n₁ n₂
  let n := n₁ / Nat.gcd n₁ n₂
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨R, hR⟩ := hR
  have hc : m.Coprime n :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left n₂ h₁)).symm
  let a := Int.gcdA (m : ℤ) (n : ℤ)
  let b := Int.gcdB (m : ℤ) (n : ℤ)
  have hab := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
  have hg : Int.gcd (m : ℤ) (n : ℤ) = 1 := hc
  rw [hg, Int.natCast_one] at hab
  change (1 : ℤ) = m * a + n * b at hab
  refine ⟨a • Q + b • R, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hQ, hR]
  change a • (m • P) + b • (n • P) = P
  rw [← natCast_zsmul P m, ← natCast_zsmul P n, ← mul_zsmul, ← mul_zsmul, ← add_zsmul,
    mul_comm a (m : ℤ), mul_comm b (n : ℤ), ← hab, one_zsmul]
