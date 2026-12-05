import OMAStatements.S_arxiv_2204_04976

open Nat

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976.main := by
  intro c m₁ m₂ a₁ a₂ hc h₁ h₂ hcp₁ hcp₂ hle he
  have hN : c*m₁*m₂ = m₁*a₂ + m₂*a₁ + 2 := by
    exact_mod_cast (show (c:ℤ)*m₁*m₂ = (m₁:ℤ)*a₂ + (m₂:ℤ)*a₁ + 2 by linarith)
  have odd_if_even (m a : ℕ) (hp : Nat.Coprime m a) (hm : m%2 = 0) : a%2 = 1 := by
    by_contra h
    have ha : a%2 = 0 := by omega
    have hd := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hm) (Nat.dvd_iff_mod_eq_zero.mpr ha)
    rw [hp.gcd_eq_one] at hd
    omega
  have hpar : (m₁ + m₂)%2 = 0 := by
    have h (x : ℕ) : x%2 ≡ x [MOD 2] := Nat.mod_modEq _ _
    have hl := ((h c).mul (h m₁)).mul (h m₂)
    have hr := (((h m₁).mul (h a₂)).add ((h m₂).mul (h a₁))).add (Nat.ModEq.refl 2)
    rw [hN] at hl
    have hm := hl.trans hr.symm
    by_cases hme : m₁%2 = 0
    · by_cases hme' : m₂%2 = 0
      · omega
      · have hmo : m₂%2 = 1 := by omega
        have ha := odd_if_even m₁ a₁ hcp₁ hme
        simp [Nat.ModEq, hme,hmo,ha] at hm
    · have hmo : m₁%2 = 1 := by omega
      by_cases hme' : m₂%2 = 0
      · have ha := odd_if_even m₂ a₂ hcp₂ hme'
        simp [Nat.ModEq, hme',hmo,ha] at hm
      · omega
  refine ⟨Nat.even_iff.mpr hpar,?_ ,?_,?_⟩
  · intro hm hn
    have ha : a₁=1 := by omega
    have ha' : a₂=1 := by omega
    simpa [hm,hn,ha,ha'] using hN
  · intro hm hn
    have ha : a₁=1 := by omega
    rw [hm,ha, mul_one, one_mul, mul_one] at hN
    have hb : 1 ≤ a₂ ∧ a₂ < m₂ := by omega
    have hc₂ : c = 2 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · have h' : c = 1 := by omega
        rw [h',one_mul] at hN
        omega
      · have h' : 3*m₂ ≤ c*m₂ := Nat.mul_le_mul_right m₂ (by omega)
        omega
    rw [hc₂] at hN
    refine ⟨hc₂,(m₂-1)/2,?_⟩
    omega
  · intro hm
    have ha₁ : a₁+1 ≤ m₁ := by omega
    have ha₂ : a₂+1 ≤ m₂ := by omega
    by_contra h
    have h' : 2*m₁*m₂ ≤ c*m₁*m₂ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h'₁ := Nat.mul_le_mul_left m₂ ha₁
    have h'₂ := Nat.mul_le_mul_left m₁ ha₂
    nlinarith
