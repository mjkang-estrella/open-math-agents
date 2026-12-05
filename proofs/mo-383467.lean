import OMAStatements.S_mo_383467

namespace OMA.X_mo_383467

open Finset

private lemma factorial_product (m : ℕ) : (∏ i ∈ Finset.Icc 1 m, i) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, prod_insert (by simp), ih, Nat.factorial_succ]

private lemma factors_dvd {n : ℕ} (s : Finset ℕ)
    (h : ∀ k ∈ s, 0 < k ∧ k < n) : (∏ k ∈ s, k) ∣ (n - 1).factorial := by
  rw [← factorial_product]
  apply prod_dvd_prod_of_subset
  intro j hj
  have := h j hj
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private lemma divides (n : ℕ) (hn : 5 < n) (hp : ¬ n.Prime) : 2 * n ∣ (n - 1).factorial := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · by_cases h₀ : k ≤ 4
    · have hcases : n = 6 ∨ n = 8 := by omega
      rcases hcases with rfl | rfl <;> decide
    · have hh := factors_dvd (n := n) {4, k} (by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        omega)
      rw [prod_insert (by simp; omega), prod_singleton] at hh
      convert hh using 1
      omega
  · obtain ⟨a, ⟨k, hn_eq⟩, ha₁, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    have hk₁ : 1 < k := by
      by_contra! hh
      interval_cases k <;> simp at hn_eq <;> omega
    have hak : a < a * k := by simpa using Nat.mul_lt_mul_of_pos_left hk₁ (by omega : 0 < a)
    have hka : k < a * k := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < a by omega) (by omega : 0 < k)
    have ha₂ : 2 < a := by
      by_contra! h
      have h₂ : a = 2 := by omega
      exact (Nat.not_even_iff_odd.mpr ho) ⟨k, by simpa [h₂, two_mul] using hn_eq⟩
    have hk₂ : 2 < k := by
      by_contra! h
      have h₂ : k = 2 := by omega
      exact (Nat.not_even_iff_odd.mpr ho) ⟨a, by simpa [h₂, mul_two] using hn_eq⟩
    by_cases h : a = k
    · subst k
      have ha : 2 * a < a * a := Nat.mul_lt_mul_of_pos_right ha₂ (by omega)
      have hh := factors_dvd (n := n) {a, 2 * a} (by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        omega)
      rw [prod_insert (by simp; omega), prod_singleton] at hh
      convert hh using 1
      rw [hn_eq] <;> ring
    · have hh := factors_dvd (n := n) {2, a, k} (by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        omega)
      rw [prod_insert (by simp; omega), prod_insert (by simpa using h), prod_singleton] at hh
      convert hh using 1
      rw [hn_eq] <;> ring

end OMA.X_mo_383467

theorem OMA.solution : type_of% @OMA.S_mo_383467.main := by
  intro n hn hp
  obtain ⟨k, hk⟩ := OMA.X_mo_383467.divides n hn hp
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hg : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    have hn₁ : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    rw [← hn₁]
    exact Real.Gamma_nat_eq_factorial (n - 1)
  have hval : Real.pi * Real.Gamma (n : ℝ) / (2 * n) = (k : ℝ) * Real.pi := by
    rw [hg]
    have hk' : ((n - 1).factorial : ℝ) = 2 * (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [hk']
    field_simp [hN] <;> ring
  rw [hval, ← Int.cast_natCast k, Real.sin_int_mul_pi]
  norm_num
