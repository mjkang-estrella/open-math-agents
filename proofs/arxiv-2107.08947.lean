import OMAStatements.S_arxiv_2107_08947

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08947.main := by
  intro K _ _ ho p q a x hqp haq _ hx hroot
  letI := ho
  let n := p - q
  let b (i : ℕ) := a (q+i) / a q
  let S := ∑ i ∈ range (n+1), b i ^ 2
  have hb : b 0 = 1 := by simp [b,haq]
  have hs (i : ℕ) (hi : i ∈ range (n+1)) : b i ^ 2 ≤ S :=
    single_le_sum (fun j _ => sq_nonneg (b j)) hi
  have hS : 1 ≤ S := by simpa [hb] using hs 0 (by simp)
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  let C := (p+1 : K) * S
  have hC : 0 < C := mul_pos (by positivity) hS₀
  change C⁻¹ < |x|
  rw [← one_div, div_lt_iff₀ hC]
  by_cases h₁ : 1 < |x|
  · have hC₁ : 1 ≤ C := by
      calc
        1 = 1 * 1 := by simp
        _ ≤ ((p : K) + 1) * S := mul_le_mul (le_add_of_nonneg_left (Nat.cast_nonneg p)) hS zero_le_one (by positivity)
    exact h₁.trans_le (le_mul_of_one_le_right (abs_nonneg _) hC₁)
  · have hle : |x| ≤ 1 := le_of_not_gt h₁
    have hz : ∑ i ∈ range (n+1), b i * x^i = 0 := by
      have he : (a q * x^q) * (∑ i ∈ range (n+1), b i * x^i) =
          ∑ i ∈ range (n+1), a (q+i) * x^(q+i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [pow_add]
        dsimp [b]
        field_simp <;> ring
      exact (mul_eq_zero.mp (he.trans hroot)).resolve_left (mul_ne_zero haq (pow_ne_zero _ hx))
    rw [sum_range_succ'] at hz
    simp only [hb, pow_zero, mul_one] at hz
    have hone : (∑ i ∈ range n, b (i+1) * x^(i+1)) = -1 :=
      eq_neg_iff_add_eq_zero.mpr hz
    have hcoeff (i : ℕ) (hi : i ∈ range (n+1)) : |b i| ≤ S := by
      by_cases h : |b i| ≤ 1
      · exact h.trans hS
      · exact (le_self_pow₀ (le_of_not_ge h) (by decide : (2:ℕ) ≠ 0)).trans
          (by simpa [sq_abs] using hs i hi)
    have hsum : 1 ≤ ((n : K) * S) * |x| := by
      calc
        1 = |∑ i ∈ range n, b (i+1) * x^(i+1)| := by rw [hone]; simp
        _ ≤ ∑ i ∈ range n, |b (i+1) * x^(i+1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ range n, S * |x| := by
          apply sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hcoeff _ (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi))))
            (pow_le_of_le_one (abs_nonneg _) hle (Nat.succ_ne_zero _)) (by positivity) hS₀.le
        _ = ((n : K) * S) * |x| := by simp [nsmul_eq_mul, mul_assoc]
    have hn : (n : K) < (p : K) + 1 := by
      exact_mod_cast (show n < p+1 from (Nat.sub_le _ _).trans_lt (Nat.lt_succ_self p))
    have hstrict := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn hS₀) (abs_pos.mpr hx)
    exact hsum.trans_lt (by simpa [C, mul_comm |x|] using hstrict)
