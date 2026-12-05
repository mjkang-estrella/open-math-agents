import OMAStatements.S_mo_181713

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_181713.main := by
  classical
  intro g α hg hα s hs
  obtain ⟨C,hC⟩ := hg
  let e : ℝ := 1/2-s.re
  have he : e < -1 := by dsimp [e]; linarith
  have S := Real.summable_nat_rpow.mpr he
  let z (i n : ℕ) : ℂ := if hn : 2 ≤ n then
    if hi : i < g n then α n ⟨i,hi⟩ * (n:ℂ)^(-s) else 0 else 0
  have bound (n : ℕ) (hn : 2 ≤ n) (i : Fin (g n)) :
      ‖α n i * (n:ℂ)^(-s)‖ ≤ (n:ℝ)^e := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    rw [show e = 1/2 + -s.re by rfl,Real.rpow_add (by positivity : 0 < (n:ℝ)),
      ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (hα n hn i) (by positivity)
  constructor
  · apply (S.mul_left (C:ℝ)).of_nonneg_of_le
    · intro n; split_ifs <;> positivity
    · intro n
      split_ifs with hn
      · calc
          _ ≤ ∑ _i : Fin (g n), (n:ℝ)^e := sum_le_sum fun i _ => bound n hn i
          _ = (g n:ℝ) * (n:ℝ)^e := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hC n) (by positivity)
      · positivity
  · have hz (i n : ℕ) : ‖z i n‖ ≤ (n:ℝ)^e := by
      unfold z
      split_ifs with hn hi <;> first | exact bound n hn _ | (simp; positivity)
    have hprod (i : ℕ) : Multipliable (fun n => (1-z i n)⁻¹) := by
      have hzsum : Summable fun n => ‖-z i n‖ :=
        S.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by simpa using hz i n)
      have nz (n : ℕ) : 1 + -z i n ≠ 0 := by
        by_cases hn : 2 ≤ n
        · have lt := (hz i n).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
              (by exact_mod_cast (show 1 < n by omega)) (by linarith : e < 0))
          intro h
          have hz1 : z i n = 1 := by linear_combination -h
          simp [hz1] at lt
        · simp [z,hn]
      simpa [sub_eq_add_neg] using (multipliable_one_add_of_summable hzsum).inv₀
        (tprod_one_add_ne_zero_of_summable nz hzsum)
    apply (multipliable_prod (s := range C) (fun i _ => hprod i)).congr
    intro n
    by_cases hn : 2 ≤ n
    · rw [if_pos hn,prod_fin_eq_prod_range]
      symm
      calc
        _ = ∏ i ∈ range (g n), (1-z i n)⁻¹ := by
          apply prod_congr rfl
          intro i hi
          simp [z,hn,mem_range.mp hi]
        _ = _ := prod_subset (range_mono (hC n)) (fun i _ hi => by
          simp [z,hn,show ¬ i < g n from fun h => hi (mem_range.mpr h)])
    · simp [z,hn]
