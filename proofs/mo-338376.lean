import OMAStatements.S_mo_338376

open OMA.S_mo_338376 Real Filter

theorem OMA.solution : type_of% @OMA.S_mo_338376.main := by
  intro r a hr hr1 ha haπ
  let c := a / Real.cos a
  let W := 1 + c / (1-r)
  have hca := Real.cos_pos_of_mem_Ioo (x := a) ⟨by linarith [Real.pi_pos], haπ⟩
  have hc : 0 < c := div_pos ha hca
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hang (n : ℕ) : 0 < angle r a n ∧ angle r a n ≤ a := by
    exact ⟨mul_pos (pow_pos hr _) ha, mul_le_of_le_one_left ha.le (pow_le_one₀ hr.le hr1.le)⟩
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two ha haπ
  have ht (n : ℕ) : 0 < Real.tan (angle r a n) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (hang n).1 ((hang n).2.trans_lt haπ)
  have cotBound {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : Real.tan b ≤ b / Real.cos a := by
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos]) hba
    rw [Real.tan_eq_sin_div_cos]
    exact (div_le_div_of_nonneg_right (Real.sin_le hb) (hca.le.trans hcos)).trans
      (div_le_div_of_nonneg_left hb hca hcos)
  have term (n : ℕ) : Real.tan (angle r a n) ≤ c * r ^ (n+1) := by
    calc
      _ ≤ angle r a n / Real.cos a := cotBound (hang n).1.le (hang n).2
      _ = _ := by unfold angle c; ring
  change 0 < W ∧ _
  refine ⟨by unfold W; positivity, ?_, ?_⟩
  · intro y hy
    have hfirst : 0 < y * Real.tan a := mul_pos hy.1 htan
    have hpos (n : ℕ) : 0 < impact r a y n := by
      induction n with
      | zero => exact hfirst
      | succ n ih => exact add_pos ih (ht n)
    have upper (n : ℕ) : impact r a y n ≤ c * ∑ j ∈ Finset.range (n+1), r ^ j := by
      induction n with
      | zero =>
        simpa [impact] using
          (mul_le_of_le_one_left htan.le hy.2.le).trans (cotBound ha.le le_rfl)
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        exact add_le_add ih (term n)
    have below (n : ℕ) : impact r a y n < W := by
      have B := (hasSum_geometric_of_lt_one hr.le hr1).summable.sum_le_tsum
        (Finset.range (n+1)) (fun i _ => pow_nonneg hr.le i)
      rw [(hasSum_geometric_of_lt_one hr.le hr1).tsum_eq] at B
      have hh := (upper n).trans (mul_le_mul_of_nonneg_left B hc.le)
      dsimp [W]
      rw [div_eq_mul_inv]
      linarith
    refine ⟨?_, fun n => ⟨hpos n, below n⟩, ?_⟩
    · intro t ht'
      refine ⟨⟨mul_pos ht'.1 hfirst, ?_⟩, ⟨mul_pos (sub_pos.mpr ht'.2) hy.1, ?_⟩⟩
      · exact (mul_le_of_le_one_left hfirst.le ht'.2.le).trans_lt (below 0)
      · exact (mul_le_of_le_one_left hy.1.le (by linarith [ht'.1])).trans_lt hy.2
    · intro n t hτ
      refine ⟨⟨add_pos (hpos n) (mul_pos hτ.1 (ht n)), ?_⟩, ?_⟩
      · exact (add_le_add_right (mul_le_of_le_one_left (ht n).le hτ.2.le) _).trans_lt (below (n+1))
      · change (1-t)*level n+t*level (n+1) ∈ Set.Ioo (0 : ℝ) 1
        by_cases hn : Even n <;> simp [level, Nat.even_add_one, hn, Set.mem_Ioo] <;>
          constructor <;> linarith [hτ.1, hτ.2]
  · apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) _ tendsto_natCast_atTop_atTop
    intro N
    calc
      (N : ℝ) = ∑ _n ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun n _ => one_le_inv_iff₀.mpr
        ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [(hang n).1, Real.pi_pos], (hang n).2.trans_lt haπ⟩,
          Real.cos_le_one _⟩
