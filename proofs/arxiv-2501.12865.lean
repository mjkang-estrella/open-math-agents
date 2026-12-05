import OMAStatements.S_arxiv_2501_12865

open OMA.S_arxiv_2501_12865 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12865.main := by
  intro k p b S hp hp4 hb hS N D P hN hD hne hneg hsob
  have hp0 : 0 < p := by linarith
  have ht : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
  have component (i) : S ^ (p / (p-2)) ≤ N i := by
    have hni := hN i
    have hn : N i ≤ P i := by rw [← hne]; exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb.le (hD i)) ht)
    have hh := Real.log_le_log hni (hn.trans (hsob i))
    rw [Real.log_mul (Real.rpow_pos_of_pos hS _).ne' (Real.rpow_pos_of_pos hni _).ne',
      Real.log_rpow hS, Real.log_rpow hni] at hh
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hS _) hni).1
    rw [Real.log_rpow hS, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p-2)]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => component i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hpos : 0 ≤ (p-2)/(4*p) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc _ = (p-2)/(4*p) * (↑(k+1) * S ^ (p/(p-2))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hsum hpos
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hneg i).le)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
    field_simp [hp0.ne']
    <;> nlinarith
  · have he : ∑ i, P i = (∑ i, N i) + b * (∑ i, D i)^2 := by
      calc
        _ = ∑ i, (N i + b * D i * ∑ j, D j) := Finset.sum_congr rfl fun i _ => (hne i).symm
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    unfold energy
    rw [he]
    apply le_of_eq
    ring
