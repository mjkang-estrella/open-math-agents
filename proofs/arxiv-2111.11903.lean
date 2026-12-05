import OMAStatements.S_arxiv_2111_11903

namespace OMA.X_arxiv_2111_11903

open PowerSeries

private theorem coeff_step (k m : ℕ) :
    coeff (k+1) (catalanSeries^(m+1)) =
      coeff (k+1) (catalanSeries^m) + coeff k (catalanSeries^(m+2)) := by
  have h : catalanSeries^(m+1) =
      catalanSeries^m + (catalanSeries^(m+2))*X := by
    calc
      _ = catalanSeries^m * (catalanSeries^2*X+1) := by
        rw [catalanSeries_sq_mul_X_add_one, pow_succ]
      _ = _ := by rw [mul_add, mul_one, ← mul_assoc, ← pow_add, add_comm]
  rw [h, map_add, coeff_succ_mul_X]

private theorem coeff_formula (k m : ℕ) :
    (2*k+m) * coeff k (catalanSeries^m) = m * (2*k+m).choose k := by
  induction k generalizing m with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k hk =>
    induction m with
    | zero => simp [coeff_one]
    | succ m hm =>
      let r := 2*(k+1)+m
      have hr : 0 < r := by dsimp [r]; omega
      have h₂ : r * coeff k (catalanSeries^(m+2)) = (m+2)*r.choose k := by
        have he : 2*k+(m+2) = r := by dsimp [r]; omega
        simpa only [he] using hk (m+2)
      have hC₁ : (r+1)*r.choose (k+1) = (r+1).choose (k+1)*(r+1-(k+1)) := by
        rw [mul_comm (r+1)]
        exact Nat.choose_mul_succ_eq r (k+1)
      have hC₂ := Nat.add_one_mul_choose_eq r k
      have hdiff : r+1-(k+1) = k+m+2 := by dsimp [r]; omega
      change (r+1) * coeff (k+1) (catalanSeries^(m+1)) = (m+1)*(r+1).choose (k+1)
      apply Nat.mul_left_cancel hr
      calc
        _ = (r+1)*(r*coeff (k+1) (catalanSeries^m) + r*coeff k (catalanSeries^(m+2))) := by
          rw [coeff_step]
          ring
        _ = m*((r+1)*r.choose (k+1))+(m+2)*((r+1)*r.choose k) := by
          rw [show r*coeff (k+1) (catalanSeries^m) = m*r.choose (k+1) from hm, h₂]
          ring
        _ = _ := by
          rw [hC₁,hC₂,hdiff]
          dsimp only [r]
          ring

theorem result : type_of% @OMA.S_arxiv_2111_11903.main := by
  intro n l h
  have he : 2*(n-l)+2*l=2*n := by omega
  simpa only [he] using coeff_formula (n-l) (2*l)

end OMA.X_arxiv_2111_11903

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := OMA.X_arxiv_2111_11903.result
