import OMAStatements.S_arxiv_2112_04451

open Finset OMA.S_arxiv_2112_04451

namespace OMA.X_arxiv_2112_04451

private theorem mass (d : List Bool → ℝ) (hd : IsMartingale d) (n : ℕ) (σ : List Bool) :
    ∑ w : Fin n → Bool, d (σ ++ List.ofFn w) = (2 : ℝ)^n * d σ := by
  induction n generalizing σ with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    let e : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) := Fin.consEquiv (fun _ => Bool)
    have hh : (∑ w : Fin (n+1) → Bool, d (σ ++ List.ofFn w)) =
        ∑ v : Bool × (Fin n → Bool), d ((σ ++ [v.1]) ++ List.ofFn v.2) := by
      symm
      refine Fintype.sum_equiv e _ _ fun v => ?_
      rcases v with ⟨a,w⟩
      change d ((σ ++ [a]) ++ List.ofFn w) = d (σ ++ List.ofFn (Fin.cons a w))
      simp [List.append_assoc]
    rw [hh, Fintype.sum_prod_type]
    simp_rw [ih]
    rw [Fintype.sum_bool, ← mul_add, add_comm (d (σ ++ [true])), ← hd.2, pow_succ, mul_assoc]

end OMA.X_arxiv_2112_04451

open OMA.X_arxiv_2112_04451

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  classical
  intro δ k d σ hδ _ hd hσ
  let n := len δ k
  let t : ℝ := (δ : ℝ) * d σ
  let G : Finset (Fin n → Bool) := univ.filter fun w => d (σ ++ List.ofFn w) < t
  let B : Finset (Fin n → Bool) := Gᶜ
  have hδR : (1 : ℝ) < δ := by exact_mod_cast hδ
  have ht : 0 < t := mul_pos (by linarith) hσ
  have hb : (B.card : ℝ) * t ≤ (2 : ℝ)^n * d σ := by
    calc
      _ = ∑ _w ∈ B, t := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ B, d (σ ++ List.ofFn w) := by
        refine sum_le_sum fun w hw => ?_
        simpa [B, G] using hw
      _ ≤ ∑ w : Fin n → Bool, d (σ ++ List.ofFn w) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hd.1 _
      _ = _ := mass d hd n σ
  have hbd : (B.card : ℝ) * δ ≤ (2 : ℝ)^n := by
    apply (mul_le_mul_iff_right₀ hσ).mp
    simpa only [t, mul_assoc, mul_left_comm, mul_comm] using hb
  have hcard : (B.card : ℝ) + (G.card : ℝ) = (2 : ℝ)^n := by
    exact_mod_cast (show B.card + G.card = 2^n by simp [B])
  have hkg : (k : ℝ) + 1 ≤ (n : ℝ) * (1 - 1 / (δ : ℝ)) := by
    have hpos : (0 : ℚ) < 1 - 1 / δ := by
      apply sub_pos.mpr
      apply (div_lt_iff₀ (by linarith : 0 < δ)).mpr
      simpa using hδ
    have hh : ((k : ℚ) + 1) / (1-1/δ) ≤ (n : ℚ) := Nat.le_ceil _
    exact_mod_cast (div_le_iff₀ hpos).mp hh
  have hn : (n : ℝ) ≤ (2 : ℝ)^n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hg : (2 : ℝ)^n * (1 - 1/(δ : ℝ)) ≤ (G.card : ℝ) := by
    have hh : (B.card : ℝ) ≤ (2 : ℝ)^n / δ :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < δ)).mpr hbd
    rw [mul_sub, mul_one, mul_one_div]
    linarith
  have hfactor : (0 : ℝ) ≤ 1 - 1 / (δ : ℝ) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by linarith : (0 : ℝ) < δ)).mpr (by linarith)
  have hh := hkg.trans ((mul_le_mul_of_nonneg_right hn hfactor).trans hg)
  change k ≤ G.card
  exact_mod_cast (show (k : ℝ) ≤ (G.card : ℝ) by linarith)
