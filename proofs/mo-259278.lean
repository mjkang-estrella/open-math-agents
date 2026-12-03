import OMAStatements.S_mo_259278

open Filter Topology OMA.S_mo_259278

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q hq hq'
  let E := Real.exp q
  have hE : 0 < E := Real.exp_pos q
  have hE1 : 1 < E := by
    simpa [E] using (Real.exp_lt_exp.mpr hq)
  have hcoef : 0 < q / E := div_pos hq hE
  have step (n : ℕ) : tower q (n+1) = Real.exp (q / E * tower q n) := by
    rw [tower, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hc : q / E * E = q := div_mul_cancel₀ _ hE.ne'
  have hlo (n : ℕ) : tower q n ≤ E := by
    induction n with
    | zero => exact hE1.le
    | succ n ih =>
      rw [step]
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left ih hcoef.le).trans_eq hc
  have hmono : StrictMono (tower q) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      rw [step, tower, mul_one]
      simpa using Real.exp_lt_exp.mpr hcoef
    | succ n ih =>
      simpa only [step, Real.exp_lt_exp] using
        (mul_lt_mul_of_pos_left ih hcoef)
  have herr (n : ℕ) : E - tower q n ≤ q^n * (E-1) := by
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      have hstep : E - tower q (n+1) ≤ q * (E - tower q n) := by
        rw [step, show Real.exp (q / E * tower q n) =
          E * Real.exp (q / E * tower q n - q) by change _ = Real.exp q * _; rw [← Real.exp_add]; congr 1; ring]
        have h := mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp (q / E * tower q n - q)) hE.le
        have ha : E * (q / E * tower q n) = q * tower q n := by
          rw [← mul_assoc, mul_comm E, hc]
        rw [mul_add, mul_sub, ha, mul_one] at h
        linarith
      exact hstep.trans (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left ih hq.le])
  refine ⟨hmono, fun n => ⟨sub_nonneg.mpr (hlo n), herr n⟩, ?_⟩
  have hpow : Tendsto (fun n : ℕ => q^n * (E-1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (E-1)
  have hzero : Tendsto (fun n : ℕ => E - tower q n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n => sub_nonneg.mpr (hlo n)) herr
  simpa using (tendsto_const_nhds (x := E)).sub hzero
