import OMAStatements.S_mo_74976

open Set MeasureTheory Finset OMA.S_mo_74976
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro t ht
  let A := Finset.Icc 1 ⌊t⌋₊
  let b (n : ℕ) := (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)/n)
  have hx (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      f s = (∑ n ∈ A, b n s) - Real.log s := by
    dsimp only [f]
    congr 1
    have he : (A.filter fun n : ℕ => (n : ℝ) ≤ s) = Finset.Icc 1 ⌊s⌋₊ := by
      ext n
      simp only [A, mem_filter, Finset.mem_Icc]
      exact ⟨fun h => ⟨h.1.1, Nat.le_floor h.2⟩,
        fun h => ⟨⟨h.1, h.2.trans (Nat.floor_mono hs.2)⟩,
          (Nat.cast_le.mpr h.2).trans (Nat.floor_le hs.1)⟩⟩
    rw [← he, sum_filter]
    rfl
  have hi (n : ℕ) : IntervalIntegrable (b n) volume 0 t := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (by simp [uIoc_of_le ht, Real.volume_Ioc])).indicator measurableSet_Ici
  have hl : IntervalIntegrable Real.log volume 0 t := intervalIntegral.intervalIntegrable_log'
  have hb (n : ℕ) (hn : n ∈ A) :
      (∫ s in (0 : ℝ)..t, b n s) = (t-n)/n := by
    have hn₁ : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn₂ : (n : ℝ) ≤ t := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le ht)
    have he : Set.Ici (n : ℝ) ∩ Set.Ioc 0 t = Set.Icc (n : ℝ) t := by
      ext s
      exact ⟨fun hs => ⟨hs.1,hs.2.2⟩, fun hs => ⟨hs.1, hn₁.trans_le hs.1, hs.2⟩⟩
    rw [intervalIntegral.integral_of_le ht]
    dsimp only [b]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, he,
      integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hn₂), smul_eq_mul]
    ring
  calc
    F t = ∫ s in (0 : ℝ)..t, (∑ n ∈ A, b n s) - Real.log s := by
      unfold F
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact hx
    _ = (∑ n ∈ A, (∫ s in (0 : ℝ)..t, b n s)) - (t * Real.log t - t) := by
      have hB : IntervalIntegrable (fun s => ∑ n ∈ A, b n s) volume 0 t := by
        have e : (fun s => ∑ n ∈ A, b n s) = ∑ n ∈ A, b n := by
          funext s
          rw [Finset.sum_apply]
        rw [e]
        exact IntervalIntegrable.sum A (fun n _ => hi n)
      rw [intervalIntegral.integral_sub hB hl,
        intervalIntegral.integral_finsetSum (fun n _ => hi n), integral_log_from_zero]
    _ = _ := by
      rw [sum_congr rfl hb]
      ring
