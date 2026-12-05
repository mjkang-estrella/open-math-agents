import OMAStatements.S_mo_263670
import Mathlib

open Filter Topology Finset

theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  let A (h m : ℝ) := ∑ j, Real.exp ((u j - m) / h)
  have hA (h m : ℝ) : 0 < A h m := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have split (h m : ℝ) (hh : h ≠ 0) :
      h * Real.log (∑ j, Real.exp (u j / h)) = m + h * Real.log (A h m) := by
    have he (j : Fin (n + 1)) : Real.exp (u j / h) =
        Real.exp (m / h) * Real.exp ((u j - m) / h) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [he, ← Finset.mul_sum]
    change h * Real.log (Real.exp (m / h) * A h m) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (hA h m).ne', Real.log_exp, mul_add]
    field_simp
  have lim (s : Set ℝ) (m : ℝ) (i : Fin (n + 1)) (hi : u i = m)
      (hs : ∀ h ∈ s, h ≠ 0 ∧ ∀ j, (u j - m) / h ≤ 0) :
      Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) (𝓝[s] 0) (𝓝 m) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero_norm' (a := fun h : ℝ => |h| * Real.log (n + 1 : ℝ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (s := s) (a := (0 : ℝ))] with h hh
      have hu : A h m ≤ (n + 1 : ℝ) := by
        calc
          _ ≤ ∑ j : Fin (n + 1), (1 : ℝ) := by
            exact Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.mpr ((hs h hh).2 j)
          _ = _ := by simp
      have hl : 1 ≤ A h m := by
        have hi' : Real.exp ((u i - m) / h) = 1 := by simp [hi]
        rw [← hi']
        exact Finset.single_le_sum (f := fun j => Real.exp ((u j - m) / h))
          (fun j _ => (Real.exp_pos _).le) (mem_univ i)
      have hlog := Real.log_le_log (hA h m) hu
      simp only [Real.norm_eq_abs, abs_abs, split h m (hs h hh).1]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.log_nonneg hl)]
      exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    · have ht : Tendsto (fun h : ℝ => |h| * Real.log (n + 1 : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_abs.mul_const (Real.log (n + 1 : ℝ))).tendsto (0 : ℝ))
      exact ht.mono_left nhdsWithin_le_nhds
  let M := univ.sup' univ_nonempty u
  let m := univ.inf' univ_nonempty u
  refine ⟨fun h hh => split h M hh.ne', fun h hh => split h m hh.ne, ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := univ) univ_nonempty u
    apply lim (Set.Ioi 0) M i hi.symm
    intro h (hh : 0 < h)
    exact ⟨hh.ne', fun j => div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Finset.le_sup' u (mem_univ j))) hh.le⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (α := ℝᵒᵈ) (s := univ) univ_nonempty u
    apply lim (Set.Iio 0) m i hi.symm
    intro h (hh : h < 0)
    exact ⟨hh.ne, fun j => div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Finset.inf'_le u (mem_univ j))) hh.le⟩
