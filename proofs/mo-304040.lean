import OMAStatements.S_mo_304040

namespace OMA.P_mo_304040

open OMA.S_mo_304040 Filter Set Complex Metric
open scoped Topology BigOperators

private theorem residue_pos (x : ℝ) (n : ℕ) : 0 < residueWeight x n := by
  induction n with
  | zero => simp [residueWeight]
  | succ n ih =>
    rw [residueWeight, tower]
    exact mul_pos ih (Real.exp_pos _)

private theorem weight_pos (x : ℝ) (n : ℕ) : 0 < weight x n := by
  exact Finset.sum_pos (fun i _ => residue_pos x i) (by
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩)

private theorem weight_succ (x : ℝ) (n : ℕ) :
    weight x (n+1) = weight x n + residueWeight x (n+1) := by
  exact Finset.sum_range_succ _ _

private theorem tower_monotone (x : ℝ) : Monotone (tower x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tower]
  linarith [Real.add_one_le_exp (tower x n)]

private theorem residue_double (x : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    2 * residueWeight x n ≤ residueWeight x (n+1) := by
  have h1 : 0 ≤ tower x 1 := (Real.exp_pos _).le
  have h2 : 1 ≤ tower x 2 := by
    rw [show 2 = 1+1 by decide, tower]
    linarith [Real.add_one_le_exp (tower x 1)]
  have h3 : 2 ≤ tower x 3 := by
    rw [show 3 = 2+1 by decide, tower]
    linarith [Real.add_one_le_exp (tower x 2)]
  have ht := h3.trans (tower_monotone x (show 3 ≤ n+1 by omega))
  rw [residueWeight, mul_comm 2]
  exact mul_le_mul_of_nonneg_left ht (residue_pos x n).le

private theorem eventual_bound (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in (atTop : Filter ℕ),
      weight x m / residueWeight x (m+1) ≤ C := by
  let C := max 1 (weight x 2 / residueWeight x 3)
  have hC : (1 : ℝ) ≤ C := le_max_left _ _
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  have aux (i : ℕ) : weight x (i+2) ≤ C * residueWeight x (i+3) := by
    induction i with
    | zero => exact (div_le_iff₀ (residue_pos x 3)).mp (le_max_right _ _)
    | succ i ih =>
      change weight x ((i+2)+1) ≤ C * residueWeight x (i+3+1)
      rw [weight_succ]
      calc
        weight x (i+2) + residueWeight x (i+3) ≤
            C * residueWeight x (i+3) + C * residueWeight x (i+3) := by
          exact add_le_add ih
            (le_mul_of_one_le_left (residue_pos x (i+3)).le hC)
        _ = C * (2 * residueWeight x (i+3)) := by ring
        _ ≤ C * residueWeight x (i+3+1) :=
          mul_le_mul_of_nonneg_left (residue_double x (by omega)) (zero_le_one.trans hC)
  filter_upwards [eventually_ge_atTop 2] with m hm
  apply (div_le_iff₀ (residue_pos x (m+1))).mpr
  obtain ⟨i, rfl⟩ : ∃ i, m = i+2 := ⟨m-2, by omega⟩
  exact aux i

private theorem sphere_no_pole (m j : ℕ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) ((m : ℝ)+1/2)) : z - (j : ℂ) ≠ 0 := by
  intro h
  have heq := sub_eq_zero.mp h
  subst z
  have h' : (j : ℝ) = (m : ℝ)+1/2 := by
    simpa [mem_sphere, dist_zero_right] using hz
  rcases le_or_gt j m with hm | hm
  · have hx : (j : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · have hx : (m : ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hm)
    linarith

private theorem circle_sum (r : ℝ) (t : Finset ℕ) (f : ℕ → ℂ → ℂ)
    (h : ∀ j ∈ t, CircleIntegrable (f j) 0 r) :
    (∮ z in C(0, r), ∑ j ∈ t, f j z) = ∑ j ∈ t, ∮ z in C(0, r), f j z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    have ht (i : ℕ) (hi : i ∈ t) := h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj, ← ih ht]
    have hfun : (∑ i ∈ t, f i) = (fun z => ∑ i ∈ t, f i z) := by
      funext z
      exact Finset.sum_apply z _ _
    exact circleIntegral.integral_add hj' (hfun ▸ CircleIntegrable.sum t ht)

private theorem one_pole {F : ℂ → ℂ} (hF : Differentiable ℂ F) (m j : ℕ) :
    (∮ z in C(0, (m : ℝ)+1/2), (z-(j : ℂ))⁻¹ * F z) =
      if j ≤ m then (2*(Real.pi : ℂ)*Complex.I)*F j else 0 := by
  split_ifs with h
  · have hj : (j : ℂ) ∈ ball (0 : ℂ) ((m : ℝ)+1/2) := by
      have h' : (j : ℝ) ≤ m := by exact_mod_cast h
      simpa [mem_ball, dist_zero_right] using
        (show (j : ℝ) < (m : ℝ)+1/2 by linarith)
    simpa only [smul_eq_mul] using hF.diffContOnCl.circleIntegral_sub_inv_smul hj
  · have h' : (m : ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge h))
    have avoid (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ((m : ℝ)+1/2)) :
        z-(j : ℂ) ≠ 0 := by
      intro hz'
      have heq := sub_eq_zero.mp hz'
      subst z
      have h'' : (j : ℝ) ≤ (m : ℝ)+1/2 := by
        simpa [mem_closedBall, dist_zero_right] using hz
      linarith
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      (by positivity) Set.countable_empty
    · exact ((continuous_id.sub continuous_const).continuousOn.inv₀ avoid).mul hF.continuous.continuousOn
    · intro z hz
      have hd : DifferentiableAt ℂ (fun w : ℂ => w - (j : ℂ)) z :=
        differentiableAt_id.sub_const _
      exact (hd.inv (avoid z (ball_subset_closedBall hz.1))).mul (hF z)

private theorem contour_eq {x : ℝ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (heval : ∀ j : ℕ, F j = residueWeight x j) (m n : ℕ) :
    contour F m n = weight x (min m n) := by
  unfold contour
  simp only [Finset.sum_mul]
  rw [circle_sum]
  · simp_rw [one_pole hF, heval]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.range (n+1)).filter (fun j => j ≤ m) =
        Finset.range (min m n + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_min]
      tauto
    rw [hfilter, ← Finset.mul_sum, inv_mul_eq_div, mul_div_cancel_left₀]
    · simp [weight]
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  · intro j _
    exact (((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun _ hz => sphere_no_pole m j hz)).mul hF.continuous.continuousOn).circleIntegrable (by positivity)

private noncomputable def row (x : ℝ) (a : ℕ → ℂ) (m N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), ((weight x (min m n) : ℂ) / weight x n) * a n

private theorem row_identity (x : ℝ) (a : ℕ → ℂ) (m N : ℕ) (hm : m ≤ N) :
    (weight x (m+1) : ℂ) * row x a m N -
      (weight x m : ℂ) * row x a (m+1) N =
      (residueWeight x (m+1) : ℂ) * ordinarySum a m := by
  unfold row ordinarySum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ n ∈ Finset.range (N+1),
      if n ≤ m then (residueWeight x (m+1) : ℂ) * a n else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        have hn : (weight x n : ℂ) ≠ 0 := by exact_mod_cast (weight_pos x n).ne'
        by_cases h : n ≤ m
        · rw [if_pos h, min_eq_right h, min_eq_right (h.trans (Nat.le_succ m)),
            div_self hn, one_mul, weight_succ, Complex.ofReal_add]
          ring
        · have h' : m+1 ≤ n := by omega
          rw [if_neg h, min_eq_left (Nat.le_of_succ_le h'), min_eq_left h']
          ring
    _ = _ := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (N+1)).filter (fun n => n ≤ m) = Finset.range (m+1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        omega
      rw [hf]

private theorem correct_limit {x : ℝ} {a G : ℕ → ℂ} {s : ℂ}
    (hrow : ∀ m, Tendsto (row x a m) atTop (𝓝 (G m)))
    (hG : Tendsto G atTop (𝓝 s)) :
    Tendsto (ordinarySum a) atTop (𝓝 s) := by
  have hid (m : ℕ) :
      (weight x (m+1) : ℂ) * G m - (weight x m : ℂ) * G (m+1) =
        (residueWeight x (m+1) : ℂ) * ordinarySum a m := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds.mul (hrow m)).sub (tendsto_const_nhds.mul (hrow (m+1))))
      tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    exact row_identity x a m N hN
  have herr (m : ℕ) :
      G m - ordinarySum a m = ((weight x m / residueWeight x (m+1) : ℝ) : ℂ) *
        (G (m+1) - G m) := by
    have hne : (residueWeight x (m+1) : ℂ) ≠ 0 := by
      exact_mod_cast (residue_pos x (m+1)).ne'
    have he := hid m
    rw [weight_succ, Complex.ofReal_add] at he
    rw [Complex.ofReal_div]
    field_simp
    linear_combination he
  obtain ⟨C, _, hbound⟩ := eventual_bound x
  have hstep : Tendsto (fun m : ℕ => G (m+1) - G m) atTop (𝓝 0) := by
    simpa using (hG.comp (tendsto_add_atTop_nat 1)).sub hG
  have herror : Tendsto (fun m => G m - ordinarySum a m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun m => C * ‖G (m+1) - G m‖)
      (.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hbound] with m hm
      change ‖G m - ordinarySum a m‖ ≤ C * ‖G (m+1) - G m‖
      rw [herr, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (weight_pos x m).le (residue_pos x (m+1)).le)]
      exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    · have hc : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
      simpa using hc.mul hstep.norm
  simpa [sub_sub_cancel] using hG.sub herror

end OMA.P_mo_304040

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304040.main) := by
  rintro ⟨x, F, a, G, s, hF, heval, hc, hG, hdiv⟩
  apply hdiv
  apply P_mo_304040.correct_limit (x := x) (G := G) _ hG
  intro m
  have heq : P_mo_304040.row x a m = S_mo_304040.contourPartial x F a m := by
    funext N
    unfold P_mo_304040.row S_mo_304040.contourPartial
    apply Finset.sum_congr rfl
    intro j _
    rw [P_mo_304040.contour_eq hF heval]
  rw [heq]
  exact hc m
