import OMAStatements.S_mo_414524

open Filter Finset OMA.S_mo_414524
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  classical
  intro H
  obtain ⟨L,hL⟩ := (H 2 (by decide) 0 1 one_pos).1 (by norm_num)
  let rad (m : Fin 2 → ℤ) := Real.sqrt (∑ i, (m i : ℝ)^2)
  let D (n : ℕ) := {m : Fin 2 → ℤ | m ≠ 0 ∧ rad m ≤ n}
  have hfin (n : ℕ) : (D n).Finite := by
    apply (Set.Finite.pi' (fun _ : Fin 2 => Set.finite_Icc (-(n:ℤ)) (n:ℤ))).subset
    intro m hm i
    have hs : (m i : ℝ)^2 ≤ ∑ j, (m j : ℝ)^2 := single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (mem_univ i)
    have hh := (Real.sqrt_le_iff.mp hm.2).2
    have hpos : (0:ℝ) ≤ n := by positivity
    have h₁ : -(n:ℝ) ≤ (m i : ℝ) := by nlinarith
    have h₂ : (m i : ℝ) ≤ n := by nlinarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  let axis (j : ℕ) : Fin 2 → ℤ := ![(j:ℤ)+1,0]
  have hinj : Function.Injective axis := by
    intro a b he
    have h := congrFun he 0
    simp [axis] at h
    exact_mod_cast h
  have hr (j : ℕ) : rad (axis j) = j+1 := by
    simp [rad, axis, Fin.sum_univ_two, Real.sqrt_sq (by positivity : (0:ℝ) ≤ j+1)]
  have haxis (j : ℕ) : axis j ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simp [axis] at hh
    omega
  have hbound (n : ℕ) : (∑ j ∈ range n, (1/((j:ℝ)+1))) ≤ (S 2 0 1 n).re := by
    have hS : (S 2 0 1 n).re = ∑ m ∈ (hfin n).toFinset, 1/rad m := by
      unfold S
      rw [finsum_mem_eq_finite_toFinset_sum _ (hfin n)]
      simp [Complex.re_sum, rad]
    rw [hS]
    calc
      _ = ∑ m ∈ (range n).image axis, 1/rad m := by rw [sum_image hinj.injOn]; simp [hr]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        rintro m hm
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
        apply (hfin n).mem_toFinset.mpr
        refine ⟨haxis _, ?_⟩
        rw [hr]
        exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)) (fun m _ _ => by dsimp [rad]; positivity)
  have htop := tendsto_atTop_mono hbound Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hconv := (Complex.continuous_re.tendsto L).comp (hL.comp tendsto_natCast_atTop_atTop)
  exact not_tendsto_atTop_of_tendsto_nhds hconv htop
