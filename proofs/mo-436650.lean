import OMAStatements.S_mo_436650

open OMA.S_mo_436650 Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  classical
  let pt : ℝ → Line := (↑)
  have hinj : Function.Injective pt := OnePoint.coe_injective
  let f (x y : ℝ) := if y=1 then x else if x=0 then 0 else 1
  let S := extend f {pt 0} {pt 0}
  have hS : Number S := Number.apply f (fun t => ⟨t,1,by simp [f]⟩) (.point _) (.point _)
  have hc : Continuous pt := OnePoint.continuous_coe
  have h0 : pt 0 ∈ S := by
    refine ⟨_,rfl,_,rfl,fun _ => 0,fun _ => 0,tendsto_const_nhds,tendsto_const_nhds,?_⟩
    simpa [f,pt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => pt 0) atTop (𝓝 (pt 0)))
  have h1 : pt 1 ∈ S := by
    let u (n : ℕ) := 1 / ((n:ℝ)+1)
    have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨_,rfl,_,rfl,u,fun _ => 0,hc.continuousAt.tendsto.comp hu,tendsto_const_nhds,?_⟩
    have he (n : ℕ) : f (u n) 0 = 1 := by simp [f,show u n ≠ 0 by dsimp [u]; positivity]
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => pt 1) atTop (𝓝 (pt 1)))
  have h2 : pt 2 ∉ S := by
    rintro ⟨a,ha,b,hb,u,v,hu,hv,hf⟩
    change b=pt 0 at hb
    subst b
    have hy := hv.eventually_ne (hinj.ne (show (0:ℝ) ≠ 1 by norm_num))
    have hpair : pt 2 ∈ ({pt 0,pt 1} : Set Line) := by
      apply (((Set.finite_singleton (pt 1)).insert (pt 0)).isClosed).mem_of_tendsto hf
      filter_upwards [hy] with n hn
      have hn' : v n ≠ 1 := fun h => hn (congrArg pt h)
      by_cases hz : u n = 0 <;> simp [f,hn',hz,pt]
    rcases hpair with he|he
    · exact (by norm_num : (2:ℝ) ≠ 0) (hinj he)
    · exact (by norm_num : (2:ℝ) ≠ 1) (hinj he)
  intro hall
  have mem : S ∈ {X : Set Line | Number X ∧ ¬ ∃ a : Line, X = {a}} := by
    refine ⟨hS,?_⟩
    rintro ⟨a,ha⟩
    rw [ha] at h0 h1
    exact (hinj.ne (show (0:ℝ) ≠ 1 by norm_num)) (h0.trans h1.symm)
  rw [hall] at mem
  exact h2 (mem_singleton_iff.mp mem ▸ mem_univ _)

