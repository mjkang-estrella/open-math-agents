import OMAStatements.S_mo_223262

open Set Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := by
  classical
  intro H
  let ev (g : C(ℝ,ℝ)) : ℝ → ℝ := g
  have hcont : Continuous ev := continuous_pi fun x => continuous_eval_const x
  have hd : DenseRange ev := by
    intro f
    let P (s : Finset ℝ) := Lagrange.interpolate s id f
    let g (s : Finset ℝ) : C(ℝ,ℝ) := ⟨fun x => (P s).eval x, (P s).continuous⟩
    have hlim : Tendsto (fun s => ev (g s)) atTop (𝓝 f) := by
      apply tendsto_pi_nhds.mpr
      intro x
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop ({x} : Finset ℝ)] with s hs
      exact (Lagrange.eval_interpolate_at_node (v := id) (r := f)
        Function.injective_id.injOn (hs (Finset.mem_singleton_self x))).symm
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun s => mem_range_self (g s))
  have hc := (H ℝ ℝ inferInstance ⟨0,1,zero_ne_one⟩).mp (hd.separableSpace hcont)
  exact Set.not_countable_univ (α := ℝ) (Set.to_countable _)

