import OMAStatements.S_mo_159093
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hs hh
  constructor
  · intro x hx y hy
    exact le_of_tendsto ((hh x hx).edist (hh y hy))
      (Eventually.of_forall fun n => (hs n).1 hx hy)
  · have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hconst : Tendsto (fun n => fs n 0) atTop (nhds (0 : ℝ)) := by
      simpa only [funext fun n => (hs n).2] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    exact tendsto_nhds_unique (hh 0 h₀) hconst
