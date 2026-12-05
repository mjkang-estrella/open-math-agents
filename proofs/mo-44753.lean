import OMAStatements.S_mo_44753

open OMA.S_mo_44753 Filter Topology

private lemma exact_deriv {e a b u} (h : DualEval e a b u) (hu : u=false) :
    e.eval 0 = a ∧ HasDerivAt e.eval b 0 := by
  induction h with
  | var => exact ⟨rfl,hasDerivAt_id 0⟩
  | const c => exact ⟨rfl,hasDerivAt_const 0 c⟩
  | add hf hg ih jh =>
    obtain ⟨ha,hb⟩ := Bool.or_eq_false_iff.mp hu
    exact ⟨congrArg₂ (·+·) (ih ha).1 (jh hb).1,(ih ha).2.fun_add (jh hb).2⟩
  | neg hf ih => exact ⟨congrArg Neg.neg (ih hu).1,(ih hu).2.neg⟩
  | mul hf hg ih jh =>
    obtain ⟨ha,hb⟩ := Bool.or_eq_false_iff.mp hu
    exact ⟨congrArg₂ (·*·) (ih ha).1 (jh hb).1,by simpa only [Expr.eval,(ih ha).1,(jh hb).1] using (ih ha).2.fun_mul (jh hb).2⟩
  | div hf hg hc ih jh =>
    obtain ⟨ha,hb⟩ := Bool.or_eq_false_iff.mp hu
    have hz := (jh hb).1
    refine ⟨congrArg₂ (·/·) (ih ha).1 hz,?_⟩
    simpa only [Expr.eval,(ih ha).1,hz] using ((ih ha).2.fun_div (jh hb).2 (hz.trans_ne hc))
  | cancel => contradiction
  | exp hf ih =>
    exact ⟨congrArg Complex.exp (ih hu).1,by simpa only [Expr.eval,(ih hu).1] using (ih hu).2.cexp⟩
  | log hf ha ih =>
    have he := (ih hu).1
    refine ⟨congrArg Complex.log he,?_⟩
    simpa only [Expr.eval,Function.comp_def,he,div_eq_mul_inv,mul_comm] using
      ((Complex.hasDerivAt_log (he.symm ▸ ha)).comp 0 (ih hu).2)

theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro e a b u he
  induction he with
  | var => exact ⟨Eventually.of_forall fun _ => trivial, tendsto_id.mono_left nhdsWithin_le_nhds⟩
  | const => exact ⟨Eventually.of_forall fun _ => trivial,tendsto_const_nhds⟩
  | add hf hg ih jh => exact ⟨ih.1.and jh.1,ih.2.add jh.2⟩
  | neg hf ih => exact ⟨ih.1,ih.2.neg⟩
  | mul hf hg ih jh => exact ⟨ih.1.and jh.1,ih.2.mul jh.2⟩
  | div hf hg hc ih jh => exact ⟨ih.1.and (jh.1.and (jh.2.eventually_ne hc)),ih.2.div jh.2 hc⟩
  | @cancel f g b d hf hg hd ih jh =>
    obtain ⟨h0,hf'⟩ := exact_deriv hf rfl
    obtain ⟨h1,hg'⟩ := exact_deriv hg rfl
    have slope_f : Tendsto (fun z => f.eval z / z) (𝓝[≠] 0) (𝓝 b) := by
      have he : slope f.eval 0 = (fun z => f.eval z / z) := by funext z; simp [slope_def_field,h0]
      rw [← he]; exact hasDerivAt_iff_tendsto_slope.mp hf'
    have slope_g : Tendsto (fun z => g.eval z / z) (𝓝[≠] 0) (𝓝 d) := by
      have he : slope g.eval 0 = (fun z => g.eval z / z) := by funext z; simp [slope_def_field,h1]
      rw [← he]; exact hasDerivAt_iff_tendsto_slope.mp hg'
    constructor
    · refine ih.1.and (jh.1.and ?_)
      filter_upwards [slope_g.eventually_ne hd] with z hz
      exact fun h => hz (by simp [h])
    · apply (slope_f.div slope_g hd).congr'
      filter_upwards [self_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ)] with z hz
      exact div_div_div_cancel_right₀ hz _ _
  | exp hf ih => exact ⟨ih.1,Complex.continuous_exp.continuousAt.tendsto.comp ih.2⟩
  | log hf ha ih => exact ⟨ih.1.and (ih.2 (Complex.isOpen_slitPlane.mem_nhds ha)),
      (continuousAt_clog ha).tendsto.comp ih.2⟩

