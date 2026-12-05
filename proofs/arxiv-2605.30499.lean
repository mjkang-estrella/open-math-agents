import OMAStatements.S_arxiv_2605_30499

open ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β h
  have hi := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet h 1
  refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [pow_one, Real.log_exp, ← Real.exp_mul, mul_comm β]
  ring
