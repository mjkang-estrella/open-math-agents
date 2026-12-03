import OMAStatements.S_arxiv_2610_41141
import Mathlib

open scoped NNReal InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141.main := by
  intro X H _ _ _ _ flow koopman acts t x
  refine ext_inner_right ℝ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, RKHS.kerFun_inner, RKHS.kerFun_inner, acts]
