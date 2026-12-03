import OMAStatements.S_arxiv_2610_02064

open InnerProductSpace TopologicalSpace
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  let e := toDual ℝ H
  have hs : IsSeparable (Submodule.span ℝ (Set.range b) : Set H) :=
    (Set.countable_range b).isSeparable.span
  have hc : closure (Submodule.span ℝ (Set.range b) : Set H) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe]
  have hU : IsSeparable (Set.univ : Set H) := hc ▸ hs.closure
  haveI : SeparableSpace (StrongDual ℝ H) := by
    apply isSeparable_univ_iff.mp
    have hi := hU.image e.continuous
    rwa [Set.image_univ, Set.range_eq_univ.mpr e.surjective] at hi
  constructor
  · apply Measurable.tsum
    intro i
    exact (measurable_pi_apply i).smul_const _
  · intro φ
    have hh := e.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (b.hasSum_repr (e.symm φ))
    have he (i : ℕ) : b.repr (e.symm φ) i = φ (b i) := by
      rw [b.repr_apply_apply, real_inner_comm]
      exact toDual_symm_apply
    simpa [he, e.apply_symm_apply] using hh.tsum_eq
