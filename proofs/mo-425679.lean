import OMAStatements.S_mo_425679
import Mathlib

open Set Filter OMA.S_mo_425679
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_425679.main := by
  intro h
  let f (ε : ℝ) := (p ε,q)
  have hpc : Continuous p := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [p] <;> fun_prop
  have hfc : Continuous f := hpc.prodMk continuous_const
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1/4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ∈ deletedTriangle := by
    filter_upwards [hpos,hsmall] with ε he hs
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i <;> simp [f,p] <;> linarith
    · simp [f,p,Fin.sum_univ_three]
      ring
    · intro i
      fin_cases i <;> norm_num [f,q]
    · rw [Fin.sum_univ_three]
      change (1:ℝ)/4 + 1/3 + 5/12 = 1
      norm_num
    · intro heq
      have heq' := congrFun heq (0 : Fin 3)
      norm_num [f,p,q] at heq'
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[deletedTriangle] (p 0,q)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f
      (hfc.continuousAt.continuousWithinAt) hmem
  have h1 : Tendsto (fun ε => beta (f ε) (1 : Fin 3)) (𝓝[>] (0 : ℝ)) (𝓝 (beta (p 0,q) 1)) :=
    (continuous_apply (1 : Fin 3)).continuousAt.tendsto.comp (h.tendsto.comp hlim)
  have hbase : beta (p 0,q) 1 = 0 := by
    norm_num [beta,p,q,Fin.sum_univ_three]
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1:ℝ)/3 ≤ beta (f ε) 1 := by
    filter_upwards [hpos] with ε he
    have h0 : (f ε).2 0 < (f ε).1 0 := by
      change (1:ℝ)/4 < 5/12
      norm_num
    have h1 : (f ε).2 1 < (f ε).1 1 := by
      change (1:ℝ)/3 < 1/3+ε
      linarith
    have h2 : ¬ (f ε).2 2 < (f ε).1 2 := by
      change ¬ (5:ℝ)/12 < 1/4-ε
      linarith
    unfold beta
    dsimp only
    rw [if_pos h1,Fin.sum_univ_three,if_pos h0,if_pos h1,if_neg h2,add_zero]
    change (1:ℝ)/3 ≤ (1/3+ε) / (5/12+(1/3+ε))
    apply (le_div_iff₀ (by linarith : (0:ℝ) < 5/12 + (1/3+ε))).mpr
    linarith
  have habs := ge_of_tendsto h1 hbound
  rw [hbase] at habs
  norm_num at habs
