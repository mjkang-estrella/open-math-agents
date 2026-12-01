import OMAStatements.S_arxiv_2402_15311

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  classical
  intro V _ N a u v du dv ha hu hv hineq h0 t ht i
  let w (j : V) (x : ℝ) := u x j - v x j
  let S : Set ℝ := {x | 0 ≤ x ∧ ∀ j, 0 ≤ w j x}
  have hd (j : V) (x : ℝ) (hx : 0 ≤ x) :
      HasDerivWithinAt (w j) (du x j - dv x j) (Ici 0) x :=
    (hu x hx j).sub (hv x hx j)
  have hclosed : IsClosed S := by
    have heq : S = Ici 0 ∩ ⋂ j : V, {x ∈ Ici 0 | 0 ≤ w j x} := by
      ext x
      change (0 ≤ x ∧ ∀ j, 0 ≤ w j x) ↔ _
      simp only [mem_inter_iff, mem_Ici, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨h, hw⟩ ↦ ⟨h, fun j ↦ ⟨h, hw j⟩⟩,
        fun ⟨h, hw⟩ ↦ ⟨h, fun j ↦ (hw j).2⟩⟩
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun j ↦
      isClosed_Ici.isClosed_le continuousOn_const (fun x hx ↦ (hd j x hx).continuousWithinAt))
  have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, fun j ↦ sub_nonneg.2 (h0 j)⟩
  have hstep (x : ℝ) (hx : x ∈ S) : S ∈ 𝓝[>] x := by
    have hx0 := hx.1
    have hsub : Ioi x ⊆ Ici (0 : ℝ) := fun _ hy ↦ hx0.trans (le_of_lt hy)
    have hlocal (j : V) : ∀ᶠ y in 𝓝[>] x, 0 ≤ w j y := by
      by_cases hj : 0 < w j x
      · exact ((hd j x hx0).continuousWithinAt.mono hsub).eventually_const_le hj
      have hj0 := le_antisymm (le_of_not_gt hj) (hx.2 j)
      have hsum :
          (∑ l ∈ N j, a x j l * (u x l - u x j)) -
              (∑ l ∈ N j, a x j l * (v x l - v x j)) =
            ∑ l ∈ N j, a x j l * w l x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp [w] at hj0 ⊢
        linear_combination -(a x j l) * hj0
      have hs0 : 0 ≤ ∑ l ∈ N j, a x j l * w l x :=
        Finset.sum_nonneg (fun l hl ↦ mul_nonneg (ha x hx0 j l hl) (hx.2 l))
      have hdpos : 0 < du x j - dv x j := by
        linarith [hineq x hx0 j]
      have hder := (hd j x hx0).mono hsub
      have hlim : Tendsto (slope (w j) x) (𝓝[>] x) (𝓝 (du x j - dv x j)) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hder
      filter_upwards [hlim.eventually_const_lt hdpos, eventually_mem_nhdsWithin] with y hsy hy
      have hxy : x < y := hy
      exact (hj0 ▸ (slope_pos_iff_of_le hxy.le).1 hsy).le
    filter_upwards [eventually_all.2 hlocal, eventually_mem_nhdsWithin] with y hy hxy
    exact ⟨hsub hxy, hy⟩
  have hh := (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hS0
    (b := t) (fun x hx ↦ hstep x hx.1)
  exact sub_nonneg.1 ((hh (right_mem_Icc.2 ht)).2 i)
