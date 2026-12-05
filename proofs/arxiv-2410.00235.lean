import OMAStatements.S_arxiv_2410_00235

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_00235.main := by
  intro n V _ _ _ _ B hB _ x hx j
  have hj (v w : V) : B ((x^j) v) w = B v ((x^j) w) := by
    induction j generalizing v w with
    | zero => simp
    | succ j h =>
      calc
        B ((x^(j+1)) v) w = B ((x^j) (x v)) w := by rw [pow_succ, Module.End.mul_apply]
        _ = B (x v) ((x^j) w) := h _ _
        _ = B v (x ((x^j) w)) := hx _ _
        _ = B v ((x^(j+1)) w) := by rw [pow_succ', Module.End.mul_apply]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨y,rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    rw [← hj, LinearMap.mem_ker.mp hz, map_zero, LinearMap.zero_apply]
  · rw [LinearMap.BilinForm.finrank_orthogonal hB]
    have he := LinearMap.finrank_range_add_finrank_ker (x^j)
    omega
