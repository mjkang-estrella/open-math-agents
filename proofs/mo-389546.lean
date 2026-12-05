import OMAStatements.S_mo_389546

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G A B L S hA hB hLS hSind hdeg f g
  choose! a b hab using hdeg
  have hc : ∀ x y : Fin 3, ∃ c : Fin 3, c ≠ x ∧ c ≠ y := by decide
  choose c hc1 hc2 using hc
  let h0 : V → Fin 3 := fun v => if v ∈ L then f v else g v
  let h : V → Fin 3 := fun v => if v ∈ S then c (h0 (a v)) (h0 (b v)) else h0 v
  have hS : ∀ v w, G.Adj v w → v ∈ S → h v ≠ h w := by
    intro v w hvw hv
    have hw : w ∉ S := hSind hvw hv
    simp only [h, if_pos hv, if_neg hw]
    rcases hab v hv w hvw with rfl | rfl
    · exact hc1 _ _
    · exact hc2 _ _
  have hvalid : ∀ {v w : V}, G.Adj v w → h v ≠ h w := by
    intro v w hvw
    by_cases hv : v ∈ S
    · exact hS v w hvw hv
    by_cases hw : w ∈ S
    · exact fun e => hS w v hvw.symm hw e.symm
    have hL := hLS hvw hv hw
    simp only [h, if_neg hv, if_neg hw, h0]
    by_cases hvL : v ∈ L
    · have hwL : w ∈ L := hL.1 hvL
      simp only [if_pos hvL, if_pos hwL]
      exact f.valid hvw
    · have hwL : w ∉ L := fun hw' => hvL (hL.2 hw')
      simp only [if_neg hvL, if_neg hwL]
      exact g.valid hvw
  refine ⟨SimpleGraph.Coloring.mk h hvalid, ?_, ?_⟩
  · intro v hv
    have := hA hv
    show h v = f v
    simp only [h, h0, if_neg this.2, if_pos this.1]
  · intro v hv
    have := hB hv
    have h1 : v ∉ L := this.1
    show h v = g v
    simp only [h, h0, if_neg this.2, if_neg h1]
