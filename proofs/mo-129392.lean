import OMAStatements.S_mo_129392

open OMA.S_mo_129392 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_129392.main := by
  rintro α _ ⟨W,hW⟩
  let v : L2T := Lp.const 2 volume (1:ℂ)
  have hv : v ≠ 0 := by
    intro hz
    have hn := congrArg norm hz
    simpa [v,Lp.norm_const,Measure.real] using hn
  have fixed : V α v = v := by
    apply Subtype.ext
    rfl
  obtain ⟨x,hx⟩ := W.surjective v
  have he : U x = x := W.injective (by rw [hW,hx,fixed])
  have hp (n : ℤ) : x (n-1) = x n := congrArg (fun z : L2Z => z n) he
  have hc (n : ℤ) : x n = x 0 := by
    induction n using Int.inductionOn' (b := 0) with
    | zero => rfl
    | succ n _ ih => exact (by simpa using (hp (n+1)).symm : x (n+1) = x n).trans ih
    | pred n _ ih => exact (hp n).trans ih
  have hs := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp x)
  simp only [hc] at hs
  have h0 : x 0 = 0 := by simpa [summable_const_iff] using hs
  have hx0 : x = 0 := by ext n; simpa [hc,h0]
  exact hv (hx.symm.trans (by simp [hx0]))
