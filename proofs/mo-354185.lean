import OMAStatements.S_mo_354185
open OMA.S_mo_354185

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := by
  intro U V p z f x₀ hz hmin
  have hcz : fenchelConjugate p f z = ((-f x₀ : ℝ) : EReal) := by
    apply le_antisymm
    · apply iSup_le; intro x
      simp [hz]; exact hmin x
    · exact le_trans (by simp [hz]) (le_iSup (fun x : U => ((p x z-f x:ℝ):EReal)) x₀)
  apply le_antisymm
  · apply (iInf_le _ x₀).trans
    apply iSup_le
    intro w
    have h := le_iSup (fun x : U => ((p x w-f x:ℝ):EReal)) x₀
    change _ ≤ fenchelConjugate p f w at h
    calc
      _ ≤ (p x₀ w : EReal) - ((p x₀ w - f x₀:ℝ):EReal) := EReal.sub_le_sub le_rfl h
      _ = _ := by rw [← EReal.coe_sub]; congr 1; ring
  · apply le_iInf
    intro x
    apply le_trans _ (le_iSup (fun w : V => (p x w:EReal) - fenchelConjugate p f w) z)
    simp [hz,hcz]

