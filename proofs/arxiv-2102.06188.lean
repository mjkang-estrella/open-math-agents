import OMAStatements.S_arxiv_2102_06188

open OMA.S_arxiv_2102_06188

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06188.main := by
  intro n b hb X hsame hcross hperm i j k hij hjk hx hy
  have hab := hb hij.le
  have hbc := hb hjk.le
  have swap_pres {v w : Fin n} (hvw : b v = b w) (x : Fin n) :
      b (Equiv.swap v w x) = b x := by
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · simpa [h₁] using hvw.symm
    · simpa [h₂] using hvw
    · rfl
  by_cases e₁ : b i = b j <;> by_cases e₂ : b j = b k
  · exact hsame (hij.trans hjk) (e₁.trans e₂)
  · have h := hperm (Equiv.swap i j) (swap_pres e₁) hjk hy e₂
    rwa [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (hij.trans hjk).ne' hjk.ne'] at h
  · have h := hperm (Equiv.swap j k) (swap_pres e₂) hij hx e₁
    rwa [Equiv.swap_apply_of_ne_of_ne hij.ne (hij.trans hjk).ne,Equiv.swap_apply_left] at h
  · exact (hcross hij hjk ⟨hx,e₁⟩ ⟨hy,e₂⟩).1
