import OMAStatements.S_arxiv_2112_14803
import Mathlib

open OMA.S_arxiv_2112_14803

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_14803.main := by
  intro F _ _ _ k _
  have hplane : ∀ x ∈ line k, x 0 = 0 := by
    rintro _ ⟨a,b,rfl⟩
    rfl
  refine ⟨hplane,?_,?_,?_⟩
  · intro t
    constructor
    · intro ht
      have h : t^3 = 0 := hplane _ ht
      by_contra hne
      exact (pow_ne_zero 3 hne) h
    · rintro rfl
      exact ⟨1,0,by funext i; fin_cases i <;> simp⟩
  · intro h
    exact one_ne_zero (hplane _ h)
  · intro h
    have hx : (![0,1,k,0] : Fin 4 → F) ∈ line k := ⟨0,1,by simp⟩
    rw [h] at hx
    exact one_ne_zero hx.2
