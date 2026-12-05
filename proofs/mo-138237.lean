import OMAStatements.S_mo_138237

open Set

theorem OMA.solution : type_of% @OMA.S_mo_138237.main := by
  classical
  intro V E k
  constructor
  · rintro ⟨F, hf⟩
    choose I hI using hf
    refine ⟨F, fun i => {e | i ∈ I e.val e.property}, ?_⟩
    intro x e
    change x ∈ e.val ↔ _
    nth_rw 1 [hI e.val e.property]
    simp [and_comm]
  · rintro ⟨L, R, h⟩
    refine ⟨L, fun e he => ⟨{i | (⟨e, he⟩ : E) ∈ R i}, ?_⟩⟩
    ext x
    simpa [and_comm] using h x ⟨e, he⟩
