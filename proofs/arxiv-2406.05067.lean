import OMAStatements.S_arxiv_2406_05067

open OMA.S_arxiv_2406_05067
open scoped TensorProduct


theorem OMA.solution : type_of% @OMA.S_arxiv_2406_05067.main := by
  intro L _ _ e f T s r hs hr hₛ hᵣ
  letI : LieRing (UniversalEnvelopingAlgebra ℂ T) := LieRing.ofAssociativeRing
  rw [← LieHom.map_lie]
  have h : ⁅(⟨mode e f s,hₛ⟩ : T), (⟨mode e f r,hᵣ⟩ : T)⁆ = 0 := by
    apply Subtype.ext
    change ⁅mode e f s,mode e f r⁆ = 0
    simp [mode,hs.neg_one_pow,hr.neg_one_pow,LieAlgebra.ExtendScalars.bracket_tmul]
  rw [h,map_zero]
