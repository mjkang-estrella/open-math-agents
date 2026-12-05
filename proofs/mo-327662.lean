import OMAStatements.S_mo_327662

open Filter OMA.S_mo_327662
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_327662.main := by
  intro Ω _ μ _ p _ _ a b X P _ h
  let base (n : ℕ) : (P n).Tags := fun i => ⟨(P n).endpoint i.castSucc, ⟨le_rfl,(P n).increasing.monotone (Fin.castSucc_le_succ i)⟩⟩
  obtain ⟨I,hI⟩ := h base
  refine ⟨I,fun tags => ?_⟩
  obtain ⟨J,hJ⟩ := h tags
  let mix (n : ℕ) : (P n).Tags := if Even n then base n else tags n
  obtain ⟨K,hK⟩ := h mix
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hKI : K = I := by
    apply tendsto_nhds_unique (hK.comp he)
    simpa [Function.comp_def,mix,show ∀ n : ℕ, Even (2*n) from fun n => ⟨n,by omega⟩] using hI.comp he
  have hKJ : K = J := by
    apply tendsto_nhds_unique (hK.comp ho)
    have hh (n : ℕ) : ¬ Even (2*n+1) := by rw [Nat.even_iff]; omega
    simpa [Function.comp_def,mix,hh] using hJ.comp ho
  rwa [← hKJ,hKI] at hJ
