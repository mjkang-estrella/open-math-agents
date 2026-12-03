import OMAStatements.S_mo_428193

open Representation OMA.S_mo_428193
open scoped MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_428193.main := by
  classical
  intro G V _ _ _ ρ
  let R := MonoidAlgebra ℂ G
  let e : Subrepresentation ρ ≃o Submodule R ρ.asModule := Subrepresentation.subrepresentationSubmoduleOrderIso
  let sub (N : Submodule R ρ.asModule) : Submodule ℂ V := (e.symm N).toSubmodule
  let rep (W : Submodule ℂ V) (h : IsInvariant ρ W) : Subrepresentation ρ :=
    ⟨W,fun g {v} hv => h g v hv⟩
  have hinv (N : Submodule R ρ.asModule) : IsInvariant ρ (sub N) :=
    fun g _ hx => (e.symm N).apply_mem_toSubmodule g hx
  let r := (Submodule.orderIsoMapComap ρ.asModuleEquiv.symm).symm
  have hsub (N : Submodule R ρ.asModule) : sub N = r (N.restrictScalars ℂ) := by
    ext x
    rfl
  have hsr (W : Submodule ℂ V) (h : IsInvariant ρ W) : sub (e (rep W h)) = W := by
    simp [sub,rep]
  have hinj : Function.Injective sub :=
    Subrepresentation.toSubmodule_injective.comp e.symm.injective
  have hle (N M : Submodule R ρ.asModule) : sub N ≤ sub M ↔ N ≤ M :=
    e.symm.le_iff_le
  have hbot : sub ⊥ = ⊥ := by rw [hsub,Submodule.restrictScalars_bot,r.map_bot]
  have htop : sub ⊤ = ⊤ := by rw [hsub,Submodule.restrictScalars_top,r.map_top]
  have hiSup {ι : Type} (N : ι → Submodule R ρ.asModule) :
      sub (⨆ i, N i) = ⨆ i, sub (N i) := by
    simp only [hsub,Submodule.restrictScalars_iSup,r.map_iSup]
  have hiSupP {p : Prop} (N : p → Submodule R ρ.asModule) :
      sub (⨆ i, N i) = ⨆ i, sub (N i) := by
    simp only [hsub,Submodule.restrictScalars_iSup,r.map_iSup]
  have hInf (N M : Submodule R ρ.asModule) : sub (N ⊓ M) = sub N ⊓ sub M := by
    simp only [hsub,Submodule.restrictScalars_inf,r.map_inf]
  have hAtom (N : Submodule R ρ.asModule) : IsIrreducibleSub ρ (sub N) ↔ IsAtom N := by
    rw [isAtom_iff_le_of_ge]
    constructor
    · rintro ⟨_,hn,h⟩
      refine ⟨fun hh => hn (hh ▸ hbot),fun M hM hMN => ?_⟩
      have hh := h (sub M) (hinv M) ((hle M N).mpr hMN)
      rcases hh with hh | hh
      · exact (hM (hinj (hh.trans hbot.symm))).elim
      · exact le_of_eq (hinj hh).symm
    · rintro ⟨hn,h⟩
      refine ⟨hinv N,fun he => hn (hinj (he.trans hbot.symm)),?_⟩
      intro W hW hw
      by_cases hb : W = ⊥
      · exact Or.inl hb
      · right
        let M := e (rep W hW)
        have hM : sub M = W := hsr W hW
        have hMb : M ≠ ⊥ := fun h => hb (hM.symm.trans (h ▸ hbot))
        have hMN : M ≤ N := (hle M N).mp (hM.symm ▸ hw)
        exact hM.symm.trans (congrArg sub (le_antisymm hMN (h M hMb hMN)))
  have hc : Def2 ρ ↔ IsSemisimpleRepresentation ρ := by
    constructor
    · intro h
      constructor
      intro U
      obtain ⟨W,hW,hc⟩ := h U.toSubmodule (fun g _ hw => U.apply_mem_toSubmodule g hw)
      refine ⟨rep W hW,?_⟩
      exact ⟨disjoint_iff_inf_le.mpr hc.1.eq_bot.le,
        codisjoint_iff_le_sup.mpr hc.2.eq_top.ge⟩
    · intro h U hU
      obtain ⟨W,hW⟩ := h.exists_isCompl (rep U hU)
      exact ⟨W.toSubmodule,fun g _ hw => W.apply_mem_toSubmodule g hw,
        ⟨disjoint_iff_inf_le.mpr hW.1.eq_bot.le,codisjoint_iff_le_sup.mpr hW.2.eq_top.ge⟩⟩
  rw [hc,Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  constructor
  · rintro ⟨ι,_,W,hW,hint⟩
    let N (i : ι) := e (rep (W i) (hW i).1)
    have hN (i : ι) : IsSimpleModule R (N i) :=
      isSimpleModule_iff_isAtom.mpr ((hAtom _).mp (by rw [hsr]; exact hW i))
    have hsup : (⨆ i, N i) = ⊤ := hinj (by rw [hiSup N,htop]; simpa only [N,hsr] using hint.submodule_iSup_eq_top)
    exact isSemisimpleModule_of_isSemisimpleModule_submodule' (fun i => by letI := hN i; infer_instance) hsup
  · intro h
    obtain ⟨S,hind,hsup,hsimp⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R ρ.asModule
    let N (i : S) : Submodule R ρ.asModule := i
    refine ⟨S,inferInstance,fun i => sub (N i),fun i => (hAtom _).mpr
      (isSimpleModule_iff_isAtom.mp (hsimp i i.property)),?_⟩
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro i
      have hi := (sSupIndep_iff S).mp hind i
      have hEq : sub (⨆ j, ⨆ _ : j ≠ i, N j) = ⨆ j, ⨆ _ : j ≠ i, sub (N j) := by
        rw [hiSup (fun j => ⨆ _ : j ≠ i, N j)]
        simp only [hiSupP]
      rw [← hEq]
      apply disjoint_iff_inf_le.mpr
      change sub (N i) ⊓ sub (⨆ j, ⨆ _ : j ≠ i, N j) ≤ ⊥
      rw [← hInf]
      have hh : N i ⊓ (⨆ j, ⨆ _ : j ≠ i, N j) = ⊥ := hi.eq_bot
      rw [hh,hbot]
    · rw [← hiSup N]
      change sub (⨆ i : S, (i : Submodule R ρ.asModule)) = ⊤
      rw [← sSup_eq_iSup' S,hsup,htop]
