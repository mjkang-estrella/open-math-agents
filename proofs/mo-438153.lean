import OMAStatements.S_mo_438153

open CategoryTheory CategoryTheory.Limits OMA.S_mo_438153

theorem OMA.solution : type_of% @OMA.S_mo_438153.main := by
  classical
  intro C _ _ X Y f
  constructor
  · rintro ⟨I,L,i,c,⟨hc⟩,e,d,hf⟩
    let legs (j : I) : L i ⟶ L j := if h : i = j then eqToHom (congrArg L h) else 0
    let s : L i ⟶ c.pt := hc.lift (Fan.mk (L i) legs)
    have hs : s ≫ c.π.app (Discrete.mk i) = 𝟙 (L i) := by
      have h := hc.fac (Fan.mk (L i) legs) (Discrete.mk i)
      change s ≫ c.π.app (Discrete.mk i) = legs i at h
      simpa [legs] using h
    apply IsSplitEpi.mk'
    refine ⟨d.inv ≫ s ≫ e.inv,?_⟩
    rw [← hf]
    simp [Category.assoc, reassoc_of% hs]
  · intro h
    letI := h
    let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have hs : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel f)
    let sp := ShortComplex.Splitting.ofExactOfSection S hs (section_ f) (IsSplitEpi.id f) (inferInstanceAs (Mono (kernel.ι f)))
    let e := sp.isoBinaryBiproduct
    let L := pairFunction (kernel f) Y
    let c : Fan L := (BinaryBiproduct.bicone (kernel f) Y).toCone
    refine ⟨WalkingPair,L,.right,c,⟨(BinaryBiproduct.isBilimit (kernel f) Y).isLimit⟩,
      e,Iso.refl Y,?_⟩
    change biprod.lift sp.r f ≫ biprod.snd ≫ 𝟙 Y = f
    simp
