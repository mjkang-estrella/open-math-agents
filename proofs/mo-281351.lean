import OMAStatements.S_mo_281351

open CategoryTheory CategoryTheory.Limits OMA.S_mo_281351
theorem OMA.solution : type_of% @OMA.S_mo_281351.main := by
  classical
  intro C D _ _ F U _ adj B I q _
  let e : F.obj (U.obj B) ⟶ B := adj.counit.app B
  have he : adj.homEquiv _ B e = 𝟙 _ := by
    change (adj.homEquiv (U.obj B) B) (adj.counit.app B) = 𝟙 _
    rw [← adj.homEquiv_symm_id B,Equiv.apply_symm_apply]
  have square {X : D} (a : B ⟶ X) (b : F.obj I ⟶ X) :
      e ≫ a = F.map q ≫ b ↔ U.map a = q ≫ adj.homEquiv I X b := by
    rw [← (adj.homEquiv _ X).injective.eq_iff, adj.homEquiv_naturality_right,
      adj.homEquiv_naturality_left, he, Category.id_comp]
  have uniqueLeg {X : D} {a : B ⟶ X} {b b' : F.obj I ⟶ X}
      (h : e ≫ a = F.map q ≫ b) (h' : e ≫ a = F.map q ≫ b') : b = b' :=
    (adj.homEquiv I X).injective ((cancel_epi q).mp
      (((square a b).mp h).symm.trans ((square a b').mp h')))
  have make {X : D} (a : B ⟶ X) (b : I ⟶ U.obj X) (h : q ≫ b = U.map a) :
      e ≫ a = F.map q ≫ (adj.homEquiv I X).symm b := by
    apply (square ..).mpr
    simpa using h.symm
  constructor
  · rintro ⟨P,p,⟨k,hk⟩,hu⟩
    let d := (adj.homEquiv I P).symm k
    have hd : e ≫ p = F.map q ≫ d := make p k hk
    let c := PushoutCocone.mk p d hd
    apply HasColimit.mk
    refine ⟨c, PushoutCocone.isColimitAux' c ?_⟩
    intro s
    have hs : Admissible U q s.inl := ⟨_, ((square _ _).mp s.condition).symm⟩
    let f := Classical.choose (hu s.pt s.inl hs)
    obtain ⟨hf,huniq⟩ := Classical.choose_spec (hu s.pt s.inl hs)
    refine ⟨f,hf,?_,fun hm _ => huniq _ hm⟩
    change d ≫ f = s.inr
    apply uniqueLeg (a := s.inl) _ s.condition
    rw [← hf, ← Category.assoc, hd, Category.assoc]
  · intro hpush
    letI : HasPushout e (F.map q) := hpush
    let p := pushout.inl e (F.map q)
    let d := pushout.inr e (F.map q)
    have hp : e ≫ p = F.map q ≫ d := pushout.condition
    refine ⟨_,p,⟨_, ((square _ _).mp hp).symm⟩,?_⟩
    rintro X a ⟨k,hk⟩
    let b := (adj.homEquiv I X).symm k
    have hb : e ≫ a = F.map q ≫ b := make a k hk
    refine ⟨pushout.desc a b hb, pushout.inl_desc a b hb,?_⟩
    intro z hz
    apply pushout.hom_ext
    · exact hz.trans (pushout.inl_desc a b hb).symm
    · rw [pushout.inr_desc]
      apply uniqueLeg (a := a) _ hb
      change e ≫ a = F.map q ≫ d ≫ z
      rw [← hz, ← Category.assoc, hp, Category.assoc]
