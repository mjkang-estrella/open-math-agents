import OMAStatements.S_mo_492094

open Set Filter

namespace OMA.X_mo_492094

private theorem connectedColors {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] (A B : Set X) (C D : Set Y) (hCD : C ∪ D = univ)
    (ha : A.Nonempty) (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hb : (B ∩ closure A).Nonempty) (hC : Dense C) :
    IsConnected ((A ×ˢ C) ∪ (B ×ˢ D)) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb,hba⟩ := hb
  obtain ⟨c,hc⟩ := hC.nonempty
  refine ⟨⟨(a,c),Or.inl ⟨ha,hc⟩⟩,?_⟩
  let S := (A ×ˢ C) ∪ (B ×ˢ D)
  change IsPreconnected S
  intro U V hU hV hcov hSU hSV
  by_contra hn
  have hexcl {x : X × Y} (hx : x ∈ S) (hu : x ∈ U) (hv : x ∈ V) : False :=
    hn ⟨x,hx,hu,hv⟩
  have hprop {P Q : Set (X × Y)} (hP : IsOpen P) (hQ : IsOpen Q)
      (hcov' : S ⊆ P ∪ Q) (hd : ∀ x ∈ S, x ∈ P → x ∈ Q → False)
      {H : Set X} (hH : IsPreconnected H) (y : Y)
      (hsub : H ×ˢ {y} ⊆ S) (x x' : X) (hx : x ∈ H) (hx' : x' ∈ H)
      (hp : (x,y) ∈ P) : (x',y) ∈ P := by
    have hpre := hH.prod (isPreconnected_singleton (x := y))
    have ht : (H ×ˢ {y} ∩ Q).Nonempty → False := by
      intro hq
      obtain ⟨z,hz,hp',hq'⟩ := hpre P Q hP hQ (hsub.trans hcov')
        ⟨(x,y),⟨hx,mem_singleton y⟩,hp⟩ hq
      exact hd z (hsub hz) hp' hq'
    have hz : (x',y) ∈ H ×ˢ {y} := ⟨hx',mem_singleton y⟩
    rcases hcov' (hsub hz) with hp'|hq'
    · exact hp'
    · exact (ht ⟨_,hz,hq'⟩).elim
  let W (P : Set (X × Y)) : Set Y :=
    {y | ∃ T : Set Y, IsOpen T ∧ y ∈ T ∧ ∀ z ∈ T ∩ C, (a,z) ∈ P}
  have hopen (P : Set (X × Y)) : IsOpen (W P) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨T,hT,hy,hsub⟩
    exact mem_of_superset (hT.mem_nhds hy) (fun z hz => ⟨T,hT,hz,hsub⟩)
  have hattach {P Q : Set (X × Y)} (hP : IsOpen P) (hQ : IsOpen Q)
      (hcov' : S ⊆ P ∪ Q) (hd : ∀ x ∈ S, x ∈ P → x ∈ Q → False)
      {y : Y} (hp : (a,y) ∈ P ∨ (b,y) ∈ P) : y ∈ W P := by
    obtain ⟨x,hxa,hxp⟩ : ∃ x ∈ closure A, (x,y) ∈ P := by
      rcases hp with hp|hp
      · exact ⟨a,subset_closure ha,hp⟩
      · exact ⟨b,hba,hp⟩
    obtain ⟨R,T,hR,hT,hx,hy,hRT⟩ := isOpen_prod_iff.mp hP x y hxp
    obtain ⟨u,huR,huA⟩ := mem_closure_iff.mp hxa R hR hx
    refine ⟨T,hT,hy,fun z hz => ?_⟩
    exact hprop hP hQ hcov' hd hA z
      (fun p hp => Or.inl ⟨hp.1,(mem_singleton_iff.mp hp.2).symm ▸ hz.2⟩)
      u a huA ha (hRT ⟨huR,hz.1⟩)
  have hu {y : Y} (h : (a,y) ∈ U ∨ (b,y) ∈ U) : y ∈ W U :=
    hattach hU hV hcov (fun _ => hexcl) h
  have hv {y : Y} (h : (a,y) ∈ V ∨ (b,y) ∈ V) : y ∈ W V :=
    hattach hV hU (union_comm U V ▸ hcov) (fun _ h hv hu => hexcl h hu hv) h
  have hWcov : (univ : Set Y) ⊆ W U ∪ W V := by
    intro y _
    have hy : y ∈ C ∪ D := hCD ▸ mem_univ y
    rcases hy with hy|hy
    · rcases hcov (show (a,y) ∈ S from Or.inl ⟨ha,hy⟩) with h|h
      · exact Or.inl (hu (Or.inl h))
      · exact Or.inr (hv (Or.inl h))
    · rcases hcov (show (b,y) ∈ S from Or.inr ⟨hb,hy⟩) with h|h
      · exact Or.inl (hu (Or.inr h))
      · exact Or.inr (hv (Or.inr h))
  have hWdis : Disjoint (W U) (W V) := by
    rw [Set.disjoint_left]
    rintro y ⟨R,hR,hyR,hRU⟩ ⟨T,hT,hyT,hTV⟩
    obtain ⟨z,⟨hzR,hzT⟩,hzC⟩ := mem_closure_iff.mp (hC y) (R∩T) (hR.inter hT)
      ⟨hyR,hyT⟩
    exact hexcl (show (a,z) ∈ S from Or.inl ⟨ha,hzC⟩) (hRU z ⟨hzR,hzC⟩) (hTV z ⟨hzT,hzC⟩)
  have hproject {P Q : Set (X × Y)} (hP : IsOpen P) (hQ : IsOpen Q)
      (hcov' : S ⊆ P ∪ Q) (hd : ∀ x ∈ S, x ∈ P → x ∈ Q → False)
      (hSP : (S∩P).Nonempty) : (W P).Nonempty := by
    obtain ⟨⟨x,y⟩,hx,hp⟩ := hSP
    refine ⟨y,hattach hP hQ hcov' hd ?_⟩
    rcases hx with hx|hx
    · exact Or.inl (hprop hP hQ hcov' hd hA y
        (fun z hz => Or.inl ⟨hz.1,(mem_singleton_iff.mp hz.2).symm ▸ hx.2⟩) x a hx.1 ha hp)
    · exact Or.inr (hprop hP hQ hcov' hd hB y
        (fun z hz => Or.inr ⟨hz.1,(mem_singleton_iff.mp hz.2).symm ▸ hx.2⟩) x b hx.1 hb hp)
  have hPU := hproject hU hV hcov (fun _ => hexcl) hSU
  have hPV := hproject hV hU (union_comm U V ▸ hcov) (fun _ h hv hu => hexcl h hu hv) hSV
  rcases isPreconnected_univ.subset_or_subset (hopen U) (hopen V) hWdis hWcov with he|he
  · obtain ⟨y,hy⟩ := hPV
    exact Set.disjoint_left.mp hWdis (he (mem_univ y)) hy
  · obtain ⟨y,hy⟩ := hPU
    exact Set.disjoint_left.mp hWdis hy (he (mem_univ y))

end OMA.X_mo_492094

open OMA.X_mo_492094 in
theorem OMA.solution : type_of% @OMA.S_mo_492094.main := by
  intro X Y _ _ _ A B C D _ _ hCD _ hne hA hB hb hC hD
  exact ⟨connectedColors A B C D hCD hne hA hB hb hC,
    connectedColors A B D C (union_comm C D ▸ hCD) hne hA hB hb hD⟩
