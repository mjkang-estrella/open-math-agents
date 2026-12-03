import OMAStatements.S_arxiv_2208_12762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main := by
  open OMA.S_arxiv_2208_12762 in
  intro S _ F T s φ hT hF
  let ψ := φ.prodCongr φ
  let f := φ.mapSubgroup
  let g := ψ.mapSubgroup
  have hcl : f (Subgroup.closure {(s : S)}) = Subgroup.closure {φ s} := by
    change Subgroup.map φ.toMonoidHom _ = _
    rw [MonoidHom.map_closure,Set.image_singleton]
    rfl
  have hprod (P Q : Subgroup S) : g (P.prod Q) = (f P).prod (f Q) := by
    ext x
    change x ∈ Subgroup.map ψ.toMonoidHom (P.prod Q) ↔ x ∈ (f P).prod (f Q)
    rw [Subgroup.mem_map_equiv,Subgroup.mem_prod,Subgroup.mem_prod]
    change (φ.symm x.1 ∈ P ∧ φ.symm x.2 ∈ Q) ↔
      (x.1 ∈ P.map φ.toMonoidHom ∧ x.2 ∈ Q.map φ.toMonoidHom)
    rw [Subgroup.mem_map_equiv,Subgroup.mem_map_equiv]
  have hmem (E : Subgroup (S × S)) : (φ s,φ s) ∈ g E ↔ ((s : S),(s : S)) ∈ E := by
    change (φ s,φ s) ∈ E.map ψ.toMonoidHom ↔ _
    rw [Subgroup.mem_map_equiv]
    change (φ.symm (φ s),φ.symm (φ s)) ∈ E ↔ _
    simp
  have hsup (U : Subgroup S) : f (U ⊔ Subgroup.closure {(s : S)}) =
      f U ⊔ Subgroup.closure {φ s} := by rw [f.map_sup,hcl]
  have hsnd (E : Subgroup (S × S)) : (g E).map (MonoidHom.snd S S) =
      f (E.map (MonoidHom.snd S S)) := by
    change (E.map ψ.toMonoidHom).map _ = (E.map _).map φ.toMonoidHom
    rw [Subgroup.map_map,Subgroup.map_map]
    rfl
  constructor
  · intro P Q R
    unfold centralizerGraph
    rw [hF,← hsup,← hsup]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨E,hE,hEs,hR⟩
      obtain ⟨D,rfl⟩ := g.surjective E
      rw [hF] at hE
      rw [hmem] at hEs
      rw [← hprod,← g.map_inf] at hR
      exact ⟨D,hE,hEs,g.injective hR⟩
    · rintro ⟨E,hE,hEs,hR⟩
      refine ⟨g E,(hF _ _ _).mpr hE,(hmem _).mpr hEs,?_⟩
      rw [hR,g.map_inf,hprod]
  · intro R
    unfold weylStabilizerGraph
    have hR := hF T T R
    simp only [hT] at hR
    rw [hR,hsnd,hmem]
    have he : f (R.map (MonoidHom.snd S S)) = T ↔ R.map (MonoidHom.snd S S) = T := by
      conv_lhs => rhs; rw [← hT]
      exact f.injective.eq_iff
    rw [he]
