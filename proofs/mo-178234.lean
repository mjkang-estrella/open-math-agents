import OMAStatements.S_mo_178234

namespace OMA.GraphPositions
open OMA.S_mo_178234 Ordinal

private def size : Graph → ℕ := Quotient.lift Sigma.fst (by
  rintro g h ⟨e⟩
  simpa using Fintype.card_congr e.toEquiv)

private theorem size_graph (g : Labeled) : size (graph g) = g.1 := rfl

private theorem edge_graph (g : Labeled) : HasEdge (graph g) ↔ ∃ i j, g.2.Adj i j := by
  constructor
  · rintro ⟨h,he,i,j,hij⟩
    obtain ⟨e⟩ : Nonempty (h.2 ≃g g.2) := Quotient.exact he
    exact ⟨e i,e j,e.map_adj_iff.mpr hij⟩
  · exact fun h => ⟨g,rfl,h⟩

private theorem minorFacts {G H : Graph} (h : Minor G H) :
    size G ≤ size H ∧ (HasEdge G → HasEdge H) := by
  classical
  obtain ⟨g,h,rfl,rfl,b,hn,hd,ha⟩ := h
  let f (i : Fin g.1) := (hn i).1.choose
  have hf : Function.Injective f := by
    intro i j he
    by_contra hn'
    exact Set.disjoint_left.mp (hd i j hn') (hn i).1.choose_spec (show f i ∈ b j by rw [he]; exact (hn j).1.choose_spec)
  constructor
  · simpa [size_graph] using Fintype.card_le_of_injective _ hf
  · rw [edge_graph,edge_graph]
    rintro ⟨i,j,he⟩
    obtain ⟨u,_,v,_,huv⟩ := ha i j he
    exact ⟨u,v,huv⟩

private theorem larger (r : Extension) (G : Graph) : ∃ H, r.rel G H := by
  induction G using Quotient.inductionOn with | _ g =>
  let h : Labeled := ⟨g.1+1,⊤⟩
  refine ⟨graph h,r.respects _ _ ⟨g,h,rfl,rfl,?_⟩ ?_⟩
  · refine ⟨fun i => {i.castSucc},fun i => ⟨⟨_,rfl⟩,?_⟩,?_,?_⟩
    · constructor
      · intro u v
        have : u = v := Subsingleton.elim _ _
        subst v; exact SimpleGraph.Reachable.refl _
    · intro i j hij
      simpa using hij
    · intro i j hij
      exact ⟨_,rfl,_,rfl,fun he => hij.ne (Fin.castSucc_injective _ he)⟩
  · intro he
    have := congrArg size he
    change g.1 = g.1+1 at this
    omega

private theorem smallFinite (m : ℕ) : {G : Graph | size G ≤ m}.Finite := by
  classical
  let f (g : Σ i : Fin (m+1), SimpleGraph (Fin i.val)) : Graph := graph ⟨g.1.val,g.2⟩
  apply (Set.finite_range f).subset
  intro G
  induction G using Quotient.inductionOn with | _ g =>
  intro hg
  change g.1 ≤ m at hg
  exact ⟨⟨⟨g.1,by omega⟩,g.2⟩,rfl⟩

private theorem skipOne (r : Extension) (d : Graph) :
    ∃ e : r.rel ↪r r.rel, ∀ G, e G ≠ d := by
  classical
  letI := r.well
  let pos := fun G => typein r.rel G
  let newpos (G : Graph) : Ordinal := if pos G < pos d then pos G else Order.succ (pos G)
  have upper (G : Graph) : newpos G < type r.rel := by
    dsimp only [newpos]; split
    · exact typein_lt_type _ _
    · obtain ⟨H,hH⟩ := larger r G
      exact (Order.succ_le_of_lt ((typein_lt_typein r.rel).mpr hH)).trans_lt (typein_lt_type _ H)
  let f (G : Graph) := enum r.rel ⟨newpos G,upper G⟩
  have hr {G H : Graph} (h : r.rel G H) : newpos G < newpos H := by
    have hh : pos G < pos H := (typein_lt_typein r.rel).mpr h
    dsimp only [newpos]
    split <;> split
    · exact hh
    · exact hh.trans_le (Order.le_succ _)
    · rename_i h₁ h₂; exact (h₁ (hh.trans h₂)).elim
    · exact (Order.succ_lt_succ_iff).mpr hh
  refine ⟨RelEmbedding.ofMonotone f (fun G H h => (enum_lt_enum).mpr (hr h)),?_⟩
  intro G he
  have he' : newpos G = pos d := by
    change f G = d at he
    simpa [f,pos] using congrArg (typein r.rel) he
  dsimp only [newpos] at he'
  split at he'
  · exact (ne_of_lt (by assumption)) he'
  · rename_i hn
    exact (ne_of_gt ((lt_of_le_of_lt (le_of_not_gt hn) (Order.lt_succ _)))) he'

private theorem skipFinite (r : Extension) (s : Finset Graph) :
    ∃ e : r.rel ↪r r.rel, ∀ G, e G ∉ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨RelEmbedding.refl _,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨e,he⟩ := ih
    by_cases h : ∃ x, e x = a
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨f,hf⟩ := skipOne r x
      refine ⟨f.trans e,fun G hm => ?_⟩
      rcases Finset.mem_insert.mp hm with hh | hh
      · exact hf G (e.injective hh)
      · exact he _ hh
    · refine ⟨e,fun G hm => ?_⟩
      rcases Finset.mem_insert.mp hm with hh | hh
      · exact h ⟨G,hh⟩
      · exact he _ hh

private noncomputable def priority (m : ℕ) (G : Graph) : ℕ := by
  classical exact if size G ≤ m then (if HasEdge G then 1 else 0) else 2

private theorem priorityMono (m : ℕ) {G H : Graph} (h : Minor G H) :
    priority m G ≤ priority m H := by
  obtain ⟨hs,he⟩ := minorFacts h
  unfold priority
  split_ifs <;> first | decide | omega | tauto

private noncomputable def reorder (r : Extension) (m : ℕ) : Extension := by
  classical
  letI := r.well
  let key (G : Graph) := (priority m G,G)
  let q := Prod.Lex (· < · : ℕ → ℕ → Prop) r.rel
  refine ⟨q.onFun key,Function.Injective.isWellOrder q (fun a b h => congrArg Prod.snd h),?_⟩
  intro G H h he
  change Prod.Lex _ _ (priority m G,G) (priority m H,H)
  rw [Prod.lex_def]
  rcases (priorityMono m h).lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h',r.respects _ _ h he⟩

private theorem length_ge (r : Extension) (m : ℕ) :
    length r ≤ length (reorder r m) := by
  classical
  letI := r.well
  letI := (reorder r m).well
  obtain ⟨f,hf⟩ := skipFinite r (smallFinite m).toFinset
  have hp (G : Graph) : priority m (f G) = 2 := by
    have hh := hf G
    simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hh
    simp [priority,hh]
  apply (RelEmbedding.ofMonotone (s := (reorder r m).rel) f ?_).ordinal_type_le
  intro G H h
  change Prod.Lex _ _ (priority m (f G),f G) (priority m (f H),f H)
  rw [hp,hp]
  exact Prod.Lex.right _ (f.map_rel_iff.mpr h)

end OMA.GraphPositions

open OMA.S_mo_178234 OMA.GraphPositions Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_178234.main := by
  classical
  intro r hr G he n
  let m := max n (size G)
  let t := reorder r m
  letI := t.well
  have hp : priority m G = 1 := by simp [m,priority,he]
  have lo : {H : Graph | t.rel H G}.Finite := by
    apply (smallFinite m).subset
    intro H h
    by_contra hn
    change ¬size H ≤ m at hn
    change Prod.Lex _ _ (priority m H,H) (priority m G,G) at h
    rw [hp] at h
    simp [Prod.lex_def,priority,hn] at h
  letI : Fintype {H : Graph // t.rel H G} := lo.fintype
  have hc : place t G = (Fintype.card {H : Graph // t.rel H G} : Ordinal) := by
    exact Ordinal.type_fintype (Subrel t.rel (t.rel · G))
  let emptyGraph (k : ℕ) := graph ⟨k,(⊥ : SimpleGraph (Fin k))⟩
  have de (k : ℕ) : ¬ HasEdge (emptyGraph k) := by
    rw [show emptyGraph k = graph ⟨k,⊥⟩ from rfl,edge_graph]
    simp
  have before (i : Fin n) : t.rel (emptyGraph i) G := by
    change Prod.Lex _ _ (priority m (emptyGraph i),_) (priority m G,_)
    apply Prod.Lex.left
    have hi : size (emptyGraph i) ≤ m := le_trans i.isLt.le (le_max_left ..)
    simp [priority,hi,de,hp,m,he]
  let inject (i : Fin n) : {H : Graph // t.rel H G} := ⟨_,before i⟩
  have hin : Function.Injective inject := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : {H : Graph // t.rel H G} => size z.val) hij)
  refine ⟨t,le_antisymm (hr t) (length_ge r m),?_,?_⟩
  · rw [hc]
    exact_mod_cast (by simpa using Fintype.card_le_of_injective _ hin :
      n ≤ Fintype.card {H : Graph // t.rel H G})
  · rw [hc]; exact Ordinal.natCast_lt_omega0 _

