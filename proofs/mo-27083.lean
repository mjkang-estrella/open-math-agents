import OMAStatements.S_mo_27083

open SimpleGraph
open scoped Sym2

theorem OMA.solution : type_of% @OMA.S_mo_27083.main := by
  classical
  intro V _ _ G v hG
  let Good (p : G.Walk v v) := ∀ e : Sym2 V, p.edges.count e = 0 ∨ p.edges.count e = 2
  let S : Set ℕ := {k | ∃ p : G.Walk v v, Good p ∧ p.edges.toFinset.card = k}
  have hf : S.Finite := by
    apply (Set.finite_Iic G.edgeFinset.card).subset
    rintro k ⟨p,_,rfl⟩
    apply Finset.card_le_card
    intro e he
    exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hn : 0 ∈ S := ⟨.nil,fun _ => Or.inl rfl,rfl⟩
  obtain ⟨k,⟨p,hp,hpk⟩,hmax⟩ := S.exists_max_image id hf ⟨0,hn⟩
  have find {a b : V} (w : G.Walk a b) (ha : a ∈ p.support) :
      b ∈ p.support ∨ ∃ x y, G.Adj x y ∧ x ∈ p.support ∧ s(x,y) ∉ p.edges := by
    induction w with
    | nil => exact Or.inl ha
    | @cons a c b h w ih =>
      by_cases hh : s(a,c) ∈ p.edges
      · exact ih (Walk.mem_support_iff_exists_mem_edges.mpr
          (Or.inr ⟨_,hh,Sym2.mem_mk_right a c⟩))
      · exact Or.inr ⟨a,c,h,ha,hh⟩
  refine ⟨p,?_⟩
  intro e he
  rcases hp e with hzero|hdone
  · exfalso
    have hne := List.not_mem_of_count_eq_zero hzero
    have hnew : ∃ x y, G.Adj x y ∧ x ∈ p.support ∧ s(x,y) ∉ p.edges := by
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨w⟩ := hG.preconnected v a
        rcases find w p.start_mem_support with ha|h
        · exact ⟨a,b,(SimpleGraph.mem_edgeSet (G := G)).mp he,ha,hne⟩
        · exact h
    obtain ⟨a,b,hab,ha,hn⟩ := hnew
    let t : G.Walk a a := .cons hab (.cons hab.symm .nil)
    let q := (p.takeUntil a ha).append (t.append (p.dropUntil a ha))
    have ht : t.edges = [s(a,b),s(a,b)] := by
      change [s(a,b),s(b,a)] = _
      rw [← Sym2.eq_swap (a := a) (b := b)]
    have hcount (e : Sym2 V) : q.edges.count e = p.edges.count e+(if e = s(a,b) then 2 else 0) := by
      have hs := congrArg (fun r : G.Walk v v => r.edges.count e) (p.take_spec ha)
      simp only [Walk.edges_append,List.count_append] at hs
      dsimp [q]
      simp only [Walk.edges_append,List.count_append,ht]
      by_cases h : e = s(a,b)
      · subst e
        simp only [List.count_cons_self,List.count_nil,if_true]
        omega
      · have h' := Ne.symm h
        simp [h,h'] <;> omega
    have hg : Good q := by
      intro e
      rw [hcount]
      by_cases h : e = s(a,b)
      · subst e
        simp [List.count_eq_zero_of_not_mem hn]
      · simpa [h] using hp e
    have hq : q.edges.toFinset = insert s(a,b) p.edges.toFinset := by
      ext e
      simp only [Finset.mem_insert,List.mem_toFinset,← List.count_pos_iff,hcount]
      by_cases h : e = s(a,b) <;> simp [h] <;> omega
    have H : q.edges.toFinset.card ≤ k := hmax _ ⟨q,hg,rfl⟩
    rw [hq,Finset.card_insert_of_notMem (by simpa using hn),hpk] at H
    omega
  · exact hdone
