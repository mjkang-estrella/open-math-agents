import OMAStatements.S_arxiv_2109_09215

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  classical
  intro L _ _ ⟨a,b,c,hne⟩
  let d := a ⊓ (b ⊔ c)
  let e := (a ⊓ b) ⊔ (a ⊓ c)
  have hed : e ≤ d := sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
    (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  have hde : ¬ d ≤ e := fun h => hne (le_antisymm h hed)
  let S : Set L := {p | p ≤ d ∧ ¬p ≤ e}
  obtain ⟨p,hp,hmin⟩ := wellFounded_lt.has_min S ⟨d,le_rfl,hde⟩
  have hp' : p ≤ d ∧ ¬p ≤ e := hp
  have hle {x : L} (hx : x < p) : x ≤ e := by
    by_contra he
    exact hmin x ⟨hx.le.trans hp'.1,he⟩ hx
  have hir : SupIrred p := by
    refine ⟨?_,?_⟩
    · intro h
      exact hp'.2 ((h (inf_le_left : p ⊓ e ≤ p)).trans inf_le_right)
    · intro x y heq
      by_contra! h
      have hxp : x ≤ p := heq ▸ le_sup_left
      have hyp : y ≤ p := heq ▸ le_sup_right
      exact hp'.2 (heq ▸ sup_le (hle (lt_of_le_of_ne hxp h.1)) (hle (lt_of_le_of_ne hyp h.2)))
  refine ⟨p,hir,fun h => hp'.2 ?_⟩
  have hpa : p ≤ a := hp'.1.trans inf_le_left
  rcases h.2 (hp'.1.trans inf_le_right) with hpB | hpC
  · exact (le_inf hpa hpB).trans le_sup_left
  · exact (le_inf hpa hpC).trans le_sup_right
