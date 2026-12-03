import OMAStatements.S_arxiv_2105_04147
import Mathlib

open Set OMA.S_arxiv_2105_04147

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  classical
  intro ℓ F _
  suffices h : ∀ i, let (bb,ab,ba) := partialWeights ℓ F i
      Disjoint ab bb ∧ Disjoint ba bb ∧ (ab ⊆ ba ∨ ba ⊆ ab) by
    exact fun i _ => h i
  intro i
  induction i with
  | zero =>
    by_cases h0 : ℓ = 1 ∧ ((F 0).1 = .A ∨ (F 0).1 = .B ∨ (F 0).2 = .A ∨ (F 0).2 = .B) <;>
      by_cases h1 : (F 0).1 = .O <;> by_cases h2 : (F 0).2 = .O <;>
      simp [partialWeights,h0,h1,h2]
  | succ i ih =>
    have hstep : partialWeights ℓ F (i+1) = (let (bb,ab,ba) := partialWeights ℓ F i
      (addBit true (if sameClass (F i).1 (F i).2 then ab ∪ ba else bb),
        addBit false (if sameClass (F (i+1)).1 (F i).1 then ab else ba ∪ bb),
        addBit false (if sameClass (F (i+1)).2 (F i).2 then ba else ab ∪ bb))) := rfl
    rw [hstep]
    generalize partialWeights ℓ F i = P at ih ⊢
    obtain ⟨bb,ab,ba⟩ := P
    have hdisj (s t : Set (List Bool)) : Disjoint (addBit false s) (addBit true t) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨u,_,rfl⟩ ⟨v,_,h⟩
      cases h
    refine ⟨hdisj _ _,hdisj _ _,?_⟩
    rcases ih.2.2 with h | h <;>
      by_cases h1 : sameClass (F (i+1)).1 (F i).1 <;>
      by_cases h2 : sameClass (F (i+1)).2 (F i).2 <;>
      simp only [h1,h2,if_true,if_false]
    · exact Or.inl (image_mono h)
    · exact Or.inl (image_mono subset_union_left)
    · exact Or.inr (image_mono subset_union_left)
    · exact Or.inr (image_mono (union_subset_union h subset_rfl))
    · exact Or.inr (image_mono h)
    · exact Or.inl (image_mono subset_union_left)
    · exact Or.inr (image_mono subset_union_left)
    · exact Or.inl (image_mono (union_subset_union h subset_rfl))
