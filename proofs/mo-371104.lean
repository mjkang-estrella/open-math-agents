import OMAStatements.S_mo_371104

open Set

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F _
  let f : WeakSpace ℝ X → EReal := fun x => F ((toWeakSpace ℝ X).symm x)
  let g (x : WeakSpace ℝ X) := sSup {a : EReal | x ∉ closure {y | f y ≤ a}}
  change IsGreatest {h | LowerSemicontinuous h ∧ h ≤ f} g
  constructor
  · refine ⟨?_,?_⟩
    · apply lowerSemicontinuous_iff_isOpen_preimage.mpr
      intro a
      have he : g ⁻¹' Ioi a = ⋃ b ∈ Ioi a, (closure {x | f x ≤ b})ᶜ := by
        ext x
        simp only [mem_preimage,mem_Ioi,g,lt_sSup_iff,mem_ofPred_eq,mem_iUnion,mem_compl_iff]
        exact exists_congr fun b => ⟨fun ⟨h,hlt⟩ => ⟨hlt,h⟩,fun ⟨hlt,h⟩ => ⟨h,hlt⟩⟩
      rw [he]
      exact isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isClosed_closure.isOpen_compl))
    · intro x
      apply sSup_le
      intro a ha
      exact le_of_lt (lt_of_not_ge (fun h => ha (subset_closure h)))
  · intro h hh x
    apply le_of_forall_lt
    intro a ha
    obtain ⟨b,hab,hbx⟩ := exists_between ha
    have hclosed : IsClosed {y | h y ≤ b} := by
      have hopen := hh.1.isOpen_preimage b
      have he : {y | h y ≤ b} = (h ⁻¹' Ioi b)ᶜ := by ext y; simp
      rw [he]
      exact hopen.isClosed_compl
    have hs : closure {y | f y ≤ b} ⊆ {y | h y ≤ b} :=
      closure_minimal (fun y hy => (hh.2 y).trans hy) hclosed
    have hb : b ∈ {a : EReal | x ∉ closure {y | f y ≤ a}} := fun hx => hbx.not_ge (hs hx)
    exact hab.trans_le (le_sSup hb)
