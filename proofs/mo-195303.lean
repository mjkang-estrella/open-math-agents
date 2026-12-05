import OMAStatements.S_mo_195303

open Finset OMA.S_mo_195303

theorem OMA.solution : type_of% @OMA.S_mo_195303.main := by
  classical
  intro U J _ _ _ cover s
  have h (I : Finset J) :
      ((∑ x ∈ retained cover I, weight x) / ((retained cover I).card : ℝ) ≤ 1) ↔
        (∀ u : U, ∃ i ∈ I, u ∈ cover i) := by
    let B := univ.filter fun u : U => ∀ i ∈ I, u ∉ cover i
    have hret : retained cover I = insert none (B.image some) := by
      ext x
      cases x <;> simp [retained,B]
    have hn : none ∉ B.image some := by simp
    have hc : (retained cover I).card = B.card+1 := by
      rw [hret,card_insert_of_notMem hn,card_image_of_injective _ (Option.some_injective U)]
    have hs : (∑ x ∈ retained cover I, weight x) = 1+2*(B.card:ℝ) := by
      rw [hret,sum_insert hn]
      simp [weight,card_image_of_injective _ (Option.some_injective U),mul_comm]
    rw [hs,hc,Nat.cast_add,Nat.cast_one,div_le_iff₀ (by positivity)]
    constructor
    · intro hle u
      by_contra! hbad
      have hu : u ∈ B := mem_filter.mpr ⟨mem_univ _,hbad⟩
      have hp : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨u,hu⟩
      linarith
    · intro hcov
      have hB : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨i,hi,hui⟩ := hcov u
        exact (mem_filter.mp hu).2 i hi hui
      simp [hB]
  exact ⟨fun ⟨I,hn,hs,hh⟩ => ⟨I,hn,hs,(h I).mpr hh⟩,
    fun ⟨I,hn,hs,hh⟩ => ⟨I,hn,hs,(h I).mp hh⟩⟩
