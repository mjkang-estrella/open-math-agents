import OMAStatements.S_mo_470992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470992.main := by
  let f : Fin 3 → Bool := fun i => decide (i ≠ 2)
  have hf : Function.Surjective f := by
    intro b; cases b
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  refine ⟨fun i => decide (i = 0), id, CompleteLatticeHom.setPreimage f, ?_, Function.surjective_id,
    Set.preimage_injective.mpr hf, ?_⟩
  · intro b; cases b
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · rintro ⟨k, hk, hkS⟩
    have hT := hkS {true}
    have h01 : (CompleteLatticeHom.setPreimage f) {true} = ({0} : Set (Fin 3)) ∪ {1} := by
      ext i; fin_cases i <;> simp [f, CompleteLatticeHom.setPreimage]
    rw [h01, show ({0} : Set (Fin 3)) ∪ {1} = {0} ⊔ {1} from rfl, map_sup] at hT
    have hI : k {0} ⊓ k {1} = ∅ := by
      rw [← map_inf, show ({0} : Set (Fin 3)) ⊓ {1} = ⊥ by ext i; fin_cases i <;> simp, map_bot]; rfl
    have hA : (k {0}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      have : k {0} = k ⊥ := by rw [h, map_bot]; rfl
      have := hk this
      exact absurd (this ▸ Set.mem_singleton (0 : Fin 3)) (by simp)
    have hB : (k {1}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      have : k {1} = k ⊥ := by rw [h, map_bot]; rfl
      have := hk this
      exact absurd (this ▸ Set.mem_singleton (1 : Fin 3)) (by simp)
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have ha' : a ∈ k {0} ⊔ k {1} := Or.inl ha
    have hb' : b ∈ k {0} ⊔ k {1} := Or.inr hb
    rw [hT] at ha' hb'
    simp only [Set.mem_preimage, Function.comp_apply, id, Set.mem_singleton_iff,
      decide_eq_true_eq] at ha' hb'
    subst ha' hb'
    have : (0 : Fin 3) ∈ k {0} ⊓ k {1} := ⟨ha, hb⟩
    rw [hI] at this
    exact this
