import OMAStatements.S_mo_86597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86597.main := by
  intro s f hc
  let Z := {x | x ∈ s ∧ f x = 0}
  have forbid (a b c : ℝ) (ha : a ∈ Z) (hb : b ∈ Z) (hh : c ∈ Z) (hab : a < b) (hbc : b < c) : False := by
    have hh' := hc.secant_strict_mono_aux1 ha.1 hh.1 hab hbc
    simpa [ha.2, hb.2, hh.2] using hh'
  change Z.encard ≤ 2
  by_cases h : ∃ a ∈ Z, ∃ b ∈ Z, a < b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    have hsub : Z ⊆ {a, b} := by
      intro x hx
      rcases lt_trichotomy x a with hxa | rfl | hax
      · exact (forbid x a b hx ha hb hxa hab).elim
      · simp
      rcases lt_trichotomy x b with hxb | rfl | hbx
      · exact (forbid a x b ha hx hb hax hxb).elim
      · simp
      · exact (forbid a b x ha hb hx hab hbx).elim
    exact (Set.encard_mono hsub).trans_eq (Set.encard_pair hab.ne)
  · refine (Set.encard_le_one_iff.mpr ?_).trans (by decide : (1 : ℕ∞) ≤ 2)
    intro a b ha hb
    rcases lt_trichotomy a b with hab | hab | hba
    · exact (h ⟨a, ha, b, hb, hab⟩).elim
    · exact hab
    · exact (h ⟨b, hb, a, ha, hba⟩).elim
