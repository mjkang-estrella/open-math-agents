import OMAStatements.S_mo_449802

open OMA.S_mo_449802 in
theorem OMA.solution : type_of% @OMA.S_mo_449802.main := by
  intro G _ x
  constructor
  · intro hcomm
    constructor
    · rintro ⟨g, hg, _⟩ hx
      apply hg
      rw [mul_assoc, Subgroup.mem_center_iff.mp hx g, inv_mul_cancel_left]
    · intro hx
      have hn : ¬ ∀ g : G, g = x⁻¹ * g * x := by
        intro h
        apply hx
        refine Subgroup.mem_center_iff.mpr fun g => ?_
        calc
          g * x = x * (x⁻¹ * g * x) := by group
          _ = x * g := by rw [← h g]
      obtain ⟨g, hg⟩ := not_forall.mp hn
      refine ⟨g, hg, ?_⟩
      let z := x⁻¹ * g * x * g⁻¹
      have hz : g * z = z * g := Subgroup.mem_center_iff.mp (hcomm g) g
      have heq : x⁻¹ * g * x = z * g := by dsimp [z]; group
      show g * (x⁻¹ * g * x) = (x⁻¹ * g * x) * g
      rw [heq, ← mul_assoc, hz, mul_assoc]
  · rintro A hA hab ⟨a, ha⟩
    exact ⟨a, ha, hab a ⟨_, hA.conj_mem' a a.prop x⟩⟩
