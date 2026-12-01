import OMAStatements.S_mo_388887

namespace OMA.X_mo_388887

open OMA.S_mo_388887

theorem two_smul_F (a : F) : (2 : ℕ) • a = 0 := by
  revert a; decide

theorem realized_zero (f : F →+ F) (h : Realized f) : f = 0 := by
  obtain ⟨B, _, i, q, hi, hq, hker, hf⟩ := h
  have h4 : ∀ b : B, (4 : ℕ) • b = 0 := by
    intro b
    have h2 : q ((2 : ℕ) • b) = 0 := by rw [map_nsmul, two_smul_F]
    have hmem : (2 : ℕ) • b ∈ q.ker := h2
    rw [hker] at hmem
    obtain ⟨c, hc⟩ := hmem
    have : (4 : ℕ) • b = (2 : ℕ) • ((2 : ℕ) • b) := by
      rw [← mul_nsmul']
    rw [this, ← hc, ← map_nsmul, two_smul_F, map_zero]
  ext a
  obtain ⟨b, rfl⟩ := hq a
  apply hi
  rw [hf b, h4 b, AddMonoidHom.zero_apply, map_zero]

end OMA.X_mo_388887

open OMA.X_mo_388887 in
theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  refine ⟨realized_zero, fun h => ?_⟩
  have := realized_zero _ h
  have h1 := congrArg (fun g : OMA.S_mo_388887.F →+ OMA.S_mo_388887.F => g 1) this
  exact absurd h1 (by decide)
