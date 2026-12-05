import OMAStatements.S_mo_448862
import Mathlib

open OMA.S_mo_448862

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ ev hev e N hN hpos
  set c := N (e 1) with hc
  have hNm : ∀ m, N m = ‖ev (e.symm m)‖ * c := by
    intro m
    have : m = e.symm m • e 1 := by rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
    conv_lhs => rw [this]
    rw [hN]
  have hev_alg : ∀ z : ℂ, ev (algebraMap ℂ A z) = z := fun z => ev.commutes z
  refine ⟨⟨fun z => ‖z‖ * c, ⟨⟨by fun_prop, fun z => by positivity, fun z => ?_, fun a z => ?_,
    fun z w => ?_⟩, fun m => (hNm m).symm⟩, fun F ⟨_, hF⟩ => ?_⟩, fun m => ?_⟩
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact norm_eq_zero.mp h
      · exact absurd h hpos.ne'
    · rintro rfl; simp
  · simp only [norm_mul]; ring
  · have := norm_add_le z w
    nlinarith
  · funext z
    have := hF (e (algebraMap ℂ A z))
    rw [e.symm_apply_apply, hev_alg, hNm, e.symm_apply_apply, hev_alg] at this
    exact this
  · rw [hNm]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact norm_eq_zero.mp h
      · exact absurd h hpos.ne'
    · intro h; rw [h]; simp
