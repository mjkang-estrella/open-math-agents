import OMAStatements.S_mo_337832
import Mathlib

open OMA.S_mo_337832

theorem OMA.solution : type_of% @OMA.S_mo_337832.main := by
  classical
  intro R _ S _ J a
  constructor
  · rintro ⟨b, hb⟩ k
    exact ⟨b, hb k⟩
  · intro hi
    letI := Fintype.ofFinite S
    have patch (s : Finset S) : ∃ b : R, ∀ k ∈ s, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert k t _ ih =>
        obtain ⟨b, hb⟩ := hi k
        obtain ⟨c, hc⟩ := ih
        refine ⟨b + c - b * a * c, ?_⟩
        have hL : a * (b + c - b * a * c) - 1 = -((a * b - 1) * (a * c - 1)) := by noncomm_ring
        have hR : (b + c - b * a * c) * a - 1 = -((b * a - 1) * (c * a - 1)) := by noncomm_ring
        intro j hj
        rw [hL, hR]
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact ⟨(J j).neg_mem ((J j).mul_mem_right _ _ hb.1),
            (J j).neg_mem ((J j).mul_mem_right _ _ hb.2)⟩
        · exact ⟨(J j).neg_mem ((J j).mul_mem_left _ _ (hc j h).1),
            (J j).neg_mem ((J j).mul_mem_left _ _ (hc j h).2)⟩
    obtain ⟨b, hb⟩ := patch Finset.univ
    exact ⟨b, fun k => hb k (Finset.mem_univ _)⟩
