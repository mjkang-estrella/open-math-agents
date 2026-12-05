import OMAStatements.S_mo_467955

open Finset

namespace OMA.X_mo_467955

private lemma shrink {X : Type} [DecidableEq X] (F : Finset (Finset X))
    (h : ∀ Y : Finset X, ∃ S ∈ F, Y.card ≤ 100 * (S ∩ Y).card) (Y : Finset X) :
    ∃ T ⊆ F, T.card ≤ 100 ∧ 2 * (Y \ T.biUnion id).card ≤ Y.card := by
  classical
  have step (k : ℕ) : ∃ T ⊆ F, T.card ≤ k ∧
      (2 * (Y \ T.biUnion id).card ≤ Y.card ∨
      200 * (Y \ T.biUnion id).card + k * Y.card ≤ 200 * Y.card) := by
    induction k with
    | zero => exact ⟨∅, empty_subset _, by simp, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨T, hT, hc, ht⟩ := ih
      let R := Y \ T.biUnion id
      by_cases hhalf : 2 * R.card ≤ Y.card
      · exact ⟨T, hT, hc.trans (Nat.le_succ _), Or.inl hhalf⟩
      have hbudget := ht.resolve_left hhalf
      change 200 * R.card + k * Y.card ≤ 200 * Y.card at hbudget
      obtain ⟨S, hS, hcover⟩ := h R
      rw [inter_comm] at hcover
      have hr : Y \ (insert S T).biUnion id = R \ S := by
        ext x
        simp [biUnion_insert, R, and_comm, and_left_comm]
      have hp := card_sdiff_add_card_inter R S
      have hb : Y.card ≤ 200 * (R ∩ S).card := by omega
      refine ⟨insert S T, insert_subset hS hT, (card_insert_le _ _).trans (Nat.succ_le_succ hc), Or.inr ?_⟩
      rw [hr, Nat.add_mul, one_mul]
      omega
  obtain ⟨T, hT, hc, hbound⟩ := step 100
  exact ⟨T, hT, hc, by omega⟩

end OMA.X_mo_467955

open OMA.X_mo_467955

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  classical
  refine ⟨100, ?_⟩
  intro X _ _ F h
  have hcover (m : ℕ) (Y : Finset X) (hY : Y.card < 2 ^ m) :
      ∃ T ⊆ F, Y ⊆ T.biUnion id ∧ T.card ≤ 100 * m := by
    induction m generalizing Y with
    | zero =>
      have he : Y = ∅ := card_eq_zero.mp (by simpa using hY)
      subst Y
      exact ⟨∅, empty_subset _, empty_subset _, by simp⟩
    | succ m ih =>
      obtain ⟨T, hT, hc, hhalf⟩ := shrink F h Y
      let R := Y \ T.biUnion id
      have hR : R.card < 2 ^ m := by
        change 2 * R.card ≤ Y.card at hhalf
        rw [pow_succ] at hY
        omega
      obtain ⟨U, hU, hu, huc⟩ := ih R hR
      refine ⟨T ∪ U, union_subset hT hU, ?_, ?_⟩
      · intro x hx
        rw [union_biUnion, mem_union]
        by_cases ht : x ∈ T.biUnion id
        · exact Or.inl ht
        · exact Or.inr (hu (mem_sdiff.mpr ⟨hx, ht⟩))
      · have hh := card_union_le T U
        omega
  obtain ⟨T, hT, hTc, hTn⟩ := hcover (Nat.log 2 (Fintype.card X) + 1) univ
    (by simpa using Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (Fintype.card X))
  refine ⟨T, hT, ?_, hTn⟩
  intro x
  obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp (hTc (mem_univ x))
  exact ⟨S, hS, hxS⟩
