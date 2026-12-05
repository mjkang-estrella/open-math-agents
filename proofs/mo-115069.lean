import OMAStatements.S_mo_115069

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_115069.main := by
  classical
  intro α _ s k
  induction s with
  | zero =>
    intro F hF hcard
    have hex : F ⊆ {∅} := by
      intro A hA
      simpa using Finset.card_eq_zero.mp (hF A hA)
    have hle : F.card ≤ 1 := by simpa using Finset.card_le_card hex
    have hlt : 1 < F.card := by simpa using hcard
    exact ((not_lt_of_ge hle) hlt).elim
  | succ s ih =>
    intro F hF hcard
    let C : Finset (Finset (Finset α)) := F.powerset.filter fun T => (↑T : Set (Finset α)).Pairwise Disjoint
    have hC : C.Nonempty := ⟨∅, by simp [C]⟩
    obtain ⟨T, hTC, hmax⟩ := Finset.exists_max_image C Finset.card hC
    have hTF : T ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hTC).1
    have hpair : (↑T : Set (Finset α)).Pairwise Disjoint := (Finset.mem_filter.mp hTC).2
    by_cases hTk : k ≤ T.card
    · obtain ⟨T', hT'T, hT'⟩ := T.exists_subset_card_eq hTk
      exact ⟨T', hT'T.trans hTF, hT', ∅, fun A hA B hB hne =>
        Finset.disjoint_iff_inter_eq_empty.mp (hpair (hT'T hA) (hT'T hB) hne)⟩
    let U := T.biUnion id
    have hhit (A : Finset α) (hA : A ∈ F) : ∃ x ∈ A, x ∈ U := by
      by_contra! h
      have hdisj (B : Finset α) (hB : B ∈ T) : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hx hxB => h x hx (Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩)
      have hAT : A ∉ T := by
        intro hA'
        have hc := hF A hA
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        exact h x hx (Finset.mem_biUnion.mpr ⟨A, hA', hx⟩)
      have hnew : insert A T ∈ C := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hTF), ?_⟩
        intro B hB D hD hBD
        simp only [Finset.mem_coe, Finset.mem_insert] at hB hD
        rcases hB with rfl | hB <;> rcases hD with rfl | hD
        · exact (hBD rfl).elim
        · exact hdisj D hD
        · exact (hdisj B hB).symm
        · exact hpair hB hD hBD
      have hle := hmax (insert A T) hnew
      rw [Finset.card_insert_of_notMem hAT] at hle
      omega
    have hU : U.card ≤ T.card * (s + 1) := by
      change (T.biUnion id).card ≤ _
      exact Finset.card_biUnion_le.trans_eq (Finset.sum_const_nat fun A hA => hF A (hTF hA))
    let B := s.factorial * (k - 1) ^ s
    let F₀ (x : α) := F.filter (x ∈ ·)
    have hfind : ∃ x ∈ U, B < (F₀ x).card := by
      by_contra! h
      have hsub : F ⊆ U.biUnion F₀ := by
        intro A hA
        obtain ⟨x, hxA, hxU⟩ := hhit A hA
        exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
      have hb : F.card ≤ U.card * B := calc
        F.card ≤ (U.biUnion F₀).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ U, (F₀ x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ U, B := Finset.sum_le_sum h
        _ = U.card * B := Finset.sum_const_nat fun _ _ => rfl
      have hk : T.card ≤ k - 1 := by omega
      apply (Nat.not_le_of_lt hcard)
      calc
        F.card ≤ U.card * B := hb
        _ ≤ ((k - 1) * (s + 1)) * B :=
          Nat.mul_le_mul_right B (hU.trans (Nat.mul_le_mul_right _ hk))
        _ = (s + 1).factorial * (k - 1) ^ (s + 1) := by
          dsimp [B]
          rw [Nat.factorial_succ, pow_succ]
          ac_rfl
    obtain ⟨x, _, hx⟩ := hfind
    let G := (F₀ x).image (·.erase x)
    have han (A : Finset α) (hA : A ∈ G) : x ∉ A ∧ insert x A ∈ F := by
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      have h := Finset.mem_filter.mp hA'
      exact ⟨Finset.notMem_erase _ _, by simpa only [Finset.insert_erase h.2] using h.1⟩
    have hG : ∀ A ∈ G, A.card = s := by
      intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      have h := Finset.mem_filter.mp hA'
      rw [Finset.card_erase_of_mem h.2, hF A' h.1]
      omega
    have hGc : G.card = (F₀ x).card := by
      apply Finset.card_image_of_injOn
      intro A hA A' hA' heq
      have hxa := (Finset.mem_filter.mp (show A ∈ F₀ x from hA)).2
      have hxa' := (Finset.mem_filter.mp (show A' ∈ F₀ x from hA')).2
      simpa only [Finset.insert_erase hxa, Finset.insert_erase hxa'] using congrArg (insert x) heq
    obtain ⟨T', hT'G, hk', Y, hY⟩ := ih G hG (hGc.symm ▸ hx)
    refine ⟨T'.image (insert x), ?_, ?_, insert x Y, ?_⟩
    · intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      exact (han A' (hT'G hA')).2
    · rw [Finset.card_image_of_injOn, hk']
      intro A hA D hD hAD
      simpa only [Finset.erase_insert (han A (hT'G hA)).1,
        Finset.erase_insert (han D (hT'G hD)).1] using
        congrArg (fun E : Finset α => E.erase x) hAD
    · intro A hA D hD hAD
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hD
      have hne : A' ≠ D' := fun h => hAD (congrArg (insert x) h)
      have heq : insert x A' ∩ insert x D' = insert x (A' ∩ D') := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        tauto
      rw [heq, hY A' hA' D' hD' hne]
