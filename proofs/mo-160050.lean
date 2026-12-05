import OMAStatements.S_mo_160050

open Finset OMA.S_mo_160050 in
theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  classical
  constructor
  · simp [Probe, Fintype.card_option]
  intro key
  have improves (i : Fin 91) (c : Fin 5) :
      score key (probe none) < score key (probe (some (i,c))) ↔ c.succ = key (question i) := by
    let j := question i
    let base (k : Fin 100) : ℕ := if (0 : Fin 6) = key k then 1 else 0
    let changed (k : Fin 100) : ℕ := if probe (some (i,c)) k = key k then 1 else 0
    have same : ∑ k ∈ univ.erase j, changed k = ∑ k ∈ univ.erase j, base k := by
      apply sum_congr rfl
      intro k hk
      have h := (mem_erase.mp hk).1
      simp [base, changed, probe, Function.update_of_ne h, j] at *
    change ∑ k, base k < ∑ k, changed k ↔ _
    rw [← add_sum_erase univ base (mem_univ j), ← add_sum_erase univ changed (mem_univ j), same]
    simp only [Nat.add_lt_add_iff_right]
    by_cases h : c.succ = key j
    · have h0 : (0 : Fin 6) ≠ key j := by rw [← h]; exact (Fin.succ_ne_zero _).symm
      simp [base,changed,probe,j,h,h0] at *
    · simp [base,changed,probe,j,h] at *
  have correct (i : Fin 91) : decode (fun p => score key (probe p)) (question i) = key (question i) := by
    unfold decode
    rw [dif_pos (show (question i).val < 91 from i.isLt)]
    dsimp only
    split
    · rename_i hn
      have hm := Finset.min'_mem _ hn
      exact (improves i _).mp ((Finset.mem_filter.mp hm).2)
    · rename_i hn
      by_contra h
      obtain ⟨c,hc⟩ := Fin.exists_succ_eq.mpr (Ne.symm h)
      exact hn ⟨c,mem_filter.mpr ⟨mem_univ _, (improves i c).mpr hc⟩⟩
  change 90 < ∑ j, (if decode (fun p => score key (probe p)) j = key j then (1:ℕ) else 0)
  rw [Finset.sum_boole]
  have hsub : univ.image question ⊆ univ.filter (fun j => decode (fun p => score key (probe p)) j = key j) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _, correct i⟩
  have inj : Function.Injective question := fun i j h => Fin.ext (congrArg (fun q : Fin 100 => q.val) h)
  have h := Finset.card_le_card hsub
  rw [card_image_of_injective _ inj] at h
  simp only [card_univ, Fintype.card_fin] at h
  exact h
