import OMAStatements.S_mo_280031

namespace OMA.X_mo_280031

theorem abs_le_sum {n : ℕ} (a : Fin n → ℤ) (j : Fin n) : |a j| ≤ ∑ k : Fin n, |a k| :=
  Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg (a k)) (Finset.mem_univ j)

end OMA.X_mo_280031

open OMA.X_mo_280031 in
theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  have hs : 0 ≤ ∑ k : Fin n, |a k| := Finset.sum_nonneg (fun k _ => abs_nonneg (a k))
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  by_cases hz : a i0 = 0 ∧ a i1 = 0
  · refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, ?_, ?_⟩
    · rw [Finset.sum_eq_single i0]
      · simp [hz.1]
      · intro b _ hb; simp [hb]
      · simp
    · intro i
      dsimp only
      split_ifs <;> simp <;> linarith
  · refine ⟨fun i => if i = i0 then a i1 else if i = i1 then -a i0 else 0, ?_, ?_, ?_⟩
    · by_cases h1 : a i1 = 0
      · refine ⟨i1, ?_⟩
        have : a i0 ≠ 0 := fun h => hz ⟨h, h1⟩
        simp [h01.symm, this]
      · exact ⟨i0, by simp [h1]⟩
    · rw [Fintype.sum_eq_add i0 i1 h01]
      · simp [h01.symm]; ring
      · intro i hi
        simp [hi.1, hi.2]
    · intro i
      have b0 := abs_le_sum a i0
      have b1 := abs_le_sum a i1
      dsimp only
      split_ifs
      · linarith
      · rw [abs_neg]; linarith
      · simp; linarith
