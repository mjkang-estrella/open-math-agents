import OMAStatements.S_mo_438478

open OMA.S_mo_438478

namespace OMA.X_mo_438478

private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, cap =>
      if n = 0 then [[]]
      else (List.range (min n cap)).flatMap fun k =>
        (parts fuel (n - (k+1)) (k+1)).map ((k+1) :: ·)

private theorem length_le_sum (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hp x (by simp)
    have hxs := ih (fun t ht => hp t (by simp [ht]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem parts_complete (l : List ℕ) (fuel cap : ℕ) (hlen : l.length ≤ fuel)
    (hpair : l.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (hcap : ∀ x ∈ l, x ≤ cap) : l ∈ parts fuel l.sum cap := by
  induction fuel generalizing l cap with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, parts]
  | succ fuel ih =>
    cases l with
    | nil => simp [parts]
    | cons x xs =>
      have hx : 0 < x := hpos x (by simp)
      have hxc : x ≤ cap := hcap x (by simp)
      have hn : (x :: xs).sum ≠ 0 := by simp only [List.sum_cons]; omega
      obtain ⟨hupper,hpair'⟩ := List.pairwise_cons.mp hpair
      have ht := ih xs x (by simpa using hlen) hpair' (fun t ht => hpos t (by simp [ht])) hupper
      rw [parts, if_neg hn, List.mem_flatMap]
      refine ⟨x-1, List.mem_range.mpr (by simp only [List.sum_cons]; omega), ?_⟩
      rw [show x - 1 + 1 = x by omega, List.sum_cons, Nat.add_sub_cancel_left]
      exact List.mem_map.mpr ⟨xs, ht, rfl⟩

private theorem contained {n : ℕ} {l : List ℕ} (h : IsPartition n l) : l ∈ parts n n n := by
  obtain ⟨hpair, hpos, hsum⟩ := h
  have hcap (x : ℕ) (hx : x ∈ l) : x ≤ n := hsum ▸ List.le_sum_of_mem hx
  have hlen := length_le_sum l hpos
  rw [hsum] at hlen
  simpa only [hsum] using parts_complete l n n hlen hpair hpos hcap

end OMA.X_mo_438478

open OMA.X_mo_438478 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_438478.main := by
  have h12 : ∀ l ∈ parts 12 12 12,
      ((hookDim l = 3696 ↔ l = [6,3,1,1,1] ∨ l = [5,2,2,1,1,1]) ∧ hookDim l ≠ 7392) := by
    decide +kernel
  have h13 : ∀ l ∈ parts 13 13 13,
      ((hookDim l = 6864 ↔ l = [7,4,1,1] ∨ l = [4,2,2,2,1,1,1]) ∧ hookDim l ≠ 13728) := by
    decide +kernel
  have h15 : ∀ l ∈ parts 15 15 15,
      ((hookDim l = 32032 ↔ l = [8,5,2] ∨ l = [3,3,2,2,2,1,1,1]) ∧ hookDim l ≠ 64064) := by
    decide +kernel
  exact ⟨fun l h => h12 l (contained h), fun l h => h13 l (contained h), fun l h => h15 l (contained h)⟩
