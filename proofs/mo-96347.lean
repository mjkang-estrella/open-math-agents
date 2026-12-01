import OMAStatements.S_mo_96347

open OMA.S_mo_96347

namespace OMA.X_mo_96347

theorem entropy_append (xs ys : List ℝ) :
    entropy (xs ++ ys) = entropy xs + entropy ys := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy, ih, add_assoc]

theorem entropy_scale (r : ℝ) (hr : 0 < r) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 < x) :
    entropy (xs.map (r * ·)) = r * entropy xs - r * Real.log r * xs.sum := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih =>
    have hx : 0 < x := hxs x (List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, entropy,
      ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), Real.log_mul hr.ne' hx.ne']
    ring

theorem weights_pos (p : ℝ) (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    ∀ x ∈ weights p n, 0 < x := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    intro x hx
    rw [weights, List.mem_append] at hx
    rcases hx with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact mul_pos (sub_pos.mpr hp') (ih y hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact mul_pos hp (ih y hy)

end OMA.X_mo_96347

open OMA.X_mo_96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
    have hpos := weights_pos p hp hp' n
    constructor
    · simp only [weights, List.sum_append]
      rw [show ((weights p n).map ((1 - p) * ·)).sum = (1 - p) * (weights p n).sum by
            simpa only [List.map_id_fun, id_eq] using
              (List.sum_map_mul_left (l := weights p n) (r := 1 - p) (f := id)),
          show ((weights p n).map (p * ·)).sum = p * (weights p n).sum by
            simpa only [List.map_id_fun, id_eq] using
              (List.sum_map_mul_left (l := weights p n) (r := p) (f := id)),
          ih.1]
      ring
    · rw [weights, entropy_append, entropy_scale _ (sub_pos.mpr hp') _ hpos,
          entropy_scale _ hp _ hpos, ih.1, ih.2, Nat.cast_succ]
      ring
