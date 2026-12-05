import OMAStatements.S_mo_500240

namespace OMA.X_mo_500240

open OMA.S_mo_500240

theorem sq_eq (p q : ℝ × ℝ) : edist2 p q = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := rfl

end OMA.X_mo_500240

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500240.main) := by
  intro h
  have key := h ({(5, 0), (-3, 4), (-3, -4), (-49 / 10, 0)} : Finset (ℝ × ℝ)) ⟨(5, 0), by simp⟩
    (0, 0) 5 ⟨?_, ?_⟩
  · obtain ⟨p, hp, q, hq, hmax, hpc, hqc⟩ := key
    have hD := hmax (-49 / 10, 0) (by simp) (5, 0) (by simp)
    simp only [OMA.X_mo_500240.sq_eq] at hD hpc hqc
    have onC : ∀ x : ℝ × ℝ, x ∈ ({(5, 0), (-3, 4), (-3, -4), (-49 / 10, 0)} : Finset (ℝ × ℝ)) →
        Real.sqrt ((x.1 - 0) ^ 2 + (x.2 - 0) ^ 2) = 5 →
        x = (5, 0) ∨ x = (-3, 4) ∨ x = (-3, -4) := by
      intro x hx he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exfalso
        have : Real.sqrt ((-49 / 10 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 49 / 10 := by
          rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
        rw [this] at he; norm_num at he
    have hD' : Real.sqrt ((-49 / 10 - 5 : ℝ) ^ 2 + (0 - 0) ^ 2) ≤
        Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := hD
    rw [Real.sqrt_le_sqrt_iff (by positivity)] at hD'
    rcases onC p hp hpc with rfl | rfl | rfl <;> rcases onC q hq hqc with rfl | rfl | rfl <;>
      norm_num at hD'
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [OMA.X_mo_500240.sq_eq]
    rw [Real.sqrt_le_left (by norm_num)]
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro c r hc
    have h1 := hc (5, 0) (by simp)
    have h2 := hc (-3, 4) (by simp)
    have h3 := hc (-3, -4) (by simp)
    simp only [OMA.X_mo_500240.sq_eq, Real.sqrt_le_iff] at h1 h2 h3
    nlinarith [h1.1, h1.2, h2.2, h3.2, sq_nonneg c.1, sq_nonneg c.2]
