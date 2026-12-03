import OMAStatements.S_mo_410630

namespace OMA.X_mo_410630
open OMA.S_mo_410630

/-- Model 1: `ℤ` with grades 0 and 1 the identity and grade 2 minus the identity. -/
def g1 : ℕ → ℤ →+ ℤ := fun r =>
  if r = 0 then AddMonoidHom.id ℤ else if r = 1 then AddMonoidHom.id ℤ
  else if r = 2 then -AddMonoidHom.id ℤ else 0

theorem g1_0 (A : ℤ) : g1 0 A = A := by simp [g1]
theorem g1_1 (A : ℤ) : g1 1 A = A := by simp [g1]
theorem g1_2 (A : ℤ) : g1 2 A = -A := by simp [g1]
theorem g1_big (r : ℕ) (hr : 3 ≤ r) (A : ℤ) : g1 r A = 0 := by
  simp [g1, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]

theorem g1_sum (A : ℤ) (k : ℕ) : ∑ r ∈ Finset.range (k + 3), g1 r A = A := by
  induction k with
  | zero => simp [Finset.sum_range_succ, g1_0, g1_1, g1_2]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by ring, Finset.sum_range_succ, ih, g1_big _ (by omega)]
    simp

theorem A6_g1 : A6 ℤ g1 := by
  refine ⟨fun A => ⟨3, fun r hr => g1_big r hr A⟩, fun A N hN => ?_, fun lam _ A r => ?_⟩
  · by_cases hA : A = 0
    · subst hA; simp
    · have h3 : 3 ≤ N := by
        by_contra h
        interval_cases N
        · exact hA (by simpa [g1_0] using hN 0 (le_refl _))
        · exact hA (by simpa [g1_1] using hN 1 (le_refl _))
        · exact hA (by simpa [g1_2] using hN 2 (le_refl _))
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
      exact (g1_sum A k).symm
  · refine ⟨?_, mul_comm _ _⟩
    by_cases h0 : r = 0
    · subst h0; simp [g1_0]
    by_cases h1 : r = 1
    · subst h1; simp [g1_1]
    by_cases h2 : r = 2
    · subst h2; simp [g1_2]
    rw [g1_big r (by omega), g1_big r (by omega), mul_zero]

theorem not_unique_g1 : ¬ Unique ℤ g1 := by
  intro h
  have := h 1 2 (fun r => if r = 1 then 1 else 0) (by
    intro r
    by_cases hr : r = 1
    · subst hr; exact ⟨1, by simp [g1_1]⟩
    · exact ⟨0, by simp [hr]⟩) (by simp [Finset.sum_range_succ]) 0 (by norm_num)
  simp [g1_0] at this

/-- Model 2: `ℤ × ℤ` with grade 0 the first factor and grade 1 the second. -/
def g2 : ℕ → ℤ × ℤ →+ ℤ × ℤ := fun r =>
  if r = 0 then (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)
  else if r = 1 then (AddMonoidHom.inr ℤ ℤ).comp (AddMonoidHom.snd ℤ ℤ) else 0

theorem g2_0 (A : ℤ × ℤ) : g2 0 A = (A.1, 0) := by simp [g2]
theorem g2_1 (A : ℤ × ℤ) : g2 1 A = (0, A.2) := by simp [g2]
theorem g2_big (r : ℕ) (hr : 2 ≤ r) (A : ℤ × ℤ) : g2 r A = 0 := by
  simp [g2, show r ≠ 0 by omega, show r ≠ 1 by omega]

theorem g2_sum (A : ℤ × ℤ) (k : ℕ) : ∑ r ∈ Finset.range (k + 2), g2 r A = A := by
  induction k with
  | zero => simp [Finset.sum_range_succ, g2_0, g2_1]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, ih, g2_big _ (by omega)]
    simp

theorem g2_g2 (r s : ℕ) (x : ℤ × ℤ) : g2 r (g2 s x) = if r = s then g2 s x else 0 := by
  rcases Nat.lt_or_ge r 2 with hr | hr <;> rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases r <;> interval_cases s <;> simp [g2_0, g2_1]
  · rw [g2_big s hs, map_zero]; simp
  · rw [g2_big r hr, if_neg (by omega)]
  · rw [g2_big s hs, map_zero]; simp

theorem A6_g2 : A6 (ℤ × ℤ) g2 := by
  refine ⟨fun A => ⟨2, fun r hr => g2_big r hr A⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · rcases Nat.lt_or_ge N 2 with h | h
    · interval_cases N
      · have a := hN 0 (le_refl _); have b := hN 1 (by norm_num)
        rw [g2_0] at a; rw [g2_1] at b
        simp only [Prod.mk_eq_zero] at a b
        simp [Prod.ext_iff, a.1, b.2]
      · have b := hN 1 (le_refl _)
        rw [g2_1] at b
        simp only [Prod.mk_eq_zero] at b
        simp [g2_0, Prod.ext_iff, b.2]
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
      exact (g2_sum A k).symm
  · have hl2 : lam.2 = 0 := by
      rw [g2_0] at hlam; exact (congrArg Prod.snd hlam).symm
    refine ⟨?_, mul_comm _ _⟩
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r
      · simp [g2_0, Prod.ext_iff, hl2]
      · simp [g2_1, Prod.ext_iff, hl2]
    · rw [g2_big r hr, g2_big r hr, mul_zero]

theorem unique_g2 : Unique (ℤ × ℤ) g2 := by
  intro A N B hB hA r hr
  have hgr : g2 r A = ∑ s ∈ Finset.range N, g2 r (B s) := by rw [hA, map_sum]
  have hBs : ∀ s, g2 r (B s) = if r = s then B s else 0 := by
    intro s; obtain ⟨x, hx⟩ := hB s; rw [← hx, g2_g2]
  rw [hgr, Finset.sum_congr rfl (fun s _ => hBs s), Finset.sum_ite_eq]
  simp [Finset.mem_range.mpr hr]

end OMA.X_mo_410630

open OMA.S_mo_410630 OMA.X_mo_410630

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  rintro (h | h | h)
  · exact not_unique_g1 (h ℤ g1 A6_g1)
  · obtain ⟨x, hx⟩ := h (ℤ × ℤ) g2 A6_g2 unique_g2
    rw [g2_0] at hx
    have := congrArg Prod.snd hx
    simp at this
  · have := h (ℤ × ℤ) g2 A6_g2 unique_g2 1 (by norm_num) (0, 1) ⟨(0, 1), by simp [g2_1]⟩
      (fun A s => by
        refine ⟨?_, mul_comm _ _⟩
        rcases Nat.lt_or_ge s 2 with hs | hs
        · interval_cases s
          · simp [g2_0, Prod.ext_iff]
          · simp [g2_1, Prod.ext_iff]
        · rw [g2_big s hs, g2_big s hs, mul_zero])
    simp [Prod.ext_iff] at this
