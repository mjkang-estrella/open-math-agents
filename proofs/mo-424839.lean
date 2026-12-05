import OMAStatements.S_mo_424839

namespace OMA.X_mo_424839

theorem key {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (v : Valuation K Γ) :
    (∀ x, v (frobeniusEquiv K p x) = v x) ↔ ∀ x ≠ 0, v x = 1 := by
  constructor
  · intro h x hx
    have h1 := h x
    rw [frobeniusEquiv_apply, frobenius_def, map_pow] at h1
    have hv : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h2 : v x ^ (p - 1) = 1 := by
      have : v x ^ (p - 1) * v x = 1 * v x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, h1]
      exact mul_right_cancel₀ hv this
    rcases lt_trichotomy (v x) 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ zero_le' hlt (by omega : p - 1 ≠ 0)
      rw [h2] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt (by omega : p - 1 ≠ 0)
      rw [h2] at this
      exact lt_irrefl _ this
  · intro h x
    by_cases hx : x = 0
    · subst hx
      simp
    · rw [frobeniusEquiv_apply, frobenius_def, map_pow, h x hx, one_pow]

end OMA.X_mo_424839

theorem OMA.solution : type_of% @OMA.S_mo_424839.main := by
  refine ⟨fun {K Γ} _ _ p _ _ _ v => OMA.X_mo_424839.key p v, ?_⟩
  intro h
  obtain ⟨Γ, _, v, ⟨x, hx0, hx1⟩, hinv⟩ :=
    h (PerfectClosure (RatFunc (ZMod 2)) 2) (frobeniusEquiv _ 2)
  exact hx1 ((OMA.X_mo_424839.key 2 v).mp hinv x hx0)
