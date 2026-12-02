import OMAStatements.S_mo_472713

open Polynomial

namespace OMA.X_mo_472713

theorem cube {K : Type} [Field K] (a b : K) : (X ^ 2 + C a * X + C b : K[X]) ^ 3 =
    X ^ 6 + C (3 * a) * X ^ 5 + C (3 * a ^ 2 + 3 * b) * X ^ 4 + C (a ^ 3 + 6 * a * b) * X ^ 3 +
    C (3 * a ^ 2 * b + 3 * b ^ 2) * X ^ 2 + C (3 * a * b ^ 2) * X ^ 1 + C (b ^ 3) * X ^ 0 := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem cubeCoeffs {K : Type} [Field K] (a b : K) (p : K[X]) (N : ℕ) :
    (p - (X ^ 2 + C a * X + C b : K[X]) ^ 3).coeff N =
      p.coeff N - ((if N = 6 then 1 else 0) + (if N = 5 then 3 * a else 0) +
        (if N = 4 then 3 * a ^ 2 + 3 * b else 0) + (if N = 3 then a ^ 3 + 6 * a * b else 0) +
        (if N = 2 then 3 * a ^ 2 * b + 3 * b ^ 2 else 0) + (if N = 1 then 3 * a * b ^ 2 else 0) +
        (if N = 0 then b ^ 3 else 0)) := by
  rw [coeff_sub, cube]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow]

end OMA.X_mo_472713

open OMA.X_mo_472713 in
theorem OMA.solution : type_of% @OMA.S_mo_472713.main := by
  intro K _ _ p hp hdeg
  have h6 : p.coeff 6 = 1 := by
    have := hp.coeff_natDegree
    rwa [hdeg] at this
  have hbig : ∀ N, 6 < N → p.coeff N = 0 := fun N hN =>
    coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hN)
  have h3 : (3 : K) ≠ 0 := by norm_num
  set a : K := p.coeff 5 / 3 with ha
  set b : K := p.coeff 4 / 3 - a ^ 2 with hb
  refine ⟨X ^ 2 + C a * X + C b, ⟨?_, ?_, ?_⟩, ?_⟩
  · monicity!
  · compute_degree!
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [cubeCoeffs]
    have hN' : 3 < N := by exact_mod_cast hN
    rcases (show N = 4 ∨ N = 5 ∨ N = 6 ∨ 6 < N by omega) with rfl | rfl | rfl | h7
    · simp only [show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 3 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide,
        if_true, if_false]
      rw [hb]
      ring
    · simp only [show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 3 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 0 by decide,
        if_true, if_false]
      rw [ha]
      field_simp
      ring
    · simp only [show (6 : ℕ) ≠ 5 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 3 by decide,
        show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 0 by decide,
        if_true, if_false, h6]
      ring
    · rw [hbig N h7]
      simp only [show N ≠ 6 by omega, show N ≠ 5 by omega, show N ≠ 4 by omega,
        show N ≠ 3 by omega, show N ≠ 2 by omega, show N ≠ 1 by omega, show N ≠ 0 by omega,
        if_false]
      ring
  · rintro g ⟨hgm, hg2, hgd⟩
    have hg : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
      conv_lhs => rw [hgm.as_sum, hg2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, mul_one, pow_one]
      ring
    rw [hg] at hgd ⊢
    have h5 := (natDegree_le_iff_coeff_eq_zero.mp hgd) 5 (by norm_num)
    have h4 := (natDegree_le_iff_coeff_eq_zero.mp hgd) 4 (by norm_num)
    rw [cubeCoeffs] at h5 h4
    simp only [show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 3 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 0 by decide,
      if_true, if_false] at h5
    simp only [show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 3 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide,
      if_true, if_false] at h4
    have e1 : g.coeff 1 = a := by
      rw [ha]
      field_simp
      linear_combination -h5
    have e0 : g.coeff 0 = b := by
      rw [hb, ← e1]
      field_simp
      linear_combination -h4
    rw [e1, e0]
