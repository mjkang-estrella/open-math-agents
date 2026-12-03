import OMAStatements.S_arxiv_2201_00410

open Polynomial Polynomial.Chebyshev Real Set

namespace OMA.X_arxiv_2201_00410

private theorem factor (m k : ℤ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (U ℝ (m*k-1)).eval x = (U ℝ (m-1)).eval ((T ℝ k).eval x) * (U ℝ (k-1)).eval x := by
  let S : Set ℝ := {t | (U ℝ (m*k-1)).eval t =
    (U ℝ (m-1)).eval ((T ℝ k).eval t) * (U ℝ (k-1)).eval t}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : Ioo (-1:ℝ) 1 ⊆ S := by
    intro t ht
    change (U ℝ (m*k-1)).eval t = _
    let θ := arccos t
    have hcos : cos θ = t := cos_arccos ht.1.le ht.2.le
    have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (arccos_pos.mpr ht.2) (arccos_lt_pi.mpr ht.1)).ne'
    rw [← hcos,T_real_cos]
    apply mul_right_cancel₀ hs
    rw [U_real_cos,mul_assoc,U_real_cos]
    rw [show ((k-1:ℤ):ℝ)+1 = (k:ℝ) by push_cast; ring,U_real_cos]
    push_cast
    congr 1
    ring
  have hle := closure_minimal hsub hS
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at hle
  exact hle hx

end OMA.X_arxiv_2201_00410

open OMA.X_arxiv_2201_00410

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro k hk x y hx hy
  constructor
  · intro h
    have hh := h 1 2 (by decide) (by decide)
    simp only [Nat.cast_one,one_mul, Nat.cast_ofNat] at hh
    rw [factor 2 k hx,factor 2 k hy] at hh
    simp only [show (2:ℤ)-1=1 by decide,U_one,eval_mul,eval_ofNat,eval_X] at hh
    by_cases hx0 : (U ℝ ((k:ℤ)-1)).eval x = 0
    · exact Or.inl hx0
    by_cases hy0 : (U ℝ ((k:ℤ)-1)).eval y = 0
    · exact Or.inr (Or.inl hy0)
    right
    right
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hx0) hy0)
    linear_combination -hh
  · intro h α β _ _
    rw [factor α k hx,factor α k hy,factor β k hx,factor β k hy]
    rcases h with h | h | h <;> rw [h] <;> ring
