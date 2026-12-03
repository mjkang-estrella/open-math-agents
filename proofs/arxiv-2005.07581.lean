import OMAStatements.S_arxiv_2005_07581
import Mathlib

open Finset

namespace OMA.X_arxiv_2005_07581

private theorem icc_step {l k : ℤ} (hk : l ≤ k) {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ j ∈ Icc l (k+1), f j = f (k+1) + ∑ j ∈ Icc l k, f j := by
  have h : Icc l (k+1) = insert (k+1) (Icc l k) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  rw [h,sum_insert (by simp [mem_Icc] : k+1 ∉ Icc l k)]

private theorem ico_step {l k : ℤ} (hk : l ≤ k) {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ j ∈ Ico l (k+1), f j = f k + ∑ j ∈ Ico l k, f j := by
  have h : Ico l (k+1) = insert k (Ico l k) := by
    ext j
    simp only [mem_Ico,mem_insert]
    omega
  rw [h,sum_insert (by simp [mem_Ico] : k ∉ Ico l k)]

private theorem by_parts (a : ℤ → ℝ) (b : ℤ → ℂ) (l n : ℤ) (hn : l ≤ n) :
    (∑ k ∈ Icc l n, (a k : ℂ)*b k) =
      (a n : ℂ) * (∑ k ∈ Icc l n, b k) +
        ∑ k ∈ Ico l n, ((a k - a (k+1) : ℝ) : ℂ) * ∑ j ∈ Icc l k, b j := by
  induction n, hn using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    rw [icc_step hk,ih,icc_step hk,ico_step hk,Complex.ofReal_sub]
    ring

private theorem telescope (a : ℤ → ℝ) (l n : ℤ) (hn : l ≤ n) :
    ∑ k ∈ Ico l n, (a k - a (k+1)) = a l - a n := by
  induction n, hn using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    rw [ico_step hk,ih]
    ring

private theorem decreasing (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (l n : ℤ) (hn : l ≤ n)
    (ha : 0 ≤ a n) (hm : ∀ k, l ≤ k → k < n → a (k+1) ≤ a k)
    (hb : ∀ k, l ≤ k → k ≤ n → ‖∑ j ∈ Icc l k, b j‖ ≤ C) :
    ‖∑ k ∈ Icc l n, (a k : ℂ) * b k‖ ≤ C * a l := by
  rw [by_parts a b l n hn]
  refine (norm_add_le _ _).trans ?_
  have hn1 : ‖(a n : ℂ) * ∑ k ∈ Icc l n, b k‖ ≤ C * a n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb n hn le_rfl) ha
  have hn2 :
      ‖∑ k ∈ Ico l n, ((a k - a (k+1) : ℝ) : ℂ) * ∑ j ∈ Icc l k, b j‖ ≤
        ∑ k ∈ Ico l n, (a k-a (k+1))*C := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k hk
    obtain ⟨hl,hr⟩ := mem_Ico.mp hk
    have hdiff := sub_nonneg.mpr (hm k hl hr)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hdiff]
    exact mul_le_mul_of_nonneg_left (hb k hl hr.le) hdiff
  refine (add_le_add hn1 hn2).trans ?_
  rw [← sum_mul,telescope a l n hn]
  exact le_of_eq (by ring)

private theorem reverse_sum (f : ℤ → ℂ) (l n : ℤ) :
    ∑ k ∈ Icc (-n) (-l), f (-k) = ∑ k ∈ Icc l n, f k := by
  apply sum_bij (fun k _ => -k)
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    omega
  · intro k hk j hj h
    omega
  · intro k hk
    refine ⟨-k, ?_, by simp⟩
    simp only [mem_Icc] at hk ⊢
    omega
  · intros
    rfl

end OMA.X_arxiv_2005_07581

open OMA.X_arxiv_2005_07581 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R ha hb
  constructor
  · intro hm l n hl hn hr
    exact decreasing a b C l n hn (ha n (hl.trans hn) hr)
      (fun k hkL hkR => hm k (hl.trans hkL) (by omega))
      (fun k hkL hkR => hb l k hl hkL (hkR.trans hr))
  · intro hm l n hl hn hr
    have h := decreasing (fun k => a (-k)) (fun k => b (-k)) C (-n) (-l) (by omega)
      (by simpa using ha l hl (hn.trans hr))
      (fun k hkL hkR => by
        have h' := hm (-(k+1)) (by omega) (by omega)
        simpa [show -(k+1)+1 = -k by omega] using h')
      (fun k hkL hkR => by
        simpa [← reverse_sum b (-k) n] using hb (-k) n (by omega) (by omega) hr)
    simpa [reverse_sum (fun k => (a k : ℂ) * b k) l n] using h
