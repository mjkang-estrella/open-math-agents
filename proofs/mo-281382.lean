import OMAStatements.S_mo_281382
import Mathlib

open OMA.S_mo_281382
open Finset

namespace OMA.X_mo_281382

private def latticePoint (p : Fin 51 × Fin 51) : ℤ × ℤ :=
  ((p.1.val : ℤ) - 25, (p.2.val : ℤ) - 25)

private def latticeEmbedding : (Fin 51 × Fin 51) ↪ (ℤ × ℤ) where
  toFun := latticePoint
  inj' := by
    intro p q h
    apply Prod.ext <;> apply Fin.ext
    · have hh := congrArg Prod.fst h
      change (p.1.val : ℤ)-25 = (q.1.val : ℤ)-25 at hh
      omega
    · have hh := congrArg Prod.snd h
      change (p.2.val : ℤ)-25 = (q.2.val : ℤ)-25 at hh
      omega

private def counted (s a b c : ℤ) : Finset (Fin 51 × Fin 51) :=
  Finset.univ.filter fun k =>
    (s * (latticePoint k).1 - a)^2 + (s * (latticePoint k).2 - b)^2 = c

private theorem scaling (s a b c x y : ℤ) (hs : s ≠ 0) :
    ((x : ℚ) - a / (s : ℚ))^2 + ((y : ℚ) - b / (s : ℚ))^2 = c / (s : ℚ)^2 ↔
      (s*x-a)^2+(s*y-b)^2=c := by
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  have he :
      (((x : ℚ) - a / (s : ℚ))^2 + ((y : ℚ) - b / (s : ℚ))^2) * (s : ℚ)^2 =
        ((s*x-a : ℤ) : ℚ)^2 + ((s*y-b : ℤ) : ℚ)^2 := by
    push_cast
    field_simp
    <;> ring
  rw [← mul_left_inj' (pow_ne_zero 2 hs'), he, div_mul_cancel₀ _ (pow_ne_zero 2 hs')]
  exact_mod_cast Iff.rfl

private theorem bounded_coord (a : ℚ) (ha : 0 ≤ a) (ha' : a ≤ 1) (z : ℤ)
    (h : ((z : ℚ) - a)^2 < 576) : -25 ≤ z ∧ z ≤ 25 := by
  have h' : |(z : ℚ) - a| < 24 := by
    have hsq : ((z : ℚ) - a)^2 < (24 : ℚ)^2 := by norm_num; exact h
    simpa using sq_lt_sq.mp hsq
  obtain ⟨hl,hu⟩ := abs_lt.mp h'
  exact ⟨by exact_mod_cast (show (-25 : ℚ) ≤ (z : ℚ) by linarith),
    by exact_mod_cast (show (z : ℚ) ≤ 25 by linarith)⟩

private theorem counted_spec (s a' b' c : ℤ) (hs : s ≠ 0)
    (a b r : ℚ) (ha0 : a = a' / (s : ℚ)) (hb0 : b = b' / (s : ℚ))
    (hr0 : r = c / (s : ℚ)^2) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hr : r < 576) :
    (pts (a,b) r).ncard = (counted s a' b' c).card := by
  have hScale (x y : ℤ) :
      ((x : ℚ)-a)^2 + ((y : ℚ)-b)^2 = r ↔ (s*x-a')^2+(s*y-b')^2=c := by
    rw [ha0, hb0, hr0]
    exact scaling s a' b' c x y hs
  have he : pts (a,b) r = ((counted s a' b' c).map latticeEmbedding : Set (ℤ × ℤ)) := by
    ext ⟨x,y⟩
    simp only [Set.mem_ofPred_eq, pts, mem_coe, mem_map]
    constructor
    · intro h
      have hx := bounded_coord a ha ha' x (by linarith [sq_nonneg ((y : ℚ)-b)])
      have hy := bounded_coord b hb hb' y (by linarith [sq_nonneg ((x : ℚ)-a)])
      let i : Fin 51 := ⟨(x+25).toNat, by omega⟩
      let j : Fin 51 := ⟨(y+25).toNat, by omega⟩
      have hxy : latticePoint (i,j) = (x,y) := by
        apply Prod.ext
        · change ((x+25).toNat : ℤ) - 25 = x
          omega
        · change ((y+25).toNat : ℤ) - 25 = y
          omega
      refine ⟨(i,j), ?_, hxy⟩
      simp only [counted, mem_filter, mem_univ, true_and]
      rw [hxy]
      exact (hScale x y).mp h
    · rintro ⟨k, hk, he⟩
      change latticePoint k = (x,y) at he
      simp only [counted, mem_filter, mem_univ, true_and] at hk
      rw [he] at hk
      exact (hScale x y).mpr hk
  rw [he, Set.ncard_coe_finset, Finset.card_map]

private theorem counted_sum (s a b c : ℤ) :
    (counted s a b c).card =
      ∑ i : Fin 51, ∑ j : Fin 51,
        if (s * ((i.val : ℤ) - 25) - a)^2 + (s * ((j.val : ℤ) - 25) - b)^2 = c
        then 1 else 0 := by
  let f (k : Fin 51 × Fin 51) : ℕ :=
    if (s * (latticePoint k).1 - a)^2 + (s * (latticePoint k).2 - b)^2 = c then 1 else 0
  calc
    _ = ∑ k, f k := (Finset.sum_boole _ _).symm
    _ = ∑ i, ∑ j, f (i,j) := Fintype.sum_prod_type f
    _ = _ := rfl

end OMA.X_mo_281382

open OMA.X_mo_281382 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_281382.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [counted_spec 2 1 1 2 (by norm_num), counted_sum]
    · decide +kernel
    all_goals norm_num
  · rw [counted_spec 6 1 1 1250 (by norm_num), counted_sum]
    · decide +kernel
    all_goals norm_num
  · rw [counted_spec 2 1 0 25 (by norm_num), counted_sum]
    · decide +kernel
    all_goals norm_num
  · rw [counted_spec 22 9 5 276250 (by norm_num), counted_sum]
    · decide +kernel
    all_goals norm_num
  · rw [counted_spec 2 1 1 10 (by norm_num), counted_sum]
    · decide +kernel
    all_goals norm_num
  · rw [counted_spec 6 1 1 8450 (by norm_num), counted_sum]
    · decide +kernel
    all_goals norm_num
  · rw [counted_spec 2 1 0 625 (by norm_num), counted_sum]
    · decide +kernel
    all_goals norm_num
