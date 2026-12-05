import OMAStatements.S_mo_320497
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  classical
  let diff (y : Fin n → ZMod 2) := univ.filter fun i => x i ≠ y i
  let point (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then x i + 1 else x i
  let B := (range (k + 1)).biUnion fun i => (univ : Finset (Fin n)).powersetCard i
  have hB (s : Finset (Fin n)) : s ∈ B ↔ s.card ≤ k := by
    simp only [B, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨i, hi, hcard⟩
      omega
    · intro hs
      exact ⟨s.card, by omega, rfl⟩
  have hpoint (s : Finset (Fin n)) : diff (point s) = s := by
    ext i
    by_cases hi : i ∈ s
    · have h : ∀ a : ZMod 2, a ≠ a + 1 := by decide
      simp [diff, point, hi, h]
    · simp [diff, point, hi]
  have hdiff (y : Fin n → ZMod 2) : point (diff y) = y := by
    funext i
    have hv : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
    by_cases h : x i = y i
    · simp [point, diff, h]
    · simp [point, diff, h, hv _ _ h]
  calc
    _ = B.card := by
      apply card_nbij' diff point
      · intro y hy
        exact (hB _).mpr (mem_filter.mp hy).2
      · intro s hs
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        change (diff (point s)).card ≤ k
        rw [hpoint]
        exact (hB _).mp hs
      · exact fun y _ => hdiff y
      · exact fun s _ => hpoint s
    _ = _ := by
      dsimp only [B]
      rw [card_biUnion]
      · simp only [card_powersetCard, card_univ, Fintype.card_fin]
      · intro i _ j _ hij
        apply disjoint_left.mpr
        intro s hi hj
        exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
