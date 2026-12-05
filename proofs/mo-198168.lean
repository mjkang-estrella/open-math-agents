import OMAStatements.S_mo_198168
import Mathlib

open OMA.S_mo_198168

theorem OMA.solution : type_of% @OMA.S_mo_198168.main := by
  intro R _ C A _ _ _ _ dC dA res cupC cupA dSquared resSurj resD resCup leibniz p q α β closedCup
  obtain ⟨x, hx⟩ := resSurj p α
  obtain ⟨y, hy⟩ := resSurj q β
  refine ⟨x, y, hx, hy, ?_⟩
  have hu : shiftDegree (C := C) (cupC (p + 1) q (dC p x) y) +
      (-1 : R) ^ p • cupC p (q + 1) x (dC q y) = dC (p + q) (cupC p q x y) :=
    (leibniz p q x y).symm
  refine ⟨hu, ?_, ?_, fun x' y' hx' hy' => ?_⟩
  · rw [hu, resD, resCup, hx, hy, closedCup]
  · rw [hu, dSquared]
  · refine ⟨cupC p q x y - cupC p q x' y', ?_, ?_⟩
    · rw [map_sub, resCup, resCup, hx, hy, hx', hy', sub_self]
    · rw [hu, ← leibniz p q x' y', map_sub]
