import OMAStatements.S_mo_275093
import Mathlib

open OMA.S_mo_275093 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G h u w
  obtain ⟨c⟩ := h
  let b : G.Coloring Bool := Coloring.mk
    (fun v => finTwoEquiv (c v)) (fun hv => fun he => c.valid hv (finTwoEquiv.injective he))
  have hw : Even w.length := (b.even_length_iff_congr w).mpr Iff.rfl
  have he {x y : V} (p : G.Walk x y) : walkSign (fun _ _ => -1) p = (-1 : ℤ) ^ p.length := by
    induction p with
    | nil => rfl
    | cons h p ih => simp only [walkSign, Walk.length_cons, pow_succ', ih]
  rw [he, hw.neg_one_pow]
