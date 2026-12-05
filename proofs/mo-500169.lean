import OMAStatements.S_mo_500169
import Mathlib

open OMA.S_mo_500169

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_500169.main := by
  intro p hp hprime hodd
  have hex : p ∈ (Finset.univ.filter (fun n : Fin 100 => n.val.Prime ∧ n.val ≠ 2)).image Fin.val :=
    Finset.mem_image.mpr ⟨⟨p,hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprime, hodd⟩, rfl⟩
  have hprimes : (Finset.univ.filter (fun n : Fin 100 => n.val.Prime ∧ n.val ≠ 2)).image Fin.val =
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by decide +kernel
  rw [hprimes] at hex
  simp only [Finset.mem_insert, Finset.mem_singleton] at hex
  rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
