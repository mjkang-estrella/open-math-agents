import OMAStatements.S_mo_271310

open Finset MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_271310.main := by
  intro k _ p h
  refine ⟨p.coeff 0, vars_eq_empty_iff_eq_C.mp ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset p.vars
  have hi' : i ∈ (rename (Equiv.swap i j) p).vars := by rw [h i j]; exact hi
  obtain ⟨l, hl, hli⟩ := mem_image.mp (vars_rename (Equiv.swap i j) p hi')
  have he : l = j := (Equiv.swap i j).injective (hli.trans (Equiv.swap_apply_right i j).symm)
  exact hj (he ▸ hl)
