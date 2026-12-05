import OMAStatements.S_mo_499078

/-!
If `f x + ι x = f y + ι y` then `ι x - ι y = f y - f x`, so for every seminorm
`p j (ι x - ι y) = p j (f x - f y) ≤ k * p j (ι x - ι y)`, and `k < 1` forces
`p j (ι x - ι y) = 0` for all `j`; the separation hypothesis then gives `x = y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499078.main := by
  intro 𝕜 X Y J _ _ _ _ _ _ _ _ _ _ _ f ι _ _ p _ hsep k hk0 hk1 hcon x y hxy
  by_contra hne
  obtain ⟨j, hj⟩ := hsep x y hne
  have h1 : f x - f y = -(ι x - ι y) := by
    have : f x + ι x = f y + ι y := hxy
    rw [neg_sub]
    rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
  have h2 := hcon j x y
  rw [h1, map_neg_eq_map] at h2
  nlinarith
