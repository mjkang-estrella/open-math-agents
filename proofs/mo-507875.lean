import OMAStatements.S_mo_507875

open OMA.S_mo_507875 Finset

theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n a b c d x y h hx hy
  let X := ∏ i, (c * x i + d)
  let Y := ∏ i, (c * y i + d)
  have hY (σ : Equiv.Perm (Fin n)) : ∏ i, (c * y (σ i) + d) = Y :=
    Equiv.prod_comp σ (fun i => c * y i + d)
  have hm (i j : Fin n) :
      mob a b c d (x i) - mob a b c d (y j) = (x i - y j) / ((c * x i + d) * (c * y j + d)) := by
    unfold mob
    rw [div_sub_div _ _ (hx i) (hy j)]
    congr 1
    linear_combination (x i - y j) * h
  have hprod (σ : Equiv.Perm (Fin n)) :
      ∏ i, (mob a b c d (x i) - mob a b c d (y (σ i))) =
        (∏ i, (x i - y (σ i))) / (X * Y) := by
    simp only [hm, prod_div_distrib, prod_mul_distrib, hY, X]
  have hn : X * Y ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => hx i))
    (prod_ne_zero_iff.mpr (fun i _ => hy i))
  simp only [Harmonic, hprod, ← sum_div, div_eq_zero_iff, hn, or_false]
