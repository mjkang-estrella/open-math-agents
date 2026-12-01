import OMAStatements.S_mo_67270

namespace OMA.X_mo_67270

/-- The permutation (i, r) ↦ (i + 1 + r, r) of `Fin 4 × Fin 2`. -/
def σ (p : Fin 4 × Fin 2) : Fin 4 × Fin 2 :=
  if p.2 = 0 then (p.1 + 1, p.2) else (p.1 + 2, p.2)

lemma σ_inj : Function.Injective σ := by decide

lemma diag : ∀ (i : Fin 4) (r s : Fin 2), (i, s) ≠ σ (i, r) := by decide

lemma off01 : ∀ i j : Fin 4, (j, (1 : Fin 2)) ≠ σ (i, 0) := by decide

lemma off10 : ∀ i j : Fin 4, (j, (0 : Fin 2)) ≠ σ (i, 1) := by decide

lemma both : ∀ i j : Fin 4, ¬ ((j, (0 : Fin 2)) = σ (i, 0) ∧ (j, (1 : Fin 2)) = σ (i, 1)) := by
  decide

end OMA.X_mo_67270

open OMA.X_mo_67270 in
theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨Matrix.of fun x y => if y = σ x then 1 else 0, Matrix.of fun x y => if x = σ y then 1 else 0,
    ?_, ?_, ?_⟩
  · intro i r s
    simp only [Matrix.of_apply]
    rw [if_neg (diag i r s)]
  · intro i j
    change Matrix.det (Matrix.of fun r s : Fin 2 => if (j, s) = σ (i, r) then (1:ℚ) else 0) = 0
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    rw [if_neg (off01 i j), if_neg (off10 i j)]
    by_cases c1 : (j, (0 : Fin 2)) = σ (i, 0)
    · rw [if_pos c1, if_neg (fun c2 => both i j ⟨c1, c2⟩)]
      simp
    · rw [if_neg c1]
      simp
  · ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (σ z)]
    simp only [Finset.mem_univ, if_true, σ_inj.eq_iff]
    by_cases h : x = z
    · subst h; simp
    · simp [h, Ne.symm h]
