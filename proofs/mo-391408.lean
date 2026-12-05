import OMAStatements.S_mo_391408

open OMA.S_mo_391408 ArithmeticFunction in
open scoped ArithmeticFunction.Moebius in
theorem OMA.solution : type_of% @OMA.S_mo_391408.main := by
  intro N q a _
  let S := progression N q a
  let M := ∑ n ∈ S, μ n
  change offDiagonal S = M^2 - _ ∧ _
  have he : offDiagonal S + ∑ n ∈ S, (μ n)^2 = M^2 := by
    unfold offDiagonal M
    rw [pow_two, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, pow_two]
    exact Finset.sum_erase_add _ _ hi
  have hd : (∑ n ∈ S, (μ n)^2) = ((S.filter Squarefree).card : ℤ) := by
    simp only [moebius_sq,Finset.sum_boole]
  rw [hd] at he
  have hcard : ((S.filter Squarefree).card : ℤ) ≤ S.card := by exact_mod_cast Finset.card_filter_le S Squarefree
  have hz : (0:ℤ) ≤ (S.filter Squarefree).card := by positivity
  change offDiagonal S = M^2 - ((S.filter Squarefree).card : ℤ) ∧
    M^2 - (S.card : ℤ) ≤ offDiagonal S ∧ offDiagonal S ≤ M^2
  exact ⟨by linarith only [he], by linarith only [he,hcard], by linarith only [he,hz]⟩
