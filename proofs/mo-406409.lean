import OMAStatements.S_mo_406409

open Finset
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_406409.main := by
  classical
  intro n X v lam t hx hv ht ht₁ h
  let a (i : Fin n) := ⟪v, X i⟫_ℝ
  let S := univ.filter fun i => t ≤ |a i|
  have hset : (S : Set (Fin n)) = {i | t ≤ |a i|} := by ext i; simp [S]
  have hsq : ∑ i, a i ^ 2 = lam := by
    have hh := congrArg (fun w => ⟪v, w⟫_ℝ) h
    simpa [a, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, sq] using hh
  have habs (i : Fin n) : |a i| ≤ 1 := by
    have hi := abs_real_inner_le_norm v (X i)
    simpa [a, hx, hv] using hi
  have hcard : (n : ℝ) = S.card + (Sᶜ : Finset (Fin n)).card := by
    exact_mod_cast (by simp [Finset.card_compl_add_card] : n = S.card + (Sᶜ : Finset (Fin n)).card)
  have hsplit : ∑ i, a i ^ 2 = (∑ i ∈ S, a i ^ 2) + ∑ i ∈ Sᶜ, a i ^ 2 := by
    exact (sum_add_sum_compl _ _).symm
  refine ⟨S.card, ?_, ?_, ?_⟩
  · rw [← hset, Set.ncard_coe_finset]
  · rw [← hsq, hsplit]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    have hh : t ≤ |a i| := (mem_filter.mp hi).2
    have hs := (sq_le_sq₀ ht (abs_nonneg _)).mpr hh
    simpa only [sq_abs] using hs
  · rw [← hsq, hsplit]
    have hS₁ : ∑ i ∈ S, a i ^ 2 ≤ S.card := by
      calc
        _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
          apply sum_le_sum
          intro i _
          exact (sq_le_one_iff_abs_le_one (a i)).mpr (habs i)
        _ = _ := by simp
    have hcompl : ∑ i ∈ Sᶜ, a i ^ 2 ≤ t ^ 2 * (Sᶜ : Finset (Fin n)).card := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      have hh : |a i| < t := by simpa only [S, mem_compl, mem_filter, mem_univ, true_and, not_le] using hi
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ht).mpr hh.le
    have hdiff : (n : ℝ) - S.card = (Sᶜ : Finset (Fin n)).card := by linarith
    rw [hdiff]
    exact add_le_add hS₁ hcompl
