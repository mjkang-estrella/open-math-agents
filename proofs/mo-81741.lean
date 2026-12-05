import OMAStatements.S_mo_81741

open Matrix OMA.S_mo_81741
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_81741.main := by
  intro n Q B _ _
  let T := Q * B * Qᵀ
  have hperm (p : Equiv.Perm (Fin n)) (i j : Fin n) :
      (p.permMatrix ℂ * B * (p.permMatrix ℂ)ᵀ) i j = B (p i) (p j) := by
    rw [Matrix.transpose_permMatrix]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] <;> rfl
  have hloss (p : Equiv.Perm (Fin n)) :
      loss T B p = (∑ i, ∑ j, Complex.normSq (T i j)) +
        (∑ i, ∑ j, Complex.normSq (B i j)) - 2 * score T B p := by
    have hb : (∑ i, ∑ j, Complex.normSq (B (p i) (p j))) =
        ∑ i, ∑ j, Complex.normSq (B i j) := by
      have hrow (i : Fin n) :
          (∑ j, Complex.normSq (B (p i) (p j))) = ∑ j, Complex.normSq (B (p i) j) :=
        Equiv.sum_comp p (fun j => Complex.normSq (B (p i) j))
      simp_rw [hrow]
      exact Equiv.sum_comp p (fun i => ∑ j, Complex.normSq (B i j))
    simp only [loss, score, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, hb]
    rfl
  refine ⟨fun p => ?_, fun p q => ?_, ?_⟩
  · simp only [loss, hperm]
  · rw [hloss, hloss]
    constructor <;> intro h <;> linarith
  · obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ (loss T B) Finset.univ_nonempty
    exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
