import OMAStatements.S_mo_292758

open Matrix OMA.S_mo_292758 in
theorem OMA.solution : type_of% @OMA.S_mo_292758.main := by
  intro K _ n A
  let e := compRingEquiv (Fin n) (Fin 2) K
  let Jb : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K) := diagonal fun _ => j K
  let J := e Jb
  have hj2 : j K * j K = -1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [j, Matrix.mul_apply, Fin.sum_univ_two]
  have hjt : (j K)ᵀ = -j K := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [j]
  have hJb2 : Jb * Jb = -1 := by
    dsimp only [Jb]
    rw [diagonal_mul_diagonal]
    simp [hj2, ← diagonal_neg]
  have hJ2 : J * J = -1 := by
    change e Jb * e Jb = -1
    rw [← map_mul, hJb2, map_neg, map_one]
  have hflat (M : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K)) :
      e (Mᵀ.map Matrix.transpose) = (e M)ᵀ := rfl
  have hJbt : Jbᵀ.map Matrix.transpose = -Jb := by
    apply Matrix.ext
    intro a b
    by_cases hab : a = b
    · subst b
      simp [Jb, hjt]
    · simp [Jb, hab]
  have hJt : Jᵀ = -J := by
    change (e Jb)ᵀ = -(e Jb)
    rw [← hflat, hJbt, map_neg]
  have hdiag (i : Fin n × Fin 2) : J i i = 0 := by
    obtain ⟨a, b⟩ := i
    change (Jb a a) b b = 0
    fin_cases b <;> simp [Jb, j]
  have hblock : quaternionAdjoint A = -Jb * (Aᵀ.map Matrix.transpose) * Jb := by
    have hneg : -Jb = diagonal (fun _ => -(j K)) := by simp [Jb, ← diagonal_neg]
    apply Matrix.ext
    intro a b
    rw [hneg]
    simp [Jb, quaternionAdjoint, quaternionConj, mul_diagonal, diagonal_mul]
  have hflatQ : e (quaternionAdjoint A) = -J * (e A)ᵀ * J := by
    rw [hblock, map_mul, map_mul, map_neg, hflat]
  change J * J = -1 ∧ (∀ i, J i i = 0) ∧ Jᵀ = -J ∧
    (A * quaternionAdjoint A = 1 ↔ e A * J * (e A)ᵀ = J)
  refine ⟨hJ2, hdiag, hJt, ?_⟩
  have hsign : e A * (-J * (e A)ᵀ * J) = -((e A * J * (e A)ᵀ) * J) := by
    noncomm_ring
  constructor
  · intro h
    have he := congrArg e h
    rw [map_mul, map_one, hflatQ, hsign] at he
    have hm : (e A * J * (e A)ᵀ) * J = -1 := neg_eq_iff_eq_neg.mp he
    calc
      e A * J * (e A)ᵀ = ((e A * J * (e A)ᵀ) * J) * (-J) := by
        rw [mul_assoc (e A * J * (e A)ᵀ) J (-J), mul_neg J J, hJ2, neg_neg, mul_one]
      _ = J := by rw [hm]; simp
  · intro h
    apply e.injective
    rw [map_mul, map_one, hflatQ, hsign, h, hJ2, neg_neg]
