import OMAStatements.S_mo_452110

open Matrix MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  classical
  intro K _ _ m n
  let P := MvPolynomial (Fin m × Fin n) K
  let M : Matrix (Fin m) (Fin n) P := fun i j => X (i,j)
  let T := (k : Fin (m+1)) × ((Fin k.val ↪ Fin m) × (Fin k.val ↪ Fin n))
  let minor (t : T) := (M.submatrix t.2.1 t.2.2).det
  have hminor (t : T) : minor t ≠ 0 := by
    rcases t with ⟨k,r,c⟩
    let v : Fin m × Fin n → K := fun p => if ∃ i, r i = p.1 ∧ c i = p.2 then 1 else 0
    have e : (eval v).mapMatrix (M.submatrix r c) = 1 := by
      ext i j
      change eval v (X (r i,c j)) = _
      simp only [eval_X, v, Matrix.one_apply]
      split_ifs with h h' h'
      all_goals first | rfl | (obtain ⟨a,ha,hb⟩ := h; exact (h' ((r.injective ha).symm.trans (c.injective hb))).elim) | (subst j; exact (h ⟨i,rfl,rfl⟩).elim)
    intro hz
    have hz' := congrArg (eval v) hz
    change eval v (M.submatrix r c).det = eval v 0 at hz'
    rw [RingHom.map_det, e, det_one, map_zero] at hz'
    exact one_ne_zero hz'
  let p := ∏ t : T, minor t
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hminor t)
  obtain ⟨v,hv⟩ : ∃ v, eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext (fun v => by simpa using h v))
  refine ⟨fun i j => v (i,j), ?_⟩
  intro k r c
  have hk : k ≤ m := by simpa using Fintype.card_le_of_embedding r
  let t : T := ⟨⟨k,by omega⟩,r,c⟩
  have hp' : (∏ t : T, eval v (minor t)) ≠ 0 := by simpa [p] using hv
  have ht := Finset.prod_ne_zero_iff.mp hp' t (Finset.mem_univ _)
  change eval v (M.submatrix r c).det ≠ 0 at ht
  rw [RingHom.map_det] at ht
  convert ht using 1
  congr 1
  ext i j
  change v (r i,c j) = eval v (X (r i,c j))
  simp
