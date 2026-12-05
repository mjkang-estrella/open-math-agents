import OMAStatements.S_mo_138509

theorem OMA.solution : type_of% @OMA.S_mo_138509.main := by
  intro V _ G h
  classical
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let S : Matrix V V ℤ := Matrix.of fun i j => if G.Adj i j then (if i < j then 1 else -1) else 0
  have hST : S.transpose = -S := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    simp only [S, Matrix.of_apply]
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := hij.symm
      have hne : i ≠ j := G.ne_of_adj hij
      rw [if_pos hji, if_pos hij]
      rcases lt_or_gt_of_ne hne with hl | hl
      · rw [if_neg (not_lt.mpr hl.le), if_pos hl]
      · rw [if_pos hl, if_neg (not_lt.mpr hl.le)]; norm_num
    · have hji : ¬ G.Adj j i := fun h' => hij h'.symm
      rw [if_neg hji, if_neg hij, neg_zero]
  have hdet : S.det = 0 := by
    have := Matrix.det_transpose S
    rw [hST, Matrix.det_neg, hodd.neg_one_pow] at this
    linarith
  let A : Matrix V V (ZMod 2) := (Int.castRingHom (ZMod 2)).mapMatrix S
  have hA : A.det = 0 := by
    simp only [A]
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  let W : Set V := {x | v x ≠ 0}
  have hW : W.Nonempty := by
    by_contra hne
    apply hv0
    funext x
    by_contra hx
    exact hne ⟨x, hx⟩
  obtain ⟨ω, hω⟩ := h W hW
  have hAe : ∀ x, A ω x = if G.Adj ω x then 1 else 0 := by
    intro x
    show (((S ω x : ℤ)) : ZMod 2) = _
    simp only [S, Matrix.of_apply]
    split_ifs <;> first | rfl | decide | simp
  have e : ∀ x, A ω x * v x = if (x ∈ W ∧ G.Adj ω x) then 1 else 0 := by
    intro x
    rw [hAe]
    have hv01 : v x = 0 ∨ v x = 1 := by
      generalize v x = y
      fin_cases y
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp only [W, Set.mem_setOf_eq]
    rcases hv01 with h1 | h1 <;> by_cases ha : G.Adj ω x <;> simp [h1, ha]
  have key : (Matrix.mulVec A v) ω = ((Set.ncard {x | x ∈ W ∧ G.Adj ω x} : ℕ) : ZMod 2) := by
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [e]
    rw [Finset.sum_boole]
    have hs : {x | x ∈ W ∧ G.Adj ω x} = ↑(Finset.univ.filter (fun x => x ∈ W ∧ G.Adj ω x)) := by
      ext x; simp
    rw [hs, Set.ncard_coe_finset]
  rw [hv, Pi.zero_apply] at key
  have h0 := (ZMod.natCast_eq_zero_iff_even).mp key.symm
  exact (Nat.not_even_iff_odd.mpr hω) h0
