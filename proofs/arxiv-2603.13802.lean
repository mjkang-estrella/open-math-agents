import OMAStatements.S_arxiv_2603_13802

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13802.main := by
  classical
  intro p _ hp F _ _ _ hq D _ g hg hd
  letI : Fact (Irreducible g) := ⟨hg⟩
  let E := AdjoinRoot g
  let e : E ≃ (Fin g.natDegree → F) := (AdjoinRoot.powerBasisAux hg.ne_zero).equivFun.toEquiv
  letI : Fintype E := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card E = Fintype.card F ^ g.natDegree := by simpa using Fintype.card_congr e
  have hn (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : E) ≠ 0 := by
    have hf : (n : F) ≠ 0 := fun h => (not_le.mpr hlt) (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff F p n).mp h))
    simpa using ((_root_.map_ne_zero (algebraMap F E)).mpr hf)
  have h2 : (2:E) ≠ 0 := hn 2 (by decide) (by omega)
  have h3 : (3:E) ≠ 0 := hn 3 (by decide) (by omega)
  have h4 : (4:E) ≠ 0 := hn 4 (by decide) (by omega)
  let d : E := AdjoinRoot.mk g D
  have hd' : (4:E)+27*d^2=0 := by
    have hh := AdjoinRoot.mk_eq_zero.mpr hd
    simp only [map_add,map_mul,map_pow] at hh
    norm_num [d] at hh ⊢
    exact hh
  let w : E := (-2+9*d)/4
  have hw : w^2+w+1=0 := by
    have he : w*4 = -2+9*d := div_mul_cancel₀ _ h4
    apply (mul_left_inj' (show (4:E)^2 ≠ 0 from pow_ne_zero _ h4)).mp
    linear_combination (4*w+(-2+9*d)+4)*he + 3*hd'
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have hw1 : w ≠ 1 := by
    intro he; rw [he] at hw; apply h3; linear_combination hw
  have hw0 : w ≠ 0 := by intro he; simp [he] at hw
  have hdvd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one w hw0)
  rw [orderOf_eq_prime hw3 hw1,hcard] at hdvd
  have hpos := pow_pos (Fintype.card_pos (α := F)) g.natDegree
  have eq : (Fintype.card F ^ g.natDegree : ℕ) ≡ 1 [MOD 3] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ Fintype.card F ^ g.natDegree)).mpr hdvd |>.symm
  have eq' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  have q' : (Fintype.card F : ZMod 3) = -1 := by
    calc _ = ((2:ℕ) : ZMod 3) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hq
         _ = _ := by decide
  by_contra he
  have odd := Nat.not_even_iff_odd.mp he
  rw [Nat.cast_pow,q',odd.neg_one_pow] at eq'
  exact (by decide : (-1:ZMod 3) ≠ 1) eq'
