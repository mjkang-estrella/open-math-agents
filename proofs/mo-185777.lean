import OMAStatements.S_mo_185777

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_185777.main := by
  classical
  intro C hC c hc
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (C/c))
  have hn1 : (1:ℝ)<n := (le_max_left _ _).trans_lt hn
  have hn0 : 1≤n := by exact_mod_cast hn1.le
  have hcn : C<c*n := by have := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hn); linarith
  have tail : C*Real.exp (-c*(n:ℝ))<1 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (c*n)]
  let S := Fin (2*n)
  letI : NeZero (2*n) := ⟨by omega⟩
  let J := {T : Finset S // T.card=n}
  let V := J → ℝ
  let f (s : S) (T : J) : ℝ := if s∈T.val then 1 else -1
  have normF (s : S) : ‖f s‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro T
    by_cases h : s∈T.val <;> simp [f,h]
  have zeroF : (∑ s : S,f s)=0 := by
    funext T
    simp only [Finset.sum_apply,Pi.zero_apply,f]
    rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun s : S => s∈T.val)]
    have hf : univ.filter (fun s : S => s∈T.val) = T.val := by ext; simp
    have hg : univ.filter (fun s : S => s∉T.val) = univ \ T.val := by ext; simp
    rw [hf,hg]
    rw [sum_congr rfl (fun a ha => if_pos ha),sum_congr rfl (fun a ha => if_neg (mem_sdiff.mp ha).2)]
    have he : (univ \ T.val).card=n := by simp [card_sdiff_of_subset (subset_univ _),T.property,S]; omega
    simp [he,T.property]
  refine ⟨n,hn0,V,inferInstance,inferInstance,inferInstance,S,inferInstance,inferInstance,f,normF,zeroF,
    fun _ _ => normF _,?_,?_⟩
  · intro i
    let e := Equiv.funSplitAt i S
    calc
      (∑ ω : Fin n → S, f (ω i)) = ∑ p : S × ({j : Fin n // j≠i} → S), f p.1 :=
        e.sum_comp (fun p => f p.1)
      _ = 0 := by rw [Fintype.sum_prod_type_right]; simp [zeroF]
  · dsimp only
    have every (ω : Fin n → S) : 1 ≤ ‖(n:ℝ)⁻¹ • ∑ i, f (ω i)‖ := by
      let s := Finset.univ.image ω
      obtain ⟨T,hsub,_,hT⟩ := exists_subsuperset_card_eq (s.subset_univ)
        (show s.card≤n from (card_image_le).trans (by simp))
        (show n≤(univ : Finset S).card by simp [S]; omega)
      let j : J := ⟨T,hT⟩
      have incl (i : Fin n) : ω i∈T := hsub (mem_image_of_mem _ (mem_univ i))
      have he : ((n:ℝ)⁻¹ • ∑ i, f (ω i)) j = 1 := by
        simp [Pi.smul_apply,Finset.sum_apply,f,j,incl,smul_eq_mul,show (n:ℝ)≠0 by linarith]
      exact (by simpa [he] using norm_le_pi_norm ((n:ℝ)⁻¹ • ∑ i, f (ω i)) j)
    simpa [Finset.filter_true_of_mem (fun ω _ => every ω),div_self (by positivity : (Fintype.card (Fin n → S):ℝ)≠0)] using tail
