import OMAStatements.S_arxiv_2206_00456

open Finset Finsupp MvPolynomial MonomialOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00456.main := by
  classical
  intro l m P hP hz
  by_contra! hlt
  let F : MvPolynomial (Fin l) ℚ := ∏ i, ∏ k ∈ range (m i), (X i-C (k:ℚ))
  let t : Fin l →₀ ℕ := ∑ i, Finsupp.single i (m i)
  have hti (i : Fin l) : t i = m i := by
    simp [t,Finsupp.sum_apply,Finsupp.single_apply]
  have ht : t.degree = ∑ i, m i := by rw [degree_eq_sum]; simp only [hti]
  have hmon (i : Fin l) : degLex.Monic (∏ k ∈ range (m i), (X i-C (k:ℚ))) :=
    Monic.prod (fun k _ => degLex.monic_X_sub_C i (k:ℚ))
  have hdeg : degLex.degree F = t := by
    dsimp only [F,t]
    rw [degLex.degree_prod (fun i _ => (hmon i).ne_zero)]
    apply sum_congr rfl
    intro i _
    rw [degLex.degree_prod (P := fun k : ℕ => X i-C (k:ℚ)) (fun k _ => (degLex.monic_X_sub_C i (k:ℚ)).ne_zero)]
    simp only [degLex.degree_X_sub_C,sum_const,card_range]
    ext j
    simp [Finsupp.single_apply,nsmul_eq_mul,mul_ite]
  have hcF : F.coeff t = 1 := by
    rw [← hdeg]
    exact (Monic.prod (fun i _ => hmon i)).coeff_degree
  have hF : F.totalDegree = t.degree := by rw [← degree_degLexDegree,hdeg]
  let v (k : Fin l → ℕ) : Fin l → ℚ := fun i => k i
  have hEval (k : Fin l → ℕ) :
      eval (v k) F = ∏ i, ∏ j ∈ range (m i), ((k i : ℚ)-j) := by
    simp [F,v,map_prod]
  have hFM : eval (v m) F ≠ 0 := by
    rw [hEval]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j hj => ?_))
    have hji := mem_range.mp hj
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hji))
  let c := eval (v m) P / eval (v m) F
  have hc : c ≠ 0 := div_ne_zero hP hFM
  let Q := P-C c*F
  have hp0 : P.coeff t = 0 := by
    by_contra hn
    have hh := le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
    change t.degree ≤ P.totalDegree at hh
    omega
  have hq : Q.coeff t ≠ 0 := by
    simp [Q,coeff_sub,coeff_C_mul,hcF,hp0,hc]
  have hqd : Q.totalDegree = t.degree := by
    apply le_antisymm
    · apply (totalDegree_sub _ _).trans
      apply max_le ((by omega) : P.totalDegree ≤ t.degree)
      exact (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C,zero_add,hF])
    · exact le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)
  let S (i : Fin l) := (range (m i+1)).image (fun j : ℕ => (j:ℚ))
  have hcard (i : Fin l) : (S i).card = m i+1 := by
    dsimp only [S]
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  obtain ⟨x,hx,hxq⟩ := combinatorial_nullstellensatz_exists_eval_nonzero Q t hq hqd S
    (fun i => by rw [hti,hcard]; omega)
  let k (i : Fin l) := (mem_image.mp (hx i)).choose
  have hk (i : Fin l) : k i ∈ range (m i+1) ∧ (k i : ℚ) = x i :=
    (mem_image.mp (hx i)).choose_spec
  have hkm : k ≤ m := fun i => Nat.lt_succ_iff.mp (mem_range.mp (hk i).1)
  have heq : x = v k := funext fun i => (hk i).2.symm
  rw [heq] at hxq
  apply hxq
  change eval (v k) (P-C c*F) = 0
  rw [map_sub,map_mul,eval_C]
  by_cases he : k=m
  · rw [he]
    rw [show c * eval (v m) F = eval (v m) P from div_mul_cancel₀ _ hFM,sub_self]
  · have h := hz k hkm he
    change eval (v k) P = 0 at h
    have hi : ∃ i, k i < m i := by
      by_contra! hh
      exact he (funext fun i => le_antisymm (hkm i) (hh i))
    obtain ⟨i,hi⟩ := hi
    rw [h,hEval,Finset.prod_eq_zero (mem_univ i) (Finset.prod_eq_zero (mem_range.mpr hi) (sub_self _)),
      mul_zero,sub_zero]
