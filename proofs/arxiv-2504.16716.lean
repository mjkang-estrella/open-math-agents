import OMAStatements.S_arxiv_2504_16716

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16716.main := by
  classical
  intro n a hn ha hsum hcop
  let L := univ.lcm a
  let q (i) := L/a i
  have pos : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (ha i).ne')
  have dvd (i) : a i ∣ L := Finset.dvd_lcm (mem_univ i)
  have mul (i) : q i * a i = L := Nat.div_mul_cancel (dvd i)
  have qp (i) : 0 < q i := Nat.div_pos (Nat.le_of_dvd pos (dvd i)) (ha i)
  have qdvd (i) : q i ∣ L := ⟨a i,(mul i).symm⟩
  have inv (i) : L/q i = a i := by
    calc L/q i = (a i * q i)/q i := congrArg (· / q i) (by rw [mul_comm,mul])
         _ = _ := Nat.mul_div_cancel _ (qp i)
  have sum : ∑ i, q i = L := by
    have h : ∀ i, (L:ℚ) * (1 / (a i:ℚ)) = q i := by
      intro i
      have eq := congrArg (Nat.cast : ℕ → ℚ) (mul i)
      push_cast at eq
      field_simp [show (a i:ℚ) ≠ 0 by exact_mod_cast (ha i).ne']
      linarith
    have hh := congrArg ((L:ℚ) * ·) hsum
    simpa only [mul_sum,mul_one,h,← Nat.cast_sum,Nat.cast_inj] using hh
  let S := Ioo 0 L
  let M (i) := S.filter (a i ∣ ·)
  have card (i) : (M i).card + 1 = q i := by
    have eq : (Ioc 0 L).filter (a i ∣ ·) = insert L (M i) := by
      ext x
      simp [M,S,Finset.mem_Ioc,Finset.mem_Ioo,dvd]
      by_cases e : x=L <;> simp_all <;> omega
    have nn : L ∉ M i := by simp [M,S]
    simpa [eq,nn,q] using (Nat.Ioc_filter_dvd_card_eq_div L (a i))
  have pairs : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint M := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro k hi hj
    obtain ⟨hk,hik⟩ := mem_filter.mp hi
    have hjk := (mem_filter.mp hj).2
    have hl : Nat.lcm (a i) (a j) = L := by
      have cop : Nat.Coprime (q i) (q j) := hcop i j h
      simpa only [inv,cop.gcd_eq_one,Nat.div_one] using
        Nat.div_lcm_eq_div_gcd (qdvd i) (qdvd j)
    have dk : L ∣ k := hl ▸ Nat.lcm_dvd hik hjk
    have hk' : 0 < k ∧ k < L := mem_Ioo.mp hk
    exact (not_lt_of_ge (Nat.le_of_dvd hk'.1 dk)) hk'.2
  have total := congrArg (fun f : Fin n → ℕ => ∑ i, f i) (funext card)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum] at total
  have sub : univ.biUnion M ⊆ S := by
    intro k hk
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp hi).1
  have rest : S.filter (fun k => ∀ i, ¬a i ∣ k) = S \ univ.biUnion M := by
    ext k; by_cases hk : k∈S <;> simp [M,hk]
  change (S.filter _).card = n-1
  rw [rest]
  have e := card_sdiff_add_card_eq_card sub
  rw [card_biUnion pairs] at e
  have cs : S.card = L-1 := by simp [S,Nat.card_Ioo]
  have balance : (S \ univ.biUnion M).card + (∑ i, (M i).card) = L-1 := e.trans cs
  have total' : (∑ i, (M i).card) + n = L := total
  omega
