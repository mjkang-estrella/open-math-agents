import OMAStatements.S_mo_114805

open OMA.S_mo_114805
theorem OMA.solution : type_of% @OMA.S_mo_114805.main := by
  intro A _ _ φ S h₁ free
  let center (x : Fin 2 × A) := (x.1,x.2 - φ x.2 • (1:A))
  let value (p : ℂ × Word A) := p.1 • wordProduct p.2
  have wcons (x : Fin 2 × A) (w : Word A) :
      wordProduct (x::w) = x.2 * wordProduct w := rfl
  have leftSum (x : A) (ps : List (ℂ × Word A)) :
      (ps.map (fun p => p.1 • (x * wordProduct p.2))).sum = x * (ps.map value).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp [value, ih, mul_add, mul_smul_comm]
  have scaleSum (a : ℂ) (ps : List (ℂ × Word A)) :
      (ps.map (fun p => (a*p.1) • wordProduct p.2)).sum = a • (ps.map value).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp [value, ih, smul_add, smul_smul]
  have imageSum (ps : List (ℂ × Word A)) : φ (ps.map value).sum =
      (ps.map fun p => p.1*φ (wordProduct p.2)).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp [value, ih]
  have expand (w : Word A) :
      wordProduct (w.map center) = wordProduct w + ((properTerms φ w).map value).sum := by
    induction w with
    | nil => simp [wordProduct,properTerms]
    | cons x xs ih =>
      simp only [List.map_cons, wcons, ih, properTerms, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, List.sum_cons]
      change (x.2 - φ x.2 • (1:A)) * _ = x.2 * wordProduct xs +
        (((properTerms φ xs).map (fun p => p.1 • (x.2 * wordProduct p.2))).sum +
        ((-φ x.2*1) • wordProduct xs +
          ((properTerms φ xs).map (fun p => (-φ x.2*p.1) • wordProduct p.2)).sum))
      rw [leftSum,scaleSum,sub_mul,mul_add,smul_mul_assoc,one_mul,smul_add]
      simp only [mul_one, neg_smul]
      abel
  refine ⟨?_,?_,?_⟩
  · intro w hne hchain hw
    have hc : φ (wordProduct (w.map center)) = 0 := by
      apply free _ (by simpa using hne)
      · exact (List.isChain_map center).2 hchain
      · intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact ⟨(S q.1).sub_mem (hw _ hq) ((S q.1).smul_mem (S q.1).one_mem _),
          by simp [center,h₁]⟩
    rw [expand, map_add,imageSum] at hc
    exact eq_neg_of_add_eq_zero_left hc
  · intro w
    induction w with
    | nil => simp [properTerms]
    | cons x w ih =>
      intro p hp
      rw [properTerms,List.mem_append] at hp
      rcases hp with h | h
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        simpa using ih q hq
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact (ih _ hq).trans (Nat.lt_succ_self _)
  · intro u v i x y
    simp [wordProduct,List.map_append,List.prod_append,mul_assoc]
