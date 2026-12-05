import OMAStatements.S_mo_363141

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363141.main) := by
  classical
  intro H
  let p (i : Fin 4) (_ : Fin 1) : ℝ := if i = 0 then 1 else if i = 1 then -1 else if i = 2 then 7 else -7
  let q (i : Fin 4) (j : Fin 1) : ℝ := 2 * p i j
  let S : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => 1/10
  let T : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => 1/20
  have sp (v : Fin 4 → Fin 1 → ℝ) (h : v 0 0 ≠ 0) :
      Submodule.span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = (x 0 / v 0 0) • v 0 := by
      funext j
      fin_cases j
      simp [h]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
  have e20 : (2:Fin 4) ≠ 0 := by decide
  have e21 : (2:Fin 4) ≠ 1 := by decide
  have e30 : (3:Fin 4) ≠ 0 := by decide
  have e31 : (3:Fin 4) ≠ 1 := by decide
  have e32 : (3:Fin 4) ≠ 2 := by decide
  have hdet : (∑ i, vecMulVec (S.mulVec (p i)) (T.mulVec (q i))).det = 1 := by
    norm_num [det_fin_one, e20,e21,e30,e31,e32,Fin.sum_univ_four, S,T,p,q,vecMulVec,mulVec,dotProduct]
  obtain ⟨X,_,hx,he⟩ := H 1 4 p q S T
    (by ext j; norm_num [p,e20,e21,e30,e31,e32,Fin.sum_univ_four])
    (by ext j; norm_num [q,p,e20,e21,e30,e31,e32,Fin.sum_univ_four])
    (sp p (by norm_num [p])) (sp q (by norm_num [p,q]))
    (posDef_diagonal_iff.mpr (by intro j; norm_num))
    (posDef_diagonal_iff.mpr (by intro j; norm_num))
    (by ext i j; fin_cases i; fin_cases j; norm_num [S,p,mul_apply,vecMulVec,e20,e21,e30,e31,e32,Fin.sum_univ_four])
    (by ext i j; fin_cases i; fin_cases j; norm_num [T,q,p,mul_apply,vecMulVec,e20,e21,e30,e31,e32,Fin.sum_univ_four])
    (Or.inl hdet)
  rw [hdet,det_fin_one] at hx
  have hh := congrFun (he 0) 0
  norm_num [mulVec,dotProduct,p,q,hx] at hh
