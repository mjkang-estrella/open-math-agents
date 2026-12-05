import OMAStatements.S_mo_471778

open Matrix QuaternionAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_471778.main := by
  intro F _ a b p r htwo ha hb hn
  subst b
  let f (q : QuaternionAlgebra F a 0 (p^2-a*r^2)) : Matrix (Fin 2) (Fin 2) F :=
    !![q.re + p*q.imJ + a*r*q.imK, a*q.imI-a*r*q.imJ-a*p*q.imK;
       q.imI+r*q.imJ+p*q.imK,q.re-p*q.imJ-a*r*q.imK]
  let g (M : Matrix (Fin 2) (Fin 2) F) : QuaternionAlgebra F a 0 (p^2-a*r^2) :=
    let d := (M 0 0 - M 1 1)/2
    let e := (M 1 0 - M 0 1/a)/2
    ⟨(M 0 0+M 1 1)/2,(M 1 0 + M 0 1/a)/2,(p*d-a*r*e)/(p^2-a*r^2),
      (-r*d+p*e)/(p^2-a*r^2)⟩
  let e : QuaternionAlgebra F a 0 (p^2-a*r^2) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F := {
    toFun := f
    invFun := g
    left_inv q := by
      apply QuaternionAlgebra.ext <;> simp [f,g] <;> field_simp [htwo,ha,hb] <;> ring_nf
      all_goals field_simp [show -(r^2*a)+p^2 ≠ 0 by convert hb using 1 <;> ring] <;> ring
    right_inv M := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f,g] <;> field_simp [htwo,ha,hb] <;> ring
    map_add' q v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f] <;> ring
    map_mul' q v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
    commutes' c := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f,QuaternionAlgebra.algebraMap_eq,Matrix.algebraMap_eq_diagonal] }
  refine ⟨e,?_,?_⟩ <;> change f _ = _ <;> simp [f]
