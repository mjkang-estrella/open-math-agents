import OMAStatements.S_mo_171634

open Matrix OMA.S_mo_171634 in
theorem OMA.solution : type_of% @OMA.S_mo_171634.main := by
  classical
  intro n _ U hU
  have conj (x : ZMod n) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    exact AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact Nat.pos_of_ne_zero (NeZero.ne n) : 0 < ringChar (ZMod n)) x
  have gram (a b c d i j : ZMod n) :
      ((weyl a b)ᴴ * weyl c d) i j = if i+a = j+c then ZMod.stdAddChar (-(b*i)+d*j) else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,weyl]
    simp_rw [apply_ite star,star_zero,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    rw [mul_ite,mul_zero,conj,AddChar.map_add_eq_mul]
  have W (a b : ZMod n) : weyl a b ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    change ((weyl a b)ᴴ * weyl a b) i j = _
    rw [gram, Matrix.one_apply]
    by_cases h : i=j
    · subst j; simp
    · simp [h]
  have cancel (A B : Matrix (ZMod n) (ZMod n) ℂ) : (U*A)ᴴ * (U*B) = Aᴴ * B := by
    have h : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, h,one_mul]
  constructor
  · intro p
    exact (Matrix.unitaryGroup (ZMod n) ℂ).mul_mem hU (W _ _)
  · rintro ⟨a,b⟩ ⟨c,d⟩
    rw [cancel]
    change (∑ i, ((weyl a b)ᴴ * weyl c d) i i) = _
    simp only [gram,add_right_inj]
    by_cases h : a=c
    · subst c
      simp only [if_true,Prod.mk.injEq,true_and]
      have eq (i : ZMod n) : -(b*i)+d*i = i*(d-b) := by ring
      simp_rw [eq]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
      by_cases hd : b=d <;> simp [hd,Ne.symm,sub_eq_zero]
    · simp [h]
