import OMAStatements.S_mo_480436

open OMA.S_mo_480436

private lemma at_two {α : Type} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 2 = c := rfl
private lemma at_three {α : Type} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 3 = d := rfl

private noncomputable def rot : Vec 2 ≃ₗ[ℝ] Vec 2 where
  toFun := J2 0
  invFun v := ![v 1,-v 0]
  left_inv v := by ext i; fin_cases i <;> simp [J2]
  right_inv v := by ext i; fin_cases i <;> simp [J2]
  map_add' x y := by ext i; fin_cases i <;> simp [J2,add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [J2]

theorem OMA.solution : type_of% @OMA.S_mo_480436.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p v
    ext i; fin_cases i <;> simp [J4,at_two,at_three] <;> ring
  · intro h
    let e0 : Vec 4 := ![1,0,0,0]
    let e1 : Vec 4 := ![0,1,0,0]
    let e2 : Vec 4 := ![0,0,1,0]
    let e3 : Vec 4 := ![0,0,0,1]
    let L : Vec 4 →L[ℝ] Vec 4 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight e0
    have hx : (fun p => J4 p e0) = (fun _ => e1) := by
      funext p i; fin_cases i <;> simp [J4,e0,e1,at_two,at_three]
    have hy : (fun p => J4 p e2) = (fun p => L p + e3) := by
      funext p i; fin_cases i <;> simp [J4,L,e0,e2,e3,at_two,at_three]
    have hd : fderiv ℝ (fun p => L p + e3) 0 = L := (L.hasFDerivAt.add_const e3).fderiv
    have he := h (fun _ => e0) (fun _ => e2) 0
    unfold nijenhuis lieBracket at he
    rw [hx,hy,hd] at he
    have hz := congrFun he 1
    norm_num [J4,L,e0,e1,e2,e3,at_two,at_three] at hz
  · intro p _ v hv
    rcases hv with ⟨h2,h3⟩
    simp [TangentToN,J4,at_two,at_three,h2,h3] at *
  · intro p _ v hv
    rcases hv with ⟨h2,h3⟩
    ext i; fin_cases i <;> simp [J4,at_two,at_three,h2,h3] at *
  · intro X Y p
    let e := rot.toContinuousLinearEquiv
    have e2 (v : Vec 2) : e (e v) = -v := by
      ext i; fin_cases i <;> simp [e,rot,J2]
    have diff (Z : Vec 2 → Vec 2) :
        fderiv ℝ (fun q => J2 q (Z q)) p = (e : Vec 2 →L[ℝ] Vec 2).comp (fderiv ℝ Z p) :=
      e.comp_fderiv
    unfold nijenhuis lieBracket
    rw [diff X,diff Y]
    change e ((fderiv ℝ Y p) (e (X p))) - e ((fderiv ℝ X p) (e (Y p))) -
      e ((fderiv ℝ Y p) (e (X p)) - e ((fderiv ℝ X p) (Y p))) -
      e (e ((fderiv ℝ Y p) (X p)) - (fderiv ℝ X p) (e (Y p))) -
      ((fderiv ℝ Y p) (X p) - (fderiv ℝ X p) (Y p)) = 0
    simp only [map_sub,e2]
    abel

