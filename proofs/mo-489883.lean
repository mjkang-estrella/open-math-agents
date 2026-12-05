import OMAStatements.S_mo_489883

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_489883.main := by
  intro C _ _ ι M _ _
  dsimp only
  let rows : ((∏ᶜ fun _ : ι => M) ⟶ (∏ᶜ fun _ : ι => M)) ≃+
      (ι → ((∏ᶜ fun _ : ι => M) ⟶ M)) :=
    { toFun := fun a i => a ≫ Pi.π _ i
      invFun := Pi.lift
      left_inv := fun a => by ext i; simp
      right_inv := fun r => by funext i; simp
      map_add' := fun a b => by funext i; simp }
  let cols : ((∐ fun _ : ι => M) ⟶ (∐ fun _ : ι => M)) ≃+
      (ι → (M ⟶ (∐ fun _ : ι => M))) :=
    { toFun := fun a i => Sigma.ι (fun _ : ι => M) i ≫ a
      invFun := Sigma.desc
      left_inv := fun a => by ext i; simp
      right_inv := fun r => by funext i; simp
      map_add' := fun a b => by funext i; simp }
  refine ⟨rows, cols, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro a b i
    have h : Pi.lift (rows a) = a := rows.left_inv a
    rw [h]
    exact Category.assoc _ _ _
  · intro a b i
    have h : Sigma.desc (cols b) = b := cols.left_inv b
    rw [h]
    exact (Category.assoc _ _ _).symm
