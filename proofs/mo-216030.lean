import OMAStatements.S_mo_216030

open OMA.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  classical
  intro α N _
  let G := (ZMod α)ˣ
  let S := smallResidueUnits α N
  let e₁ : {x : G × G // (x.1 * x.2)⁻¹ ∈ S} ≃ G × S :=
    { toFun := fun x => (x.val.1, ⟨(x.val.1 * x.val.2)⁻¹, x.property⟩)
      invFun := fun x => ⟨(x.1, x.1⁻¹ * (x.2.val)⁻¹), by
        change (x.1 * (x.1⁻¹ * (x.2.val)⁻¹))⁻¹ ∈ S
        rw [mul_inv_cancel_left, inv_inv]
        exact x.2.property⟩
      left_inv := fun x => by
        rcases x with ⟨⟨u, v⟩, huv⟩
        apply Subtype.ext
        change (u, u⁻¹ * ((u * v)⁻¹)⁻¹) = (u, v)
        rw [inv_inv, inv_mul_cancel_left]
      right_inv := fun x => by
        rcases x with ⟨a, c⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (a * (a⁻¹ * c.val⁻¹))⁻¹ = c.val
          rw [mul_inv_cancel_left, inv_inv] }
  let e₂ : {x : G × G // x.1⁻¹ * x.2 ∈ S} ≃ G × S :=
    { toFun := fun x => (x.val.1, ⟨x.val.1⁻¹ * x.val.2, x.property⟩)
      invFun := fun x => ⟨(x.1, x.1 * x.2.val), by
        change x.1⁻¹ * (x.1 * x.2.val) ∈ S
        rw [inv_mul_cancel_left]
        exact x.2.property⟩
      left_inv := fun x => by
        rcases x with ⟨⟨u, v⟩, huv⟩
        apply Subtype.ext
        change (u, u * (u⁻¹ * v)) = (u, v)
        rw [mul_inv_cancel_left]
      right_inv := fun x => by
        rcases x with ⟨a, c⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change a⁻¹ * (a * c.val) = c.val
          rw [inv_mul_cancel_left] }
  exact ⟨by simpa [G, S] using Fintype.card_congr e₁,
    by simpa [G, S] using Fintype.card_congr e₂⟩
