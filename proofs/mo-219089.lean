import OMAStatements.S_mo_219089

open OMA.S_mo_219089

theorem OMA.solution : type_of% @OMA.S_mo_219089.main := by
  intro n k _ _ p
  let s := indexShift n k
  refine ⟨{
    toFun := fun q => ⟨q.val * s, ?_⟩
    invFun := fun r => ⟨r.val * s⁻¹, ?_⟩
    left_inv := fun q => Subtype.ext (by change q.val * s * s⁻¹ = q.val; simp)
    right_inv := fun r => Subtype.ext (by change r.val * s⁻¹ * s = r.val; simp)
  }, fun _ => rfl, fun _ => rfl⟩
  · have h : q.val * s * q.val = p := q.property
    change (q.val * s) ^ 2 = p * s
    calc
      _ = (q.val * s * q.val) * s := by simp only [pow_two, mul_assoc]
      _ = p * s := congrArg (fun t => t * s) h
  · have h : r.val ^ 2 = p * s := r.property
    change r.val * s⁻¹ * s * (r.val * s⁻¹) = p
    calc
      _ = r.val ^ 2 * s⁻¹ := by simp [pow_two, mul_assoc]
      _ = p := by rw [h]; simp
