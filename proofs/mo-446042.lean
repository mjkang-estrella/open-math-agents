import OMAStatements.S_mo_446042

open OMA.S_mo_446042 Finset Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_446042.main := by
  intro G _ _ α _
  classical
  let n := Fintype.card G
  let p (g : G) : ℂ[X] := X ^ n - C ((∏ h, α g h : ℂˣ) : ℂ)
  have hp (g : G) : p g ≠ 0 := X_pow_sub_C_ne_zero Fintype.card_pos _
  refine ⟨?_, ?_⟩
  · have hf (g : G) : {u : ℂˣ | u ^ n = ∏ h, α g h}.Finite := by
      apply ((p g).rootSet_finite ℂ).preimage (f := fun u : ℂˣ => (u : ℂ)) Units.val_injective.injOn |>.subset
      intro u hu
      change (u : ℂ) ∈ (p g).rootSet ℂ
      apply (mem_rootSet_of_ne (hp g)).mpr
      have h := congrArg (fun u : ℂˣ => (u : ℂ)) hu
      change aeval (u : ℂ) (X ^ n - C ((∏ h, α g h : ℂˣ) : ℂ)) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
      simpa only [Units.val_pow_eq_pow_val, Algebra.algebraMap_self, RingHom.id_apply] using h
    exact Set.Finite.pi' hf
  · constructor
    · rintro ⟨b,hb⟩
      refine ⟨b, ?_, hb⟩
      intro g
      calc
        b g ^ Fintype.card G = b g ^ Fintype.card G * (∏ h, b h) / (∏ h, b (g*h)) := by
          have he : (∏ h, b (g*h)) = ∏ h, b h := by simpa only [Equiv.coe_mulLeft] using Equiv.prod_comp (Equiv.mulLeft g) b
          rw [he, mul_div_cancel_right]
        _ = ∏ h, (b g * b h / b (g*h)) := by
          rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ]
        _ = ∏ h, α g h := prod_congr rfl (fun h _ => (hb g h).symm)
    · rintro ⟨b, _, hb⟩
      exact ⟨b,hb⟩
