import OMAStatements.S_mo_328171

open OMA.S_mo_328171 in
theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  have stable (e β : MulAut G) (h : β ∈ absCentralAut G) : e*β*e⁻¹ ∈ absCentralAut G := by
    intro g
    let x := e.symm g
    have he : e x = g := e.apply_symm_apply g
    have ep : g⁻¹ * (e*β*e⁻¹) g = x⁻¹*β x := by
      change g⁻¹ * e (β x) = _
      rw [← he,← map_inv,← map_mul]
      exact h x e
    rw [ep]; exact h x
  constructor
  · apply Subgroup.characteristic_iff_le_comap.mpr
    intro e
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨g,α,hα,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨e g,e*α*e⁻¹,?_,?_⟩
    · intro β hβ
      have hh := hα (e⁻¹*β*e) (by simpa using stable e⁻¹ β hβ)
      calc
        e*α*e⁻¹*β = e*(α*(e⁻¹*β*e))*e⁻¹ := by group
        _ = _ := by rw [hh]; group
    · change e (g⁻¹ * α g) = (e g)⁻¹ * e (α (e.symm (e g)))
      simp
  · apply Subgroup.commutator_le.mpr
    intro u _ v _
    apply Subgroup.subset_closure
    refine ⟨u⁻¹,MulAut.conj v,?_,?_⟩
    · intro β hβ
      ext x
      change v * β x * v⁻¹ = β (v*x*v⁻¹)
      let z := v⁻¹*β v
      have hz : β v = v*z := by dsimp [z]; group
      have fix := hβ v (MulAut.conj (β x))
      change β x * z * (β x)⁻¹ = z at fix
      have comm : β x * z = z * β x := by
        simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (· * β x) fix
      rw [map_mul,map_mul,map_inv,hz,mul_inv_rev]
      calc
        _ = v*(β x*z)*z⁻¹*v⁻¹ := by group
        _ = _ := by rw [comm]; group
    · change u*v*u⁻¹*v⁻¹ = (u⁻¹)⁻¹*(v*u⁻¹*v⁻¹)
      group
