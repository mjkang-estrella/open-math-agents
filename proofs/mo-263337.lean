import OMAStatements.S_mo_263337

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_263337.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _
  let A := C(X, ℂ)
  let Q := H ⧸ LinearMap.ker T
  let e : Q ≃ₗ[A] LinearMap.range T := T.quotKerEquivRange
  let n : NormedAddCommGroup Q := NormedAddCommGroup.induced _ _
    e.toAddEquiv.toAddMonoidHom e.injective
  letI : NormedAddCommGroup Q := n
  letI : Module ℂ Q := Module.compHom Q (algebraMap ℂ A)
  have hz (z : ℂ) (x : Q) : e (z • x) = z • e x := by
    change e ((algebraMap ℂ A z) • x) = _
    rw [map_smul, IsScalarTower.algebraMap_smul]
  let cstar : CStarModule A Q := {
    inner x y := inner A (e x) (e y)
    inner_add_right := by intros; rw [map_add, CStarModule.inner_add_right]
    inner_self_nonneg := CStarModule.inner_self_nonneg
    inner_self := by
      intro x
      simp only [CStarModule.inner_self, map_eq_zero_iff e e.injective]
    inner_op_smul_right := by intros; rw [map_smul, CStarModule.inner_op_smul_right]
    inner_smul_right_complex := by intros; rw [hz, CStarModule.inner_smul_right_complex]
    star_inner x y := CStarModule.star_inner (e x) (e y)
    norm_eq_sqrt_norm_inner_self x := CStarModule.norm_eq_sqrt_norm_inner_self (e x) }
  have hIso : Isometry e := fun _ _ => rfl
  let iso : Q ≃ᵢ LinearMap.range T := ⟨e.toEquiv, hIso⟩
  refine ⟨e, n, cstar, ?_, fun _ _ => rfl, hIso, iso.completeSpace_iff.mpr inferInstance⟩
  intro x
  exact T.quotKerEquivRange_apply_mk x
