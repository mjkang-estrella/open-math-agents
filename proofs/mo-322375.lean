import OMAStatements.S_mo_322375

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_322375.main := by
  classical
  intro X K hK
  let L : Matrix X X (ℝ →L[ℝ] ℝ) := fun x y => K x y • ContinuousLinearMap.id ℝ ℝ
  have sym (x y : X) : K y x = K x y := by simpa using hK.isHermitian.apply x y
  have hL : L.PosSemidef := by
    apply (RKHS.posSemidef_tfae (K:=L)).out 2 0 |>.mp
    constructor
    · apply Matrix.ext
      intro i j
      change star (K j i • ContinuousLinearMap.id ℝ ℝ) = K i j • ContinuousLinearMap.id ℝ ℝ
      simp [star_smul, sym i j,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_id]
    · intro v
      have h := hK.2 v
      simp only [RCLike.re_to_real, L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        real_inner_comm, real_inner_self_eq_norm_sq, Real.inner_apply, smul_eq_mul]
      simpa only [star_trivial, mul_comm, mul_left_comm, mul_assoc, sym] using h
  letI : Fact L.PosSemidef := ⟨hL⟩
  let H := RKHS.OfKernel L
  have sec (x y : X) : RKHS.kerFun H y 1 x = K x y := by
    have h := congrArg (fun A : Matrix X X (ℝ →L[ℝ] ℝ) => A x y 1) (RKHS.OfKernel.kernel_ofKernel (K:=L))
    simpa only [RKHS.kernel_apply,ContinuousLinearMap.comp_apply,RKHS.adjoint_kerFun,L,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one] using h
  refine ⟨H,inferInstance,inferInstance,inferInstance,inferInstance,sec,?_,?_⟩
  · apply top_unique
    rw [← RKHS.kerFun_dense (H:=H)]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro v ⟨x,w,rfl⟩
    -- The scalar-valued range generates every kernel section.
    have hh := (Submodule.span ℝ (Set.range fun x => RKHS.kerFun H x 1)).smul_mem w (Submodule.subset_span (Set.mem_range_self x))
    change RKHS.kerFun H x w ∈ Submodule.span ℝ (Set.range fun x => RKHS.kerFun H x 1)
    simpa only [← map_smul, smul_eq_mul,mul_one] using hh
  · intro m n x y a b
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right, RKHS.kerFun_inner, sec, Real.inner_apply]
    ring
