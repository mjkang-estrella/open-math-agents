import OMAStatements.S_mo_77390

open OMA.S_mo_77390 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_77390.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n M q z hM ⟨hz,_,hr⟩
    have hr' : OMA.S_mo_77390.residual M q z = 0 := funext fun i => hr i (by simp)
    simp [IsSolution,hr',hz]
  · apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [exampleMatrix,Matrix.conjTranspose_apply]
    · intro x hx
      let a := x 0
      let b := x 1
      let c := x 2
      let u := a+(13:ℝ)/30*b+(37:ℝ)/60*c
      let v := b+(389:ℝ)/742*c
      have he : star x ⬝ᵥ (exampleMatrix *ᵥ x) =
          60*u^2+(371:ℝ)/15*v^2+(143:ℝ)/371*c^2 := by
        simp [exampleMatrix,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail,Matrix.vec3_dotProduct,
          u,v,a,b,c,Pi.star_apply]
        ring
      rw [he]
      by_contra! hn
      have hc : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg c])
      have hv : v = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg c])
      have hu : u = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg c])
      have hb : b = 0 := by simpa [v,hc] using hv
      have ha : a = 0 := by simpa [u,hb,hc] using hu
      apply hx
      funext i
      fin_cases i <;> first | exact ha | exact hb | exact hc
  · have he : OMA.S_mo_77390.residual exampleMatrix exampleOffset examplePrimal = ![(46:ℝ)/239,0,0] := by
      funext i
      fin_cases i <;> norm_num [OMA.S_mo_77390.residual,exampleMatrix,exampleOffset,examplePrimal,
        Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
      · change (26:ℝ)/239 + 7/239*37 - 1 = 46/239
        norm_num
      · change (36:ℝ)/239 + 7/239*29 - 1 = 0
        norm_num
      · change (29:ℝ)/239 + 7/239*30 - 1 = 0
        norm_num
    unfold IsSolution
    rw [he]
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [examplePrimal]
    · intro i
      fin_cases i <;> norm_num
    · norm_num [examplePrimal,Matrix.vecHead,Matrix.vecTail]
  · rintro ⟨z,hz,_,hr⟩
    have H (i : Fin 3) : OMA.S_mo_77390.residual exampleMatrix exampleOffset z i = 0 := hr i (by simp)
    have h0 := H 0
    have h1 := H 1
    have h2 := H 2
    norm_num [OMA.S_mo_77390.residual,exampleMatrix,exampleOffset,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail,
      show (2:Fin 3) = (0:Fin 1).succ.succ by decide] at h0 h1 h2
    change 37*z 0 + (29*z 1 + 30*z 2) + -1 = 0 at h2
    have e : z 0 = -(23:ℝ)/286 := by linarith
    linarith [hz 0]
