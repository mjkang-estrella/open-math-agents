import OMAStatements.S_mo_303241

open OMA.S_mo_303241 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_303241.main := by
  constructor
  · intro x u v hu hv
    have hu' : u 2 = x 1 * u 0 := sub_eq_zero.mp hu
    have hv' : v 2 = x 1 * v 0 := sub_eq_zero.mp hv
    unfold Omega
    rw [hu', hv']
    ring
  · intro U hU f hf hEq
    let e (i : Fin 3) : V := Pi.single i (1 : ℝ)
    let p (i : Fin 3) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let D (v x : V) := fderiv ℝ f x v
    let H x := fderiv ℝ (fderiv ℝ f) x
    have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
    have hzero (g : V → ℝ) (hg : ∀ x ∈ U, g x = 0) (x : V) (hx : x ∈ U) :
        fderiv ℝ g x = 0 := by
      have he : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hg y hy
      rw [he.fderiv_eq]
      exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    have hD (x : V) (hx : x ∈ U) (v : V) : HasFDerivAt (D v) ((H x).flip v) x := by
      have hd := (hf' x hx).contDiffAt (hU.mem_nhds hx)
      have h := (hd.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
    have hsym (x : V) (hx : x ∈ U) (u v : V) : H x u v = H x v u :=
      ((hf x hx).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) u v
    have hdf (x : V) (hx : x ∈ U) : HasFDerivAt f (fderiv ℝ f x) x :=
      ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hz₁ (x : V) (hx : x ∈ U) : D (e 1) x = 0 := by
      have h := hEq x hx (e 1) (by simp [alpha, e])
      simpa [omega, D, e] using h
    have hrel (x : V) (hx : x ∈ U) :
        D (e 0) x + x 1 * D (e 2) x + x 2 * f x = 0 := by
      have h := hEq x hx (e 0 + x 1 • e 2) (by simp [alpha, e, Pi.smul_apply])
      simpa [omega, D, e, Pi.smul_apply, smul_eq_mul] using h
    have hH₁ (x : V) (hx : x ∈ U) (v : V) : H x (e 1) v = 0 := by
      rw [hsym x hx]
      have he := (hD x hx (e 1)).fderiv.symm.trans (hzero _ hz₁ x hx)
      exact DFunLike.congr_fun he v
    have hz₂ (x : V) (hx : x ∈ U) : D (e 2) x = 0 := by
      let G (y : V) := D (e 0) y + y 1 * D (e 2) y + y 2 * f y
      have hd := ((hD x hx (e 0)).add ((p 1).hasFDerivAt.mul (hD x hx (e 2)))).add
        ((p 2).hasFDerivAt.mul (hdf x hx))
      have h := DFunLike.congr_fun (hd.fderiv.symm.trans (hzero G hrel x hx)) (e 1)
      change H x (e 1) (e 0) + (x 1 * H x (e 1) (e 2) + D (e 2) x * (e 1) 1) +
        (x 2 * D (e 1) x + f x * (e 1) 2) = 0 at h
      simpa [hH₁ x hx, hz₁ x hx, e] using h
    have hrel' (x : V) (hx : x ∈ U) : D (e 0) x + x 2 * f x = 0 := by
      have h := hrel x hx
      rwa [hz₂ x hx, mul_zero, add_zero] at h
    intro x hx
    have hH₂ (v : V) : H x (e 2) v = 0 := by
      rw [hsym x hx]
      have he := (hD x hx (e 2)).fderiv.symm.trans (hzero _ hz₂ x hx)
      exact DFunLike.congr_fun he v
    let G (y : V) := D (e 0) y + y 2 * f y
    have hd := (hD x hx (e 0)).add ((p 2).hasFDerivAt.mul (hdf x hx))
    have h := DFunLike.congr_fun (hd.fderiv.symm.trans (hzero G hrel' x hx)) (e 2)
    change H x (e 2) (e 0) + (x 2 * D (e 2) x + f x * (e 2) 2) = 0 at h
    simpa [hH₂, hz₂ x hx, e] using h
