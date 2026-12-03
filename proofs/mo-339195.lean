import OMAStatements.S_mo_339195

open Matrix Finset Set

namespace OMA.X_mo_339195

private noncomputable def detSlope {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i, (∏ j ∈ univ.erase i, M (σ j) j) • D (σ i) i

private theorem deriv_det {n : ℕ} {F : ℝ → Matrix (Fin n) (Fin n) ℂ} {y : ℝ}
    {D : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, HasDerivAt (fun t => F t i j) (D i j) y) :
    HasDerivAt (fun t => (F t).det) (detSlope (F y) D) y := by
  classical
  simp only [Matrix.det_apply',detSlope]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  exact HasDerivAt.fun_finsetProd (fun i _ => h (σ i) i)

private theorem deriv_mul {n : ℕ} {F G : ℝ → Matrix (Fin n) (Fin n) ℂ} {y : ℝ}
    {D E : Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, HasDerivAt (fun t => F t i j) (D i j) y)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (E i j) y) (i j : Fin n) :
    HasDerivAt (fun t => (F t*G t) i j) ((D*G y+F y*E) i j) y := by
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  exact (hF i k).mul (hG k j)

end OMA.X_mo_339195

open OMA.X_mo_339195

theorem OMA.solution : type_of% @OMA.S_mo_339195.main := by
  intro n X A hX y₁ h₁ y₂ h₂
  let T (lam : ℂ) (t : ℝ) := Matrix.scalar (Fin n) lam-X t
  have hT (lam : ℂ) (y : ℝ) (hy : 0 < y) : HasDerivAt (fun t => (T lam t).det) 0 y := by
    let B := A y
    let M := T lam y
    let L (t : ℝ) := (1 : Matrix (Fin n) (Fin n) ℂ) - ((↑(t-y) : ℂ) • B)
    let R (t : ℝ) := (1 : Matrix (Fin n) (Fin n) ℂ) + ((↑(t-y) : ℂ) • B)
    let Y (t : ℝ) := L t * M * R t
    have hLy : L y = 1 := by simp [L]
    have hRy : R y = 1 := by simp [R]
    have hYy : Y y = M := by simp [Y,hLy,hRy]
    have ht : HasDerivAt (fun t : ℝ => (↑(t-y) : ℂ)) 1 y := ((hasDerivAt_id y).sub_const y).ofReal_comp
    have hl (i j : Fin n) : HasDerivAt (fun t => L t i j) ((-B) i j) y := by
      simpa only [L,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,one_mul] using
        (ht.mul_const (B i j)).const_sub ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
    have hr (i j : Fin n) : HasDerivAt (fun t => R t i j) (B i j) y := by
      simpa only [R,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using
        (ht.mul_const (B i j)).const_add ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
    have hM (i j : Fin n) : HasDerivAt (fun _ : ℝ => M i j) ((0 : Matrix (Fin n) (Fin n) ℂ) i j) y :=
      hasDerivAt_const _ _
    have hy' (i j : Fin n) : HasDerivAt (fun t => Y t i j) ((B*X y-X y*B) i j) y := by
      have hh := deriv_mul (deriv_mul hl hM) hr i j
      have hc := (Matrix.scalar_commute (n := Fin n) lam (fun a => Commute.all _ a) B).eq
      have hD : (-B*M+L y*0)*R y+(L y*M)*B = B*X y-X y*B := by
        simp only [hLy,hRy,mul_zero,add_zero,one_mul,mul_one,M,T,neg_mul,mul_sub,sub_mul]
        rw [hc]
        abel
      rw [hD] at hh
      exact hh
    have hx' (i j : Fin n) : HasDerivAt (fun t => T lam t i j) ((B*X y-X y*B) i j) y := by
      simpa only [T,B,Matrix.sub_apply,Matrix.neg_apply,neg_neg] using
        (hX y hy i j).const_sub (Matrix.scalar (Fin n) lam i j)
    have hNeg : detSlope (L y) (-B) = -detSlope (R y) B := by
      simp only [hLy,hRy,detSlope,Matrix.neg_apply,smul_neg,sum_neg_distrib,mul_neg]
    have hyl : HasDerivAt (fun t => (Y t).det) 0 y := by
      have hdL := deriv_det (F := L) (D := -B) hl
      rw [hNeg] at hdL
      have hdR := deriv_det (F := R) (D := B) hr
      have hconst : HasDerivAt (fun _ : ℝ => M.det) 0 y := hasDerivAt_const _ _
      have hzero : -(detSlope (1 : Matrix (Fin n) (Fin n) ℂ) B * M.det) +
          M.det * detSlope 1 B = 0 := by ring
      simpa only [Y,Matrix.det_mul,hLy,hRy,Matrix.det_one,Pi.mul_def,Pi.mul_apply,zero_mul,add_zero,
        one_mul,mul_one,neg_mul,add_neg_cancel,neg_add_cancel,hzero] using (hdL.mul hconst).mul hdR
    have hc := (deriv_det hy').unique hyl
    rw [hYy] at hc
    simpa only [M,hc] using deriv_det hx'
  have he (lam : ℂ) : (X y₁).charpoly.eval lam = (X y₂).charpoly.eval lam := by
    rw [Matrix.eval_charpoly,Matrix.eval_charpoly]
    have hdiff : DifferentiableOn ℝ (fun t => (T lam t).det) (Ioi 0) :=
      fun y hy => (hT lam y hy).differentiableAt.differentiableWithinAt
    have hzero : (Ioi (0:ℝ)).EqOn (deriv (fun t => (T lam t).det)) 0 :=
      fun y hy => (hT lam y hy).deriv
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected hdiff hzero h₁ h₂
  apply Polynomial.eq_of_infinite_eval_eq
  simpa only [he,Set.setOf_true] using (Set.infinite_univ : (univ : Set ℂ).Infinite)
