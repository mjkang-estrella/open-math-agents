import OMAStatements.S_mo_474708

open MeasureTheory OMA.S_mo_474708

namespace OMA.X_mo_474708

private theorem conv (a b x z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ y : ℝ, heatKernel a (x-y) * heatKernel b (y-z) = heatKernel (a+b) (x-z) := by
  let k := (a+b)/(4*a*b)
  let m := (b*x+a*z)/(a+b)
  have hk : 0 < k := by dsimp [k]; positivity
  have he (y : ℝ) : -(x-y)^2/(4*a) + -(y-z)^2/(4*b) =
      -k*(y-m)^2 + -(x-z)^2/(4*(a+b)) := by
    dsimp [k,m]
    field_simp
    <;> ring
  let A := 1/Real.sqrt (4*Real.pi*a)
  let B := 1/Real.sqrt (4*Real.pi*b)
  let C := Real.exp (-(x-z)^2/(4*(a+b)))
  have hp (y : ℝ) : heatKernel a (x-y) * heatKernel b (y-z) =
      (A*B*C) * Real.exp (-k*(y-m)^2) := by
    unfold heatKernel
    change A * Real.exp (-(x-y)^2/(4*a)) * (B * Real.exp (-(y-z)^2/(4*b))) = _
    rw [show A * Real.exp (-(x-y)^2/(4*a)) * (B * Real.exp (-(y-z)^2/(4*b))) =
      A*B*(Real.exp (-(x-y)^2/(4*a))*Real.exp (-(y-z)^2/(4*b))) by ring,
      ← Real.exp_add, he, Real.exp_add]
    dsimp [C]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  have hs : ∫ y : ℝ, Real.exp (-k*(y-m)^2) = Real.sqrt (Real.pi/k) := by
    calc
      _ = ∫ y : ℝ, Real.exp (-k*y^2) := by
        simpa only [sub_eq_add_neg] using
          (integral_add_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-k*y^2)) (-m))
      _ = _ := integral_gaussian k
  rw [hs]
  change A*B*C*Real.sqrt (Real.pi/k) = (1/Real.sqrt (4*Real.pi*(a+b)))*C
  suffices heq : A*B*Real.sqrt (Real.pi/k) = 1/Real.sqrt (4*Real.pi*(a+b)) by
    calc
      _ = (A*B*Real.sqrt (Real.pi/k))*C := by ring
      _ = _ := by rw [heq]
  apply (sq_eq_sq₀ (by dsimp [A,B]; positivity) (by positivity)).mp
  simp only [mul_pow,div_pow,one_pow,A,B, Real.sq_sqrt (by positivity : 0 ≤ 4*Real.pi*a),
    Real.sq_sqrt (by positivity : 0 ≤ 4*Real.pi*b),
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi/k),
    Real.sq_sqrt (by positivity : 0 ≤ 4*Real.pi*(a+b))]
  dsimp [k]
  field_simp
  <;> ring

end OMA.X_mo_474708

open OMA.X_mo_474708 in
theorem OMA.solution : type_of% @OMA.S_mo_474708.main := by
  constructor
  · exact conv
  · intro a b x z ha hb
    have h (y : ℝ) : heatKernel b (z-y) = heatKernel b (y-z) := by
      unfold heatKernel
      rw [show (z-y)^2=(y-z)^2 by ring]
    simp_rw [h]
    exact conv a b x z ha hb
