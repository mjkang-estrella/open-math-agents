import OMAStatements.S_mo_466096

namespace OMA.X_mo_466096
open OMA.S_mo_466096 Set MeasureTheory Filter Polynomial
open scoped Topology Interval
noncomputable section

abbrev α : ℝ := 3/4

theorem floor_alpha : ⌊α⁻¹⌋₊ = 1 := by norm_num [α, Nat.floor_eq_iff]

def vel (b : ℝ) : Vel 2 := fun t => ![1,b * Real.cos (b*t)]

theorem vel_cont (b : ℝ) : Continuous (vel b) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [vel] <;> fun_prop

theorem cont_speed {d} (v : Vel d) (hv : Continuous v) :
    Continuous (fun r => speed (v r)) := by
  apply Real.continuous_sqrt.comp
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).pow 2

theorem coord_bound {d} (v : Fin d → ℝ) (i) : |v i| ≤ speed v := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem speed_two (a b : ℝ) : speed ![a,b] ≤ |a| + |b| := by
  unfold speed
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
    nlinarith [sq_abs a,sq_abs b,mul_nonneg (abs_nonneg a) (abs_nonneg b)]

theorem cos_integral (b s t : ℝ) :
    (∫ r in s..t, b * Real.cos (b*r)) = Real.sin (b*t) - Real.sin (b*s) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    simpa [Function.comp_def,mul_comm] using ((hasDerivAt_id x).const_mul b).sin
  · apply Continuous.intervalIntegrable
    fun_prop

theorem unit_power {v : ℝ} (hv : 0 ≤ v) (h : v ≤ 1) : v ≤ v^α := by
  simpa using Real.rpow_le_rpow_of_exponent_ge' hv h (by norm_num [α] : 0 ≤ α) (show α ≤ 1 by norm_num [α])

theorem sin_diff (b s t : ℝ) (hb : 0 ≤ b) (hst : s ≤ t) :
    |Real.sin (b*t)-Real.sin (b*s)| ≤ 2*(b*(t-s))^α := by
  have hz : 0 ≤ b*(t-s) := mul_nonneg hb (sub_nonneg.mpr hst)
  by_cases h : b*(t-s) ≤ 1
  · have h' := Real.abs_sin_sub_sin_le (b*t) (b*s)
    rw [← mul_sub, abs_of_nonneg hz] at h'
    linarith [unit_power hz h,Real.rpow_nonneg hz α]
  · have h1 : 1 ≤ (b*(t-s))^α := Real.one_le_rpow (by linarith) (by norm_num [α])
    have := Real.sin_le_one (b*t)
    have := Real.neg_one_le_sin (b*t)
    have := Real.sin_le_one (b*s)
    have := Real.neg_one_le_sin (b*s)
    rw [abs_le]
    constructor <;> linarith

theorem base_bound (b : ℝ) (hb : 0 ≤ b) :
    HolderBound 1 α (1+2*b^α) (signature (vel b)) := by
  intro s t hs hst ht ε hε
  let u := t-s
  let y := Real.sin (b*t)-Real.sin (b*s)
  refine ⟨fun _ => ![u,y],continuous_const,?_,?_⟩
  · simp only [intervalIntegral.integral_const,sub_zero,one_smul]
    have hu : 0 ≤ u := sub_nonneg.mpr hst
    have hsin := sin_diff b s t hb hst
    rw [Real.mul_rpow hb hu] at hsin
    have he := speed_two u y
    rw [abs_of_nonneg hu] at he
    dsimp [u,y] at *
    nlinarith [unit_power (sub_nonneg.mpr hst) (by linarith : t-s ≤ 1)]
  · intro w hw
    cases w with
    | nil => rfl
    | cons i w =>
      cases w with
      | cons j w => simp at hw
      | nil =>
        fin_cases i
        · simp [signature,vel,u]
        · simp [signature,vel,y,cos_integral]

def posx (v : Vel 2) (t : ℝ) := ∫ r in (0 : ℝ)..t, v r 0

theorem cv (v : Vel 2) (hv : Continuous v) (i : Fin 2) : Continuous (fun r => v r i) :=
  (continuous_apply i).comp hv

theorem dpos (v : Vel 2) (hv : Continuous v) (t : ℝ) : HasDerivAt (posx v) (v t 0) t := by
  let h := cv v hv 0
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem pos_cont (v : Vel 2) (hv : Continuous v) : Continuous (posx v) :=
  continuous_iff_continuousAt.mpr fun t => (dpos v hv t).continuousAt

theorem power_sig (v : Vel 2) (hv : Continuous v) (k : ℕ) (t : ℝ) :
    posx v t ^ k = (k.factorial : ℝ) * signature v 0 t (List.replicate k 0) := by
  induction k generalizing t with
  | zero => simp [signature]
  | succ k ih =>
    have hc := pos_cont v hv
    have hvc := cv v hv 0
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun x _ => (dpos v hv x).pow (k+1))
      (((continuous_const.mul (hc.pow k)).mul hvc).intervalIntegrable _ _)
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply] at H
    rw [show posx v 0 = 0 by simp [posx],zero_pow (by omega : k+1 ≠ 0),sub_zero] at H
    rw [← H,List.replicate_succ,signature,Nat.factorial_succ,Nat.cast_mul]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [ih x]
    push_cast
    ring

def test (p : ℝ[X]) (v : Vel 2) :=
  ∫ r in (0:ℝ)..1, p.eval (posx v r) * v r 1

theorem test_expansion (p : ℝ[X]) (v : Vel 2) (hv : Continuous v) :
    test p v = ∑ k ∈ Finset.range (p.natDegree+1),
      (p.coeff k * k.factorial) * signature v 0 1 (1 :: List.replicate k 0) := by
  unfold test
  simp_rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun k r => p.coeff k * posx v r ^ k * v r 1) (fun k _ =>
    (((continuous_const.mul ((pos_cont v hv).pow k)).mul (cv v hv 1)).intervalIntegrable _ _))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [signature, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [power_sig v hv]
  ring

theorem pos_bound (v : Vel 2) (hv : Continuous v) {r : ℝ} (hr : r ∈ Icc 0 1) :
    |posx v r| ≤ ∫ t in (0:ℝ)..1, speed (v t) := by
  calc
    _ ≤ ∫ t in (0:ℝ)..r, |v t 0| := intervalIntegral.abs_integral_le_integral_abs hr.1
    _ ≤ ∫ t in (0:ℝ)..r, speed (v t) := intervalIntegral.integral_mono_on hr.1
      ((cv v hv 0).abs.intervalIntegrable _ _) ((cont_speed v hv).intervalIntegrable _ _)
      (fun t _ => coord_bound _ 0)
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ((cont_speed v hv).intervalIntegrable _ _)

theorem pos_vel (b r : ℝ) : posx (vel b) r = r := by simp [posx,vel]

theorem test_upper (p : ℝ[X]) (v : Vel 2) (hv : Continuous v) {R : ℝ}
    (hR : (∫ t in (0:ℝ)..1, speed (v t)) ≤ R)
    (hp : ∀ x ∈ Icc (-R) R, |p.eval x| ≤ 2) : test p v ≤ 2*R := by
  have hpcont : Continuous (fun t => p.eval (posx v t)) :=
    p.continuous.comp (pos_cont v hv)
  calc
    _ ≤ ∫ t in (0:ℝ)..1, 2*speed (v t) := by
      apply intervalIntegral.integral_mono_on zero_le_one ((hpcont.mul (cv v hv 1)).intervalIntegrable _ _)
        ((continuous_const.mul (cont_speed v hv)).intervalIntegrable _ _)
      intro x hx
      have hh := abs_le.mp ((pos_bound v hv hx).trans hR)
      change p.eval (posx v x)*v x 1 ≤ 2*speed (v x)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hp _ hh) (coord_bound _ _) (abs_nonneg _) (by norm_num))
    _ = 2*(∫ t in (0:ℝ)..1, speed (v t)) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by linarith

theorem energy (b : ℝ) :
    b/2-1/2 ≤ ∫ t in (0:ℝ)..1, b*(Real.cos (b*t))^2 := by
  rw [intervalIntegral.integral_const_mul]
  have hh := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t => (Real.cos t)^2) b
  simp only [smul_eq_mul,mul_zero,mul_one] at hh
  rw [hh,integral_cos_sq]
  have hprod : |Real.cos b * Real.sin b| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one b) (Real.abs_sin_le_one b) (abs_nonneg _) zero_le_one
  simp only [Real.cos_zero,Real.sin_zero,mul_zero,sub_zero]
  linarith [(abs_le.mp hprod).1]

theorem test_lower (p : ℝ[X]) (b : ℝ) (hb : 0 ≤ b)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, |p.eval t - Real.cos (b*t)| ≤ 1/4) :
    b/4-1/2 ≤ test p (vel b) := by
  have h := energy b
  have hh : (∫ t in (0:ℝ)..1, b*(Real.cos (b*t))^2 - b/4) ≤ test p (vel b) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply Continuous.intervalIntegrable; fun_prop
    · simp only [pos_vel,vel,Matrix.cons_val_one]
      apply (p.continuous.mul _).intervalIntegrable
      fun_prop
    · intro t ht
      simp only [pos_vel,vel,Matrix.cons_val_one]
      have hv : |(p.eval t - Real.cos (b*t))*Real.cos (b*t)| ≤ 1/4 := by
        rw [abs_mul]
        simpa using mul_le_mul (hp _ ht) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/4)
      change b*Real.cos (b*t)^2-b/4 ≤ p.eval t*(b*Real.cos (b*t))
      nlinarith [mul_nonneg hb (show 0 ≤ (p.eval t - Real.cos (b*t))*Real.cos (b*t)+1/4 by linarith [(abs_le.mp hv).1])]
  rw [intervalIntegral.integral_sub] at hh
  · simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hh
    linarith
  · apply Continuous.intervalIntegrable; fun_prop
  · exact intervalIntegrable_const

end
end OMA.X_mo_466096

open OMA.S_mo_466096 OMA.X_mo_466096 Set Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466096.main) := by
  intro h
  obtain ⟨C,hC,H⟩ := h 2 α (by norm_num [α]) (by norm_num [α])
  let A := 32*(C+1)
  let b := A^4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpow : b^α = A^3 := by
    dsimp [b]
    rw [← Real.rpow_natCast_mul hA]
    norm_num [α]
  let K := 1+2*b^α
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbase : HolderBound ⌊α⁻¹⌋₊ α K (signature (vel b)) := by
    rw [floor_alpha]
    exact base_bound b hb
  have hlift : IsLift α (signature (vel b)) :=
    ⟨fun _ => vel b,K,fun _ => vel_cont b,fun _ => hbase,fun _ _ _ _ _ _ => tendsto_const_nhds⟩
  let R := C*K+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [mul_nonneg hC hK]
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-R) R
    (fun t => Real.cos (b*t)) (by fun_prop) (1/4) (by norm_num)
  obtain ⟨v,hv,hlen,heq⟩ := H _ K hK hlift hbase (p.natDegree+1) 0 1 (by norm_num)
    (by norm_num) (by norm_num) 1 (by norm_num)
  simp only [sub_zero,Real.one_rpow,mul_one] at hlen
  have htest : test p v = test p (vel b) := by
    rw [test_expansion p v hv,test_expansion p (vel b) (vel_cont b)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [heq _ (by simp; have := Finset.mem_range.mp hk; omega)]
  have hu := test_upper p v hv (R := R) hlen (by
    intro x hx
    have hx' := abs_le.mp (hp x hx).le
    rw [abs_le]
    constructor <;> linarith [Real.cos_le_one (b*x),Real.neg_one_le_cos (b*x)])
  have hl := test_lower p b hb (by
    intro t ht
    exact (hp t ⟨by linarith [ht.1],ht.2.trans hR⟩).le)
  rw [htest] at hu
  have hsmall := hl.trans hu
  change b/4-1/2 ≤ 2*(C*(1+2*b^α)+1) at hsmall
  rw [hpow] at hsmall
  have hbig : 2*(C*(1+2*A^3)+1) < b/4-1/2 := by
    rw [← sub_pos]
    dsimp [b,A]
    ring_nf
    positivity
  exact (not_lt_of_ge hsmall) hbig

