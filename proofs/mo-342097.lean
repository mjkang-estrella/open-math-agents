import OMAStatements.S_mo_342097

namespace OMA.TanhHermite

open OMA.S_mo_342097 Polynomial MeasureTheory ProbabilityTheory Filter Topology Finset Set
open scoped ComplexConjugate NNReal

private noncomputable def pole (j : ℕ) : ℝ := Real.pi*((j:ℝ)+1/2)
private theorem pole_pos (j : ℕ) : 0<pole j := by unfold pole; positivity
private noncomputable def rat (j : ℕ) (x : ℝ) := x / ((pole j)^2+x^2)
private noncomputable def approxT (N : ℕ) (x : ℝ) :=
  rat 0 x+∑ j ∈ range N, (rat j x+rat (j+1) x)

private theorem convT (x : ℝ) : Tendsto (fun N => approxT N x) atTop (𝓝 (Real.tanh x)) := by
  by_cases hx : x=0
  · subst x; simp [approxT,rat]
  let z : ℂ := ⟨1/2,x/Real.pi⟩
  have hz : z∈Complex.integerComplement := by
    rintro ⟨k,hk⟩
    have h := congrArg Complex.im hk
    simp [z] at h
    exact hx (by simpa [Real.pi_ne_zero] using h.symm)
  have arg : (Real.pi:ℂ)*z=(x:ℂ)*Complex.I+Real.pi/2 := by
    apply Complex.ext <;> simp [z,Complex.mul_re,Complex.mul_im] <;> field_simp [Real.pi_ne_zero] <;> ring
  have cot : Complex.cot ((Real.pi:ℂ)*z) = -((Real.tanh x:ℝ):ℂ)*Complex.I := by
    rw [arg,Complex.cot,Complex.cos_add_pi_div_two,Complex.sin_add_pi_div_two,neg_div,←Complex.tan,
      Complex.tan_mul_I,←Complex.ofReal_tanh]; ring
  have term (a : ℝ) : (1/(⟨a,x/Real.pi⟩:ℂ)).im= -Real.pi*(x/((Real.pi*a)^2+x^2)) := by
    simp [one_div,Complex.inv_im,Complex.normSq_apply]
    field_simp [Real.pi_ne_zero] <;> ring
  have base : (1/z).im= -Real.pi*rat 0 x := by simpa [z,rat,pole] using term (1/2)
  have terms (j : ℕ) : (cotTerm z j).im= -Real.pi*(rat j x+rat (j+1) x) := by
    have a : z-((j:ℂ)+1)=⟨-((j:ℝ)+1/2),x/Real.pi⟩ := by apply Complex.ext <;> simp [z] <;> ring
    have b : z+((j:ℂ)+1)=⟨((j:ℝ)+1)+1/2,x/Real.pi⟩ := by apply Complex.ext <;> simp [z] <;> ring
    simp only [cotTerm,Complex.add_im,a,b,term,rat,pole,Nat.cast_add,Nat.cast_one]
    ring
  have hs := (Complex.hasSum_im (summable_cotTerm hz).hasSum).tendsto_sum_nat
  have iden := congrArg Complex.im (cot_series_rep' hz)
  rw [cot,Complex.sub_im,base] at iden
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_mul,add_zero,zero_add] at iden
  change Real.pi * -Real.tanh x - (-Real.pi) * rat 0 x = (∑' j, cotTerm z j).im at iden
  have hs' : Tendsto (fun N => -Real.pi*(approxT N x)) atTop (𝓝 (-Real.pi*Real.tanh x)) := by
    have k := (tendsto_const_nhds (x:= -Real.pi*rat 0 x)).add hs
    convert k using 1
    · ext N; simp only [terms,approxT,mul_add,Finset.mul_sum]
    · change 𝓝 _ = 𝓝 _; congr 1; linarith [iden]
  have k := (tendsto_const_nhds (x:=(-Real.pi)⁻¹)).mul hs'
  simpa [←mul_assoc,Real.pi_ne_zero] using k

private theorem approxAbs (N : ℕ) (x : ℝ) : |approxT N x|≤1 := by
  have mono (y : ℝ) (hy : 0≤y) : Monotone (fun n => approxT n y) := by
    apply monotone_nat_of_le_succ; intro n
    simp only [approxT,sum_range_succ,rat]; linarith [div_nonneg hy (show 0≤pole n^2+y^2 by positivity),
      div_nonneg hy (show 0≤pole (n+1)^2+y^2 by positivity)]
  have nonneg (y : ℝ) (hy : 0≤y) : 0≤approxT N y := by
    unfold approxT rat; positivity
  have ub (y : ℝ) (hy : 0≤y) : |approxT N y|≤1 := by
    rw [abs_of_nonneg (nonneg y hy)]
    exact ((mono y hy).ge_of_tendsto (convT y) N).trans (Real.tanh_lt_one _).le
  rcases le_total 0 x with h|h
  · exact ub _ h
  · have eqn : approxT N (-x)= -approxT N x := by simp [approxT,rat,←sum_neg_distrib,neg_add_rev,add_comm,neg_div]
    simpa only [eqn,abs_neg] using ub (-x) (neg_nonneg.mpr h)


private theorem wInt (k : ℕ) : Integrable (weight k) := by
  have gen (p : ℤ[X]) : Integrable (fun x : ℝ => aeval x p * gaussianPDFReal 0 1 x) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add,add_mul,Pi.add_def] using hp.add hq
    | monomial n a =>
      have h := integrable_rpow_mul_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)
        (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (-1:ℝ)<n)
      convert (h.const_mul ((a:ℝ)*(Real.sqrt (2*Real.pi))⁻¹)) using 1
      ext x; simp [gaussianPDFReal,aeval_monomial,Real.rpow_natCast]
      ring_nf
  exact gen (hermite k)

private theorem wCont (k : ℕ) : Continuous (weight k) := by unfold weight gaussianPDFReal; fun_prop

private theorem wDer (k : ℕ) (x : ℝ) : HasDerivAt (weight k) (-weight (k+1) x) x := by
  have e : HasDerivAt (fun y : ℝ => Real.exp (-(y^2)/2)) ((-x)*Real.exp (-(x^2)/2)) x := by
    convert ((hasDerivAt_id x).pow 2 |>.neg |>.div_const 2 |>.exp) using 1 <;> simp <;> ring
  convert ((hermite k).hasDerivAt_aeval (𝕜:=ℝ) x).mul (e.const_mul ((Real.sqrt (2*Real.pi))⁻¹)) using 1
  all_goals try rfl
  all_goals try ext y
  all_goals try simp [Pi.mul_apply,weight,gaussianPDFReal,hermite_succ]
  all_goals try ring

private noncomputable def phase (t x : ℝ) := Complex.exp ((t:ℂ)*x*Complex.I)
private noncomputable def wg (k : ℕ) (t x : ℝ) := (weight k x:ℂ)*phase t x
private theorem phNorm (t x : ℝ) : ‖phase t x‖=1 := by simp [phase,Complex.norm_exp]
private theorem wgInt (k : ℕ) (t : ℝ) : Integrable (wg k t) := by
  apply (wInt k).norm.mono' (by unfold wg phase; exact ((Complex.continuous_ofReal.comp (wCont k)).mul (by fun_prop)).aestronglyMeasurable)
  filter_upwards with x; simp [wg,norm_mul,phNorm]

private theorem ft (k : ℕ) (t : ℝ) : (∫ x : ℝ, wg k t x) =
    ((t:ℂ)*Complex.I)^k*(Real.exp (-(t^2)/2):ℝ) := by
  induction k with
  | zero =>
    have h := charFun_gaussianReal (μ:=0) (v:=1) t
    rw [charFun_apply_real,integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)] at h
    simpa [wg,weight,hermite_zero,phase,Complex.real_smul,Complex.ofReal_exp,neg_div] using h
  | succ k ih =>
    let a := (t:ℂ)*Complex.I
    have hp (x : ℝ) : HasDerivAt (phase t) (phase t x*a) x := by
      unfold phase a
      convert ((Complex.ofRealCLM.hasDerivAt.const_mul (t:ℂ)).mul_const Complex.I).cexp using 1 <;> simp <;> ring
    have ib := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u:=fun x => (weight k x:ℂ)) (u':=fun x => -(weight (k+1) x:ℂ))
      (v:=phase t) (v':=fun x => phase t x*a)
      (fun x _ => by simpa using (wDer k x).ofReal_comp) (fun x _ => hp x)
      (by simpa [Pi.mul_def,wg,mul_assoc] using (wgInt k t).mul_const a)
      (by convert (wgInt (k+1) t).neg using 1; funext x; change -(weight (k+1) x:ℂ)*phase t x = -((weight (k+1) x:ℂ)*phase t x); ring)
      (wgInt k t)
    simp only [←mul_assoc,neg_mul,integral_neg,neg_neg,integral_mul_const] at ib
    change (∫ x, wg k t x)*a=∫ x, wg (k+1) t x at ib
    rw [←ib,ih,pow_succ]; dsimp only [a]; ring

private theorem sineFT (k : ℕ) (t : ℝ) : (∫ x : ℝ, weight k x*Real.sin (t*x)) =
    (Complex.I^k).im * (t^k*Real.exp (-(t^2)/2)) := by
  have hi := integral_im (wgInt k t)
  rw [ft] at hi
  change (∫ x, (wg k t x).im) = (((t:ℂ)*Complex.I)^k*(Real.exp (-(t^2)/2):ℝ)).im at hi
  have imw (x : ℝ) : (wg k t x).im=weight k x*Real.sin (t*x) := by simp [wg,phase,Complex.mul_im,Complex.exp_im]
  rw [mul_pow,←Complex.ofReal_pow] at hi
  simp only [imw,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,zero_add,add_zero] at hi
  convert hi using 1; ring


private theorem lap (j : ℕ) (x : ℝ) : rat j x =
    ∫ t : ℝ in Ioi 0, Real.exp (-pole j*t)*Real.sin (t*x) := by
  let a : ℂ := ⟨-pole j,x⟩
  have ha : a.re<0 := neg_lt_zero.mpr (pole_pos j)
  have h := integral_im (integrableOn_exp_mul_complex_Ioi ha 0)
  rw [integral_exp_mul_complex_Ioi ha] at h
  change (∫ t : ℝ in Ioi 0, (Complex.exp (a*t)).im) = _ at h
  simpa [a,Complex.exp_im,Complex.mul_im,Complex.mul_re,Complex.div_im,Complex.normSq_apply,rat,mul_comm,pow_two,neg_div] using h.symm

private noncomputable def kernel (k j : ℕ) (t : ℝ) :=
  Real.exp (-pole j*t)*(t^k*Real.exp (-(t^2)/2))
private theorem ratInt (k j : ℕ) : Integrable (fun x => weight k x*rat j x) := by
  have lim (x : ℝ) : |rat j x| ≤ (pole j)⁻¹ := by
    have hp := pole_pos j
    rw [rat,abs_div,abs_of_pos (by positivity : 0<(pole j)^2+x^2),inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (pole_pos j)).mpr
    nlinarith [sq_nonneg (|x|-pole j),sq_abs x,sq_nonneg x,sq_nonneg (pole j)]
  apply ((wInt k).norm.mul_const (pole j)⁻¹).mono' (by
    unfold rat; exact ((wCont k).measurable.mul (by fun_prop)).aestronglyMeasurable)
  filter_upwards with x; rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (lim x) (abs_nonneg _)

private theorem ratFT (k j : ℕ) : (∫ x : ℝ, weight k x*rat j x) =
    (Complex.I^k).im*(∫ t : ℝ in Ioi 0, kernel k j t) := by
  let F (x t : ℝ) := weight k x*(Real.exp (-pole j*t)*Real.sin (t*x))
  have hi := (wInt k).norm.mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (pole_pos j)) 0)
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    apply hi.mono' (by unfold Function.uncurry F; exact (((wCont k).comp continuous_fst).mul (by fun_prop)).aestronglyMeasurable)
    filter_upwards with p
    simp only [Function.uncurry_def,F,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) (abs_nonneg _)
  calc
    _ = ∫ x : ℝ, ∫ t : ℝ in Ioi 0, F x t := by simp_rw [lap j,F,integral_const_mul]
    _ = ∫ t : ℝ in Ioi 0, ∫ x : ℝ, F x t := integral_integral_swap hF
    _ = _ := by
      have hr (t : ℝ) : (∫ x : ℝ, F x t)=(Complex.I^k).im*kernel k j t := by
        have re (x : ℝ) : F x t=Real.exp (-pole j*t)*(weight k x*Real.sin (t*x)) := by unfold F; ring
        simp_rw [re]; rw [integral_const_mul,sineFT]; unfold kernel; ring
      simp_rw [hr,integral_const_mul]

private theorem kerPos (k j : ℕ) : 0≤∫ t : ℝ in Ioi 0, kernel k j t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht; have : 0≤t := (mem_Ioi.mp ht).le; unfold kernel; positivity


private theorem approxFT (k N : ℕ) : (∫ x : ℝ, weight k x*approxT N x) =
    (Complex.I^k).im*((∫ t : ℝ in Ioi 0, kernel k 0 t)+∑ j ∈ range N,
    ((∫ t : ℝ in Ioi 0, kernel k j t)+(∫ t : ℝ in Ioi 0, kernel k (j+1) t))) := by
  have split' (x : ℝ) : weight k x*approxT N x=weight k x*rat 0 x+
      ∑ j ∈ range N, (weight k x*rat j x+weight k x*rat (j+1) x) := by
    simp [approxT,mul_add,Finset.mul_sum]
  have hi (i : ℕ) : Integrable (fun x => weight k x*rat i x+weight k x*rat (i+1) x) :=
    (ratInt k i).add (ratInt k (i+1))
  simp_rw [split']
  rw [integral_add (ratInt k 0) (integrable_finsetSum _ (fun j _ => hi j)),integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [integral_add (ratInt k _) (ratInt k _),ratFT,mul_add,Finset.mul_sum]
  simp [mul_add]

private theorem tendInt (k : ℕ) : Tendsto (fun N => ∫ x : ℝ, weight k x*approxT N x) atTop
    (𝓝 (∫ x : ℝ, weight k x*Real.tanh x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |weight k x|)
  · intro N; apply Measurable.aestronglyMeasurable; apply (wCont k).measurable.mul
    unfold approxT rat; fun_prop
  · exact (wInt k).norm
  · intro N; filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (approxAbs N x)
  · filter_upwards with x using tendsto_const_nhds.mul (convT x)

private theorem evenZero (n : ℕ) : coeff (2*n)=0 := by
  have p : (Complex.I^(2*n)).im=0 := by rw [pow_mul,Complex.I_sq]; rw [show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,←Complex.ofReal_pow,Complex.ofReal_im]
  have h := tendInt (2*n)
  simp_rw [approxFT,p,zero_mul] at h
  have eqn := tendsto_nhds_unique h tendsto_const_nhds
  simp [OMA.S_mo_342097.coeff,eqn]

private theorem oddLower (n : ℕ) : (∫ t : ℝ in Ioi 0, kernel (2*n+1) 0 t) ≤
    (-1:ℝ)^n*(∫ x : ℝ, weight (2*n+1) x*Real.tanh x) := by
  have p : (Complex.I^(2*n+1)).im=(-1:ℝ)^n := by
    rw [pow_succ,pow_mul,Complex.I_sq,Complex.mul_I_im]
    rw [show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,←Complex.ofReal_pow,Complex.ofReal_re]
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.mul (tendInt (2*n+1)))
  intro N
  rw [approxFT,p,←mul_assoc,←mul_pow]; norm_num
  exact sum_nonneg (fun j _ => add_nonneg (kerPos _ _) (kerPos _ _))


private theorem kerInt (k j : ℕ) : IntegrableOn (kernel k j) (Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num) (s:=(k:ℝ))
    (by linarith [Nat.cast_nonneg (α:=ℝ) k])).integrableOn (s:=Ioi 0)
  apply h.norm.mono' (by unfold kernel; fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have ht0 : 0<t := ht
  have hp := pole_pos j
  have u := Real.exp_le_one_iff.mpr (show -pole j*t≤0 by nlinarith)
  have eqn : -(1/2:ℝ)*t^2 = -(t^2)/2 := by ring
  simp only [kernel,Real.rpow_natCast,eqn,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (by positivity) u

private theorem window (k : ℕ) (hk : 0<k) :
    (Real.sqrt k)^k*Real.exp (-(Real.sqrt k+1)^2/2-pole 0*(Real.sqrt k+1)) ≤
      ∫ t : ℝ in Ioi 0, kernel k 0 t := by
  let r := Real.sqrt (k:ℝ)
  have r0 : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have sub : Icc r (r+1) ⊆ Ioi 0 := fun t ht => r0.trans_le ht.1
  have hpoint (t : ℝ) (ht : t∈Icc r (r+1)) :
      r^k*Real.exp (-(r+1)^2/2-pole 0*(r+1)) ≤ kernel k 0 t := by
    have e : -(r+1)^2/2-pole 0*(r+1)≤ -t^2/2+(-pole 0*t) := by
      nlinarith [sq_le_sq₀ (r0.le.trans ht.1) (by linarith : 0≤r+1) |>.2 ht.2,mul_le_mul_of_nonneg_left ht.2 (pole_pos 0).le]
    have m := mul_le_mul (pow_le_pow_left₀ r0.le ht.1 k) (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (pow_nonneg (r0.le.trans ht.1) _)
    simpa [kernel,Real.exp_add,mul_comm,mul_left_comm,mul_assoc] using m
  have h := setIntegral_ge_of_const_le_real (μ:=volume) measurableSet_Icc (by simp [Real.volume_Icc]) hpoint ((kerInt k 0).mono_set sub)
  have hi := setIntegral_mono_set (s:=Icc r (r+1)) (kerInt k 0)
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht; have : 0<t := ht; unfold kernel; positivity)
    (ae_of_all _ (fun _ hx => sub hx))
  exact (by simpa [measureReal_def,Real.volume_Icc] using h : r^k*Real.exp (-(r+1)^2/2-pole 0*(r+1))≤_).trans hi

private theorem fact (k : ℕ) (hk : 0<k) :
    Real.sqrt (k.factorial:ℝ) ≤ (Real.sqrt k)^k*Real.exp (-(k:ℝ)/2+(Real.sqrt k+1)) := by
  let r := Real.sqrt (k:ℝ)
  have r0 : 0≤r := Real.sqrt_nonneg _
  have r2 : r^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have hst : Stirling.stirlingSeq k ≤ Real.exp 1 := by
    cases k with
    | zero => omega
    | succ b =>
      have hh := Stirling.stirlingSeq'_antitone (show 0≤b by omega)
      change Stirling.stirlingSeq (b+1)≤Stirling.stirlingSeq 1 at hh
      rw [Stirling.stirlingSeq_one] at hh
      exact hh.trans (div_le_self (Real.exp_pos _).le (by norm_num))
  have hst' := (div_le_iff₀ (show 0<Real.sqrt (2*(k:ℝ))*((k:ℝ)/Real.exp 1)^k by positivity)).mp hst
  have hrt : Real.sqrt (2*(k:ℝ))≤2*r := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hcoef : Real.exp 1 * Real.sqrt (2*(k:ℝ))≤Real.exp (2*(r+1)) := by
    rw [show 2*(r+1)=1+(2*r+1) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hrt.trans (by linarith [Real.add_one_le_exp (2*r+1)])) (Real.exp_pos _).le
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hpow : ((k:ℝ)/Real.exp 1)^k = (k:ℝ)^k*Real.exp (-(k:ℝ)) := by
    rw [div_pow,←Real.exp_nat_mul,Real.exp_neg,mul_one,div_eq_mul_inv]
  rw [hpow] at hst'
  have hfinal := mul_le_mul_of_nonneg_right hcoef (show 0≤(k:ℝ)^k*Real.exp (-(k:ℝ)) by positivity)
  calc
    (k.factorial:ℝ) ≤ _ := hst'
    _ ≤ Real.exp (2*(r+1))*((k:ℝ)^k*Real.exp (-(k:ℝ))) := by linarith only [hfinal]
    _ = _ := by
      change _ = (r^k*Real.exp (-(k:ℝ)/2+(r+1)))^2
      rw [mul_pow,←pow_mul, Nat.mul_comm k 2,pow_mul,r2,←Real.exp_nat_mul]
      rw [mul_comm ((k:ℝ)^k),←mul_assoc,←Real.exp_add,mul_comm ((k:ℝ)^k)]
      congr 2 <;> push_cast <;> ring

end OMA.TanhHermite

open OMA.S_mo_342097 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_342097.main := by
  refine ⟨OMA.TanhHermite.evenZero,?_⟩
  intro n
  let k := 2*n+1
  let r := Real.sqrt (k:ℝ)
  have hk : 0<k := Nat.succ_pos _
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have hp : Real.sqrt (k.factorial:ℝ)>0 := by positivity
  change Real.exp (-(Real.pi+6)*(Real.sqrt (2*(n:ℝ)+1)+1)) ≤ (-1:ℝ)^n*((∫ x, weight k x*Real.tanh x)/Real.sqrt k.factorial)
  rw [←mul_div_assoc,le_div_iff₀ hp]
  have cast : 2*(n:ℝ)+1=(k:ℝ) := by dsimp [k]; push_cast; ring
  rw [cast]
  refine le_trans ?_ ((OMA.TanhHermite.window k hk).trans (OMA.TanhHermite.oddLower n))
  have m := mul_le_mul_of_nonneg_left (OMA.TanhHermite.fact k hk) (Real.exp_pos (-(Real.pi+6)*(r+1))).le
  refine m.trans ?_
  change Real.exp _*(r^k*Real.exp _)≤r^k*Real.exp _
  rw [mul_left_comm,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg r0 _)
  apply Real.exp_le_exp.mpr
  unfold OMA.TanhHermite.pole
  change -(Real.pi+6)*(r+1)+(-(k:ℝ)/2+(r+1))≤ -(r+1)^2/2-Real.pi*((0:ℕ)+1/2:ℝ)*(r+1)
  push_cast
  nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le r0]

