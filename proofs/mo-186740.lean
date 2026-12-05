import OMAStatements.S_mo_186740

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
namespace OMA.X_mo_186740

private lemma monoCosh {a u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (h : u ≤ v) :
    Real.cosh (a*u) ≤ Real.cosh (a*v) := by
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (mul_nonneg ha hu),abs_of_nonneg (mul_nonneg ha (hu.trans h))]
  exact mul_le_mul_of_nonneg_left h ha

private lemma cosh_chord (r u v p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q = 1)
    (h : r^2 ≤ p*u^2+q*v^2) :
    Real.cosh r ≤ p*Real.cosh u+q*Real.cosh v := by
  refine hasSum_le (g := fun n : ℕ => p*(u^(2*n)/(2*n).factorial)+q*(v^(2*n)/(2*n).factorial))
    ?_ (Real.hasSum_cosh r) ?_
  · intro n
    have hh := (convexOn_pow (𝕜 := ℝ) n).2 (show u^2 ∈ Set.Ici (0:ℝ) from sq_nonneg u)
      (show v^2 ∈ Set.Ici (0:ℝ) from sq_nonneg v) hp hq hpq
    simp only [smul_eq_mul] at hh
    have hc := (pow_le_pow_left₀ (sq_nonneg r) h n).trans hh
    simp only [pow_mul]
    have he : (0:ℝ) < (2*n).factorial := by positivity
    exact (div_le_div_of_nonneg_right hc he.le).trans_eq (by ring)
  · exact ((Real.hasSum_cosh u).mul_left p).add ((Real.hasSum_cosh v).mul_left q)

private lemma increment {d : ℕ} (a : ℝ) (ha : 0 ≤ a) (x y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ 1) :
    Real.cosh (a*‖x+y‖) ≤ Real.cosh (a*‖x‖)*Real.cosh a +
      (Real.sinh (a*‖x‖)*Real.sinh a / ‖x‖)*⟪x,y⟫ := by
  by_cases hz : x = 0
  · subst x; simpa using monoCosh ha (norm_nonneg y) hy
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hz
  let l := ⟪x,y⟫ / ‖x‖
  have hbound : |⟪x,y⟫| ≤ ‖x‖ := (abs_real_inner_le_norm x y).trans (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hy)])
  have hl : -1 ≤ l ∧ l ≤ 1 := by
    have H := abs_le.mp hbound
    constructor
    · exact (le_div_iff₀ hr).mpr (by linarith)
    · exact (div_le_iff₀ hr).mpr (by linarith)
  let p := (1+l)/2
  let q := (1-l)/2
  have hp : 0 ≤ p := by dsimp [p]; linarith [hl.1]
  have hq : 0 ≤ q := by dsimp [q]; linarith [hl.2]
  have hpq : p+q = 1 := by dsimp [p,q]; ring
  have hsq : ‖x+y‖^2 ≤ p*(‖x‖+1)^2 + q*(‖x‖-1)^2 := by
    rw [norm_add_sq_real]
    have hl' : l * ‖x‖ = ⟪x,y⟫ := div_mul_cancel₀ _ hr.ne'
    dsimp [p,q]; nlinarith [sq_nonneg ‖y‖, mul_nonneg (sub_nonneg.mpr hy) (by positivity : 0 ≤ 1+‖y‖)]
  have H := cosh_chord (a*‖x+y‖) (a*(‖x‖+1)) (a*(‖x‖-1)) p q hp hq hpq
    (by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hsq)])
  rw [mul_add,mul_sub,mul_one,Real.cosh_add,Real.cosh_sub] at H
  refine H.trans_eq ?_
  dsimp [p,q,l]; ring

end OMA.X_mo_186740
open OMA.X_mo_186740
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_186740.main := by
  classical
  intro d n hn Ω _ P _ X hX hind hnorm hzero x hx
  let a := x/n
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 ≤ a := div_nonneg hx hn'.le
  let S (s : Finset (Fin n)) (ω : Ω) := ∑ i ∈ s, X i ω
  have hm (s) : Measurable (S s) := by dsimp [S]; fun_prop
  have hb (s : Finset (Fin n)) (ω) : ‖S s ω‖ ≤ s.card := by
    calc _ ≤ ∑ i ∈ s, ‖X i ω‖ := norm_sum_le _ _
         _ ≤ ∑ _i ∈ s, (1:ℝ) := Finset.sum_le_sum (fun i _ => hnorm i ω)
         _ = _ := by simp
  have hint (s) : Integrable (fun ω => Real.cosh (a*‖S s ω‖)) P := by
    apply Integrable.of_bound (by fun_prop) (Real.cosh (a*s.card))
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
      exact monoCosh ha (norm_nonneg _) (hb s ω)
  have mom (s : Finset (Fin n)) : (∫ ω, Real.cosh (a*‖S s ω‖) ∂P) ≤ (Real.cosh a)^s.card := by
    induction s using Finset.induction_on with
    | empty => simp [S]
    | @insert i s hi ih =>
      let W (z : EuclideanSpace ℝ (Fin d)) := ((Real.sinh (a*‖z‖)*Real.sinh a)/‖z‖) • z
      have hW : Measurable W := by dsimp [W]; fun_prop
      have w_int : Integrable (fun ω => W (S s ω)) P := by
        apply Integrable.of_bound (hW.comp (hm s)).aestronglyMeasurable
          (Real.sinh (a*s.card)*Real.sinh a)
        apply ae_of_all
        intro ω
        change ‖W (S s ω)‖ ≤ _
        have h₁ := Real.sinh_nonneg_iff.mpr ha
        have h₂ := Real.sinh_nonneg_iff.mpr (mul_nonneg ha (norm_nonneg (S s ω)))
        have h₃ := Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (hb s ω) ha)
        by_cases hz : ‖S s ω‖ = 0
        · simp [W,hz]; positivity
        · rw [show ‖W (S s ω)‖ = _ from norm_smul _ _,Real.norm_eq_abs,abs_of_nonneg (by positivity),
              div_mul_cancel₀ _ hz]
          exact mul_le_mul_of_nonneg_right h₃ h₁
      have x_int : Integrable (X i) P := Integrable.of_bound (hX i).aestronglyMeasurable 1
        (ae_of_all _ (hnorm i))
      have ind : IndepFun (fun ω => W (S s ω)) (X i) P := by
        have h := (hind.indepFun_finsetSum_of_notMem hX hi).comp hW measurable_id
        simpa [Function.comp_def,S,Finset.sum_apply] using h
      let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
      have zero := ind.integral_bilin w_int x_int B
      rw [hzero,map_zero] at zero
      have hpoint (ω) : Real.cosh (a*‖S (insert i s) ω‖) ≤
          Real.cosh (a*‖S s ω‖)*Real.cosh a+B (W (S s ω)) (X i ω) := by
        rw [show S (insert i s) ω = S s ω + X i ω by simp [S,Finset.sum_insert hi,add_comm]]
        change _ ≤ _ + ⟪(Real.sinh (a*‖S s ω‖)*Real.sinh a/‖S s ω‖) • S s ω, X i ω⟫
        rw [real_inner_smul_left]
        exact
          increment a ha (S s ω) (X i ω) (hnorm i ω)
      calc _ ≤ ∫ ω, Real.cosh (a*‖S s ω‖)*Real.cosh a+B (W (S s ω)) (X i ω) ∂P :=
               integral_mono (hint _) (((hint s).mul_const _).add (ind.integrable_bilin w_int x_int B)) hpoint
           _ = (∫ ω, Real.cosh (a*‖S s ω‖) ∂P)*Real.cosh a := by
             rw [integral_add ((hint s).mul_const _) (ind.integrable_bilin w_int x_int B),
               zero,add_zero,integral_mul_const]
           _ ≤ _ := by rw [Finset.card_insert_of_notMem hi,pow_succ]; gcongr
  let s : Finset (Fin n) := Finset.univ
  let Y (ω : Ω) := Real.cosh (a*‖S s ω‖)
  have hsum := mom s
  have hcard : s.card = n := by simp [s]
  rw [hcard] at hsum
  have HM := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := Y)
    (ae_of_all _ fun _ => (Real.cosh_pos _).le) (hint s) (Real.exp (a*x)/2)
  have hdom : P.real {ω | x < ‖S s ω‖} ≤ P.real {ω | Real.exp (a*x)/2 ≤ Y ω} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h
    exact (show Real.exp (a*x)/2 ≤ Real.cosh (a*x) by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(a*x))]).trans
      (monoCosh ha hx (le_of_lt h))
  have hpow := pow_le_pow_left₀ (Real.cosh_pos a).le (Real.cosh_le_exp_half_sq a) n
  have HH := (mul_le_mul_of_nonneg_left hdom (show 0 ≤ Real.exp (a*x)/2 by positivity)).trans
    (HM.trans (hsum.trans hpow))
  rw [← Real.exp_nat_mul] at HH
  change P.real {ω | x < ‖S s ω‖} ≤ _
  have hlt : 0 < Real.exp (a*x)/2 := by positivity
  apply (le_div_iff₀' hlt).mpr at HH
  calc _ ≤ _ := HH
       _ = 2 * Real.exp (-x^2 / (2*n)) := by
         rw [show Real.exp ((n:ℝ)*(a^2/2)) / (Real.exp (a*x)/2) = 2 * (Real.exp ((n:ℝ)*(a^2/2)) / Real.exp (a*x)) by ring,← Real.exp_sub]
         congr 2
         dsimp [a]; field_simp; ring
