import OMAStatements.S_mo_180459
namespace OMA.CoinMLE
open OMA.S_mo_180459 MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

private instance coinprob (p : unitInterval) : IsProbabilityMeasure (coin p) := by unfold coin; infer_instance
private instance colprob (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (columnLaw n p) := by
  unfold columnLaw; infer_instance

private theorem mass_single (p : unitInterval) (b : Bool) :
    coin p {b} = ENNReal.ofReal (if b then (p:ℝ) else 1-(p:ℝ)) := by
  cases b <;> simp [coin,bernoulliMeasure_apply,unitInterval.toNNReal,ENNReal.ofReal,
    Real.toNNReal_of_nonneg,p.property.1,sub_nonneg.mpr p.property.2] <;> rfl

private theorem factor_nn {n : ℕ} (p : unitInterval) (b : Col n) :
    0 ≤ factor p b := Finset.prod_nonneg (fun i _ => by
      split <;> nlinarith [p.property.1,p.property.2])

private theorem marginal (n : ℕ) (θ : Param) :
    (law n θ).map (fun x => x (coord θ)) = columnLaw n (bias θ) := by
  classical
  apply Measure.ext_of_singleton
  intro b
  let F := fun x : Sample n => x (coord θ)
  have hf : Measurable F := measurable_pi_apply _
  have hs : MeasurableSet (F ⁻¹' {b}) := hf (measurableSet_singleton b)
  rw [Measure.map_apply hf (measurableSet_singleton _),law,withDensity_apply _ hs]
  have he : Set.EqOn (fun x : Sample n => ENNReal.ofReal (likelihood θ x))
      (fun _ => ENNReal.ofReal (factor (bias θ) b)) (F ⁻¹' {b}) := by
    intro x hx
    change x (coord θ) = b at hx
    simp [likelihood,hx]
  rw [setLIntegral_congr_fun hs he,setLIntegral_const]
  have hmap : (reference n).map F = columnLaw n half :=
    Measure.infinitePi_map_eval _ _
  rw [← Measure.map_apply hf (measurableSet_singleton _),hmap]
  simp only [columnLaw,Measure.pi_singleton,factor]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by split <;> nlinarith [(bias θ).property.1,(bias θ).property.2]),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mass_single,mass_single]
  cases b i <;> simp only [Bool.false_eq_true,↓reduceIte,half] <;>
    rw [← ENNReal.ofReal_mul (by nlinarith [(bias θ).property.1,(bias θ).property.2])] <;>
    congr 1 <;> ring

private theorem normalized (n : ℕ) (θ : Param) : IsProbabilityMeasure (law n θ) := by
  constructor
  have h := congrArg (fun μ : Measure (Col n) => μ univ) (marginal n θ)
  simpa [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ] using h

private theorem heads (n : ℕ) :
    ∀ᵐ x ∂reference n, ∃ j : ℕ, x (j+1) = fun _ => true := by
  classical
  let a : Col n := fun _ => true
  let μ := columnLaw n half
  have hit : 0 < μ {a} := by
    change 0 < (Measure.pi (fun _ : Fin n => coin half)) {a}
    rw [Measure.pi_singleton]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [mass_single]
    change ENNReal.ofReal (1/2) ≠ 0
    norm_num
  have hmiss : μ ({a}ᶜ) < 1 := by
    rw [measure_compl (measurableSet_singleton a) (measure_ne_top _ _),measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hit.ne'
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hmiss)
  filter_upwards with m
  calc
    _ ≤ (reference n) (Set.pi (↑(Finset.Ico 1 (m+1)) : Set ℕ) (fun _ => ({a}ᶜ))) := by
      apply measure_mono
      intro x hx j hj
      have hj0 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      intro he
      apply hx
      exact ⟨j-1,by simpa [Nat.sub_add_cancel hj0] using he⟩
    _ = _ := by
      change (Measure.infinitePi (fun _ : ℕ => μ)) _ = _
      rw [Measure.infinitePi_pi _ (fun _ _ => (measurableSet_singleton a).compl)]
      simp

private theorem mle_bound (n : ℕ) (hn : 0<n) (p : Mid) :
    ∀ᵐ x ∂law n (.inl p),
      (∃ θ : Param, ∀ η, likelihood η x ≤ likelihood θ x) ∧
      ∀ θ : Param, (∀ η, likelihood η x ≤ likelihood θ x) → 1 ≤ |number θ-p.val| := by
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (heads n)] with x hx
  obtain ⟨j,hj⟩ := hx
  have hit : likelihood (.inr j) x = (3/2:ℝ)^n := by
    simp [likelihood,coord,hj,factor,bias]
    norm_num
  have bound {q : unitInterval} (a : Col n) {B : ℝ} (h : 2*(q:ℝ) ≤ B) (h' : 2*(1-(q:ℝ)) ≤ B) :
      factor q a ≤ B^n := by
    calc
      _ ≤ ∏ _i : Fin n, B := Finset.prod_le_prod (fun i _ => by split <;> nlinarith [q.property.1,q.property.2])
        (fun i _ => by split <;> assumption)
      _ = _ := by simp
  have mid (q : Mid) : likelihood (.inl q) x ≤ (6/5:ℝ)^n := by
    apply bound
    · change 2*q.val ≤ _; linarith [q.property.2]
    · change 2*(1-q.val) ≤ _; linarith [q.property.1]
  have gap : (6/5:ℝ)^n < (3/2:ℝ)^n := pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'
  constructor
  · refine ⟨.inr j,?_⟩
    intro η
    rw [hit]
    cases η with
    | inl q => exact (mid q).trans gap.le
    | inr l => apply bound <;> norm_num [bias]
  · intro θ hm
    cases θ with
    | inl q =>
      have h := hm (.inr j)
      rw [hit] at h
      linarith [mid q]
    | inr l =>
      apply le_trans _ (le_abs_self _)
      change 1 ≤ (l:ℝ)+2-p.val
      linarith [p.property.2,Nat.cast_nonneg (α:=ℝ) l]

end OMA.CoinMLE
namespace OMA.CoinMLE
open OMA.S_mo_180459 MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem risk (n : ℕ) (hn : 0<n) (p : Mid) :
    (∫ x, (estimate x-p.val)^2 ∂law n (.inl p)) = p.val*(1-p.val)/n := by
  let q := bias (.inl p)
  let ν := coin q
  let M := columnLaw n q
  let S := fun a : Col n => ∑ i, bit (a i)
  have hbit : MemLp bit 2 ν := MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
    (ae_of_all _ (by intro b; cases b <;> norm_num [bit]))
  have mean₁ : (∫ b, bit b ∂ν) = p.val := by
    change (∫ b, bit b ∂bernoulliMeasure true false q) = _
    rw [integral_bernoulliMeasure]
    simp [bit,q,bias]
  have var₁ : variance bit ν = p.val*(1-p.val) := by
    rw [variance_eq_sub hbit,mean₁]
    have e : bit^2 = bit := by funext b; cases b <;> norm_num [bit]
    rw [e,mean₁]
    ring
  have mean : (∫ a, S a ∂M) = (n:ℝ)*p.val := by
    change (∫ a, ∑ i, bit (a i) ∂Measure.pi (fun _ : Fin n => ν)) = _
    rw [integral_finsetSum]
    · have hcoord (i : Fin n) : (∫ a : Col n, bit (a i) ∂Measure.pi (fun _ : Fin n => ν)) = p.val :=
        (integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) (measurable_of_finite bit).aestronglyMeasurable).trans mean₁
      simp [hcoord]
    · intro i _
      exact (hbit.comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  have var : variance S M = (n:ℝ)*(p.val*(1-p.val)) := by
    have h := variance_sum_pi (ι := Fin n) (fun _ => hbit)
    have e : (∑ i : Fin n, fun a : Col n => bit (a i)) = S := by funext a; simp [S,Finset.sum_apply]
    rw [e] at h
    simpa [M,columnLaw,var₁] using h
  have second : (∫ a, (S a - (n:ℝ)*p.val)^2 ∂M) = (n:ℝ)*(p.val*(1-p.val)) := by
    rw [variance_eq_integral (measurable_of_finite S).aemeasurable,mean] at var
    exact var
  let F := fun a : Col n => (S a / n - p.val)^2
  have hmap : (law n (.inl p)).map (fun x => x 0) = M := marginal n (.inl p)
  calc
    _ = ∫ a, F a ∂M := by
      rw [← hmap,integral_map (measurable_pi_apply 0).aemeasurable (measurable_of_finite F).aestronglyMeasurable]
      rfl
    _ = ∫ a, ((S a-(n:ℝ)*p.val)^2)/((n:ℝ)^2) ∂M := by
      apply integral_congr_ae
      filter_upwards with a
      dsimp only [F]
      field_simp
    _ = _ := by rw [integral_div,second]; field_simp

end OMA.CoinMLE

open OMA.S_mo_180459 OMA.CoinMLE
theorem OMA.solution : type_of% @OMA.S_mo_180459.main := by
  exact ⟨fun n θ => ⟨normalized n θ,marginal n θ⟩, fun n hn p => ⟨risk n hn p,mle_bound n hn p⟩⟩
