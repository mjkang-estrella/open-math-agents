import OMAStatements.S_mo_507046

open scoped ContDiff
open Finset OMA.S_mo_507046

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n hn a b ha hab
  let c := a / b
  have hb : 0 < b := ha.trans hab
  have hc₀ : 0 ≤ c := (div_pos ha hb).le
  have hc₁ : c < 1 := (div_lt_one hb).2 hab
  have hbc : b*c = a := by dsimp [c]; field_simp
  have hnon (x : Point n) : 0 ≤ radiusSq x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let u : Point n → ℝ := radiusSq
  let v (x : Point n) := (1-c) + c * radiusSq x
  have hu : ContDiff ℝ ∞ u := by
    change ContDiff ℝ ∞ (fun x : Point n ↦ ∑ i, x i ^ 2)
    fun_prop
  have hv : ContDiff ℝ ∞ v := by
    change ContDiff ℝ ∞ (fun x ↦ (1-c) + c * u x)
    fun_prop
  have hD (x : Point n) (i : Fin n) :
      iteratedDeriv 2 (fun t : ℝ ↦ u (Function.update x i (x i+t))) 0 = 2 := by
    have he : (fun t : ℝ ↦ u (Function.update x i (x i+t))) =
        fun t ↦ (∑ j ∈ Finset.univ.erase i, x j ^ 2) + (x i+t)^2 := by
      funext t
      rw [show u (Function.update x i (x i+t)) = ∑ j, (Function.update x i (x i+t) j)^2 by rfl]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he, iteratedDeriv_const_add (by decide : 0 < 2), iteratedDeriv_comp_const_add 2 (fun t : ℝ ↦ t ^ 2) (x i)]
    norm_num [iteratedDeriv_pow]
  refine ⟨u, v, hu, hv, fun x _ ↦ ⟨hnon x, ?_⟩, ?_, ?_, ⟨0, ?_, ?_⟩⟩
  · exact add_nonneg (sub_nonneg.2 hc₁.le) (mul_nonneg hc₀ (hnon x))
  · intro x hx
    change 1-c+c*radiusSq x ≤ radiusSq x
    rw [hx]
    linarith
  · intro x _
    unfold ellipticOp
    have he (i : Fin n) :
        iteratedDeriv 2 (fun t : ℝ ↦ v (Function.update x i (x i+t))) 0 = c*2 := by
      change iteratedDeriv 2 (fun t : ℝ ↦ (1-c) + c*u (Function.update x i (x i+t))) 0 = _
      rw [iteratedDeriv_const_add (by decide : 0 < 2), iteratedDeriv_const_mul_field, hD]
    simp_rw [he, hD]
    simp [Finset.sum_const]
    nlinarith only [congrArg (fun t : ℝ ↦ t * n) hbc]
  · simp [radiusSq]
  · change radiusSq 0 < 1-c+c*radiusSq 0
    simpa [radiusSq] using hc₁
