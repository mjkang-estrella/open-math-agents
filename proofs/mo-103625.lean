import OMAStatements.S_mo_103625
import Mathlib

open Filter Set OMA.S_mo_103625
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_103625.main := by
  have hbound (s x : ℝ) (n : ℤ) (hx : s/2 < |x| ∧ |x| < 2*s)
      (hy : s/2 < |(2:ℝ)^n*x| ∧ |(2:ℝ)^n*x| < 2*s) : n ∈ Icc (-1) 1 := by
    have hp : 0 < (2 : ℝ)^n := zpow_pos (by norm_num) _
    rw [abs_mul, abs_of_pos hp] at hy
    have hlo : (2 : ℝ)^(-2 : ℤ) < (2 : ℝ)^n := by
      by_contra! h
      have hm := mul_le_mul_of_nonneg_right h (abs_nonneg x)
      norm_num at hm
      nlinarith only [hm, hx.2, hy.1]
    have hhi : (2 : ℝ)^n < (2 : ℝ)^(2 : ℤ) := by
      by_contra! h
      have hm := mul_le_mul_of_nonneg_right h (abs_nonneg x)
      norm_num at hm
      nlinarith only [hm, hx.1, hy.2]
    have h₀ := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hlo
    have h₁ := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hhi
    exact ⟨by omega, by omega⟩
  constructor
  · intro p hp
    have hn (π : ℝ × ℝ → ℝ) (hπ : Continuous π) (h0 : π p ≠ 0) :
        {z | |π p| / 2 < |π z| ∧ |π z| < 2*|π p|} ∈ 𝓝 p := by
      have hpos := abs_pos.mpr h0
      have hopen : IsOpen {z | |π p| / 2 < |π z| ∧ |π z| < 2*|π p|} :=
        (isOpen_lt continuous_const hπ.abs).inter (isOpen_lt hπ.abs continuous_const)
      apply hopen.mem_nhds
      change |π p| / 2 < |π p| ∧ |π p| < 2*|π p|
      exact ⟨by linarith, by linarith⟩
    by_cases h₂ : p.2 = 0
    · have h₁ : p.1 ≠ 0 := fun h => hp (Prod.ext h h₂)
      refine ⟨_, hn Prod.fst continuous_fst h₁, (finite_Icc (-1 : ℤ) 1).subset ?_⟩
      rintro n ⟨z, hz, _, hz'⟩
      change |p.1|/2 < |z.1/(2:ℝ)^n| ∧ |z.1/(2:ℝ)^n| < 2*|p.1| at hz'
      have e : z.1 / (2:ℝ)^n = (2:ℝ)^(-n) * z.1 := by
        rw [zpow_neg, div_eq_mul_inv, mul_comm]
      rw [e] at hz'
      obtain ⟨hlo,hhi⟩ := hbound _ _ (-n) hz hz'
      exact ⟨by omega, by omega⟩
    · refine ⟨_, hn Prod.snd continuous_snd h₂, (finite_Icc (-1 : ℤ) 1).subset ?_⟩
      rintro n ⟨z, hz, _, hz'⟩
      exact hbound _ _ n hz hz'
  · have hz₁ : ((1,0) : ℝ × ℝ) ≠ 0 := by
      intro e
      have := congrArg Prod.fst e
      norm_num at this
    have hz₂ : ((0,1) : ℝ × ℝ) ≠ 0 := by
      intro e
      have := congrArg Prod.snd e
      norm_num at this
    refine ⟨(1,0), (0,1), hz₁, hz₂, ?_⟩
    intro U hU V hV
    apply Set.infinite_of_forall_exists_gt
    intro a
    let q (m : ℕ) : ℝ := ((2:ℝ)^m)⁻¹
    have hq : Tendsto q atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hu : Tendsto (fun m => ((1:ℝ),q m)) atTop (𝓝 (1,0)) :=
      tendsto_const_nhds.prodMk_nhds hq
    have hv : Tendsto (fun m => (q m,(1:ℝ))) atTop (𝓝 (0,1)) :=
      hq.prodMk_nhds tendsto_const_nhds
    have ha : ∀ᶠ m : ℕ in atTop, a+1 ≤ (m : ℤ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    have heU : ∀ᶠ m in atTop, ((1:ℝ), q m) ∈ U := hu hU
    have heV : ∀ᶠ m in atTop, (q m, (1:ℝ)) ∈ V := hv hV
    obtain ⟨m, hmU, hmV, hmA⟩ := (heU.and (heV.and ha)).exists
    refine ⟨(m:ℤ), ⟨(1,q m), hmU, ?_, ?_⟩, by omega⟩
    · intro e
      have := congrArg Prod.fst e
      norm_num at this
    · have e : F (m:ℤ) (1,q m) = (q m,1) := by
        dsimp [F, q]
        rw [zpow_natCast, one_div, mul_inv_cancel₀ (by positivity)]
      exact e.symm ▸ hmV
