import OMAStatements.S_mo_347325

open scoped ENNReal
open OMA.S_mo_347325

namespace OMA.X_mo_347325

private theorem homogeneous_sup (V : Type) [AddCommGroup V] [Module ℝ V] (E : V → ℝ≥0∞)
    (hE : ∀ (c : ℝ) (g : V), E (c • g) = ENNReal.ofReal (c ^ 2) * E g) :
    ((⨆ g, E g) = 0 ↔ ∀ g, E g = 0) ∧
      ((⨆ g, E g) = ∞ ↔ ∃ g, E g ≠ 0) := by
  have hzero : (⨆ g, E g) = 0 ↔ ∀ g, E g = 0 := by
    constructor
    · intro h g
      exact le_antisymm (h ▸ le_iSup E g) bot_le
    · intro h
      simp [h]
  refine ⟨hzero,?_⟩
  constructor
  · intro h
    by_contra! hn
    have hh := hzero.mpr hn
    rw [h] at hh
    exact top_ne_bot hh
  · rintro ⟨g,hg⟩
    by_contra hsup
    have hle : E g ≤ ⨆ v, E v := le_iSup E g
    have hfin : E g ≠ ∞ := ne_top_of_le_ne_top hsup hle
    let x := (⨆ v, E v).toReal
    let y := (E g).toReal
    have hy : 0 < y := ENNReal.toReal_pos hg hfin
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    let c := Real.sqrt (x/y + 1)
    have hc : c^2 = x/y+1 := Real.sq_sqrt (by positivity)
    have hl : E (c • g) ≤ ⨆ v, E v := le_iSup E _
    have hh := ENNReal.toReal_mono hsup hl
    rw [hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), hc] at hh
    change (x/y+1)*y ≤ x at hh
    rw [add_mul,div_mul_cancel₀ _ hy.ne',one_mul] at hh
    linarith

end OMA.X_mo_347325

open OMA.X_mo_347325

theorem OMA.solution : type_of% @OMA.S_mo_347325.main := by
  refine ⟨homogeneous_sup,?_⟩
  let r : Fin 2 → Fin 2 → ℝ := ![![0,1],![1,0]]
  let s : Fin 2 → Fin 2 → ℝ := ![![1,0],![0,1]]
  have hr : IsKernel r := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [r]
    · intro i
      fin_cases i <;> norm_num [r,Fin.sum_univ_two]
  have hs : IsKernel s := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [s]
    · intro i
      fin_cases i <;> norm_num [s,Fin.sum_univ_two]
  have he (g : Fin 2 → ℝ) : energy r g = (g 0 - g 1)^2 := by
    norm_num [energy,weight,r,Fin.sum_univ_two] <;> ring
  have hz (g : Fin 2 → ℝ) : energy s g = 0 := by
    norm_num [energy,weight,s,Fin.sum_univ_two]
  refine ⟨r,s,hr,hs,?_,?_,?_,?_⟩
  · norm_num [total,weight,r,Fin.sum_univ_two]
  · norm_num [total,weight,s,Fin.sum_univ_two]
  · have hh (c : ℝ) (g : Fin 2 → ℝ) :
        ENNReal.ofReal (energy r (c • g)) = ENNReal.ofReal (c^2) * ENNReal.ofReal (energy r g) := by
      rw [he,he, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    apply (homogeneous_sup _ _ hh).2.mpr
    exact ⟨![1,0],by norm_num [he]⟩
  · simp [eta,hz]
