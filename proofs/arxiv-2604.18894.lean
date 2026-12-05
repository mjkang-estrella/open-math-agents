import OMAStatements.S_arxiv_2604_18894

open Matrix OMA.S_arxiv_2604_18894

namespace OMA.X_arxiv_2604_18894

private theorem a_inv (x : ℝ) : (A x)⁻¹ = !![1, -x; 0, 1] := by
  apply Matrix.inv_eq_left_inv
  rw [A, Matrix.mul_fin_two]
  simp only [mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add, neg_add_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

private theorem conjugations (x : ℝ) :
    (A x)⁻¹ * As1 * A x = !![0, -2*x-1; 0, 2] ∧
    (A x)⁻¹ * As2 * A x = !![1-x, 1-x^2; 1, 1+x] := by
  constructor <;> rw [a_inv] <;>
    simp only [A, As1, As2, Matrix.mul_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp <;> ring

private theorem feasible_iff (x : ℝ) : Feasible x ↔ x ∈ Set.Icc (-1:ℝ) (-1/2) := by
  unfold Feasible
  rw [(conjugations x).1, (conjugations x).2]
  constructor
  · rintro ⟨h₁,h₂⟩
    have ha : 0 ≤ -2*x-1 := h₁ 0 1
    have hb : 0 ≤ 1+x := h₂ 1 1
    exact ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨hl,hr⟩ := h
    have hsq := mul_nonneg (show 0 ≤ 1+x by linarith) (show 0 ≤ 1-x by linarith)
    have hxneg : x ≤ 0 := by linarith
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [abs_of_nonpos hxneg] <;> nlinarith

private theorem gram_entries (x : ℝ) :
    (A x)ᵀ * G * A x = !![2, 1+2*x; 1+2*x, 2+2*x+2*x^2] := by
  have hT : (A x)ᵀ = !![1,0;x,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hT]
  simp only [A,G,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem trace_formula (x : ℝ) : f x = 4+2*x+2*x^2 := by
  rw [f, gram_entries, Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.diag]
  <;> ring

end OMA.X_arxiv_2604_18894

open OMA.X_arxiv_2604_18894 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main := by
  refine ⟨conjugations, feasible_iff, trace_formula, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩
  · rw [feasible_iff]
    constructor <;> norm_num
  · intro x hx
    obtain ⟨hl,hr⟩ := (feasible_iff x).mp hx
    have hneg : x < 0 := by linarith
    have hprod := mul_nonpos_of_nonpos_of_nonneg hneg.le (show 0 ≤ x+1 by linarith)
    rw [trace_formula, trace_formula]
    refine ⟨by nlinarith, fun he => ?_⟩
    have hh : x*(x+1)=0 := by nlinarith
    exact (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_left hneg.ne))
  · rw [feasible_iff]
    constructor <;> norm_num
  · intro x hx
    rw [trace_formula, trace_formula]
    refine ⟨by nlinarith [sq_nonneg (x+1/2)], fun he => ?_⟩
    have hh : (x+1/2)^2=0 := by nlinarith
    have hz := (sq_eq_zero_iff).mp hh
    linarith
  · convert conjugations (-1) using 1 <;> norm_num
  · intro x
    rw [gram_entries]
    constructor
    · intro h
      have he : 1+2*x=0 := h (show (0:Fin 2) ≠ 1 by decide)
      linarith
    · rintro rfl i j hij
      fin_cases i <;> fin_cases j <;> norm_num at *
