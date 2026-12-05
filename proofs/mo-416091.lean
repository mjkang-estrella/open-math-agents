import OMAStatements.S_mo_416091

import Mathlib
open OMA.S_mo_416091
open scoped Matrix Matrix.Norms.L2Operator
theorem OMA.solution : type_of% @OMA.S_mo_416091.main := by
  classical
  let m : Mat := !![0,0;4,0]
  let n : Mat := !![1,0;0,0]
  let k (g : ℤ) : Mat := !![0,4;4,(g:ℂ)]
  have hex (g : ℤ) : k g*n = m := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [k,n,m,Matrix.mul_apply,Fin.sum_univ_two]
  have hstar (g : ℤ) : star (k g) = k g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  refine ⟨m,n,k,⟨0,by norm_num,fun g => by simp [hex,traceNorm]⟩,?_⟩
  rintro ⟨rep,B,h⟩
  let e (i : Fin 2) : Mat →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i i)
  let C := 4*(‖e 0‖+‖e 1‖)*B
  obtain ⟨N,hN⟩ := exists_nat_gt C
  let g : ℤ := N
  let x := rep g
  obtain ⟨hg,ht,hB⟩ := h g
  have hk : k g ∈ ({k g,star (k g)} : Set Mat).centralizer := by
    intro y hy
    have : y = k g := by simpa [hstar] using hy
    rw [this]
  have hcomm : k g*x = x*k g := hg _ hk
  have hentry := congrArg (fun Z : Mat => (Z 1 0).re) hcomm
  have hr : (N:ℝ)*(x 1 0).re = 4*((x 1 1).re-(x 0 0).re) := by
    norm_num [k,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,g] at hentry
    linarith
  have diag (i : Fin 2) : |(x i i).re| ≤ ‖e i‖*B :=
    (Complex.abs_re_le_norm _).trans (((e i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _)))
  have htrace : traceNorm (m-x*n) =
      Real.sqrt (((x 0 0).re^2+(x 0 0).im^2+(4-(x 1 0).re)^2+(x 1 0).im^2)/2) := by
    unfold traceNorm
    congr 1
    norm_num [m,n,Matrix.trace,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.star_def] <;> ring
  change traceNorm (m-x*n) < 1 at ht
  rw [htrace] at ht
  have ht' := (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mp ht
  have hx : 1 < (x 1 0).re := by
    by_contra! hn
    have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤3) (show 3 ≤ 4-(x 1 0).re by linarith)
    nlinarith [sq_nonneg (x 0 0).re,sq_nonneg (x 0 0).im,sq_nonneg (x 1 0).im]
  have d0 := (abs_le.mp (diag 0)).1
  have d1 := (abs_le.mp (diag 1)).2
  dsimp [C] at hN
  nlinarith [mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg (α:=ℝ) N)]
