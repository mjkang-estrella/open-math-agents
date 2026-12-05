import OMAStatements.S_mo_323612

namespace OMA.X_mo_323612
open Complex
lemma energy (μ a b c k : ℂ) (t : ℝ) (hk : k = t)
    (h0 : μ^2*a-μ*a+(2+k)*a-2*b=0)
    (h1 : μ^2*b-2*a+(4+k)*b-2*c=0)
    (h2 : μ^2*c-μ*c-2*b+(2+k)*c=0)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (ht : 0 ≤ t) :
    0 ≤ μ.re ∧ (0<t → 0<μ.re) := by
  let A := normSq a + normSq b + normSq c
  let D := normSq a + normSq c
  let K := 2*normSq (a-b) + 2*normSq (b-c) + t*A
  have ha := normSq_nonneg a
  have hb := normSq_nonneg b
  have hc := normSq_nonneg c
  have hA : 0 < A := by
    dsimp [A]; rcases h with h|h|h <;> linarith [normSq_pos.mpr h]
  have hD : 0 < D := by
    by_contra! hd
    have ea := normSq_eq_zero.mp (show normSq a=0 by dsimp [D] at hd; linarith)
    have ec := normSq_eq_zero.mp (show normSq c=0 by dsimp [D] at hd; linarith)
    have eb : b=0 := by rw [ea] at h0; linear_combination -h0/2
    simp [ea,eb,ec] at h
  have hab := normSq_nonneg (a-b)
  have hbc := normSq_nonneg (b-c)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK' (e : 0<t) : 0 < K := by dsimp [K]; positivity
  have e : μ^2*(A:ℂ)-μ*(D:ℂ)+(K:ℂ) = 0 := by
    subst k
    dsimp [K,A,D]
    push_cast
    simp only [normSq_eq_conj_mul_self,map_sub]
    linear_combination (starRingEnd ℂ a)*h0 + (starRingEnd ℂ b)*h1 + (starRingEnd ℂ c)*h2
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [pow_two,sub_re,add_re,zero_re,mul_re,mul_im,ofReal_re,ofReal_im,
    zero_mul,mul_zero,sub_zero] at er
  simp only [pow_two,sub_im,add_im,zero_im,mul_im,ofReal_re,ofReal_im,
    zero_mul,mul_zero,zero_add,add_zero] at ei
  by_cases hi : μ.im = 0
  · rw [hi] at er
    have h0 : 0 ≤ μ.re := by
      by_contra! h'
      nlinarith only [er,mul_neg_of_neg_of_pos h' hD,mul_nonneg (sq_nonneg μ.re) hA.le,hK]
    exact ⟨h0,fun ht => lt_of_le_of_ne h0 (by intro hz; rw [← hz] at er; nlinarith [hK' ht])⟩
  · have e : (2*μ.re*A-D)*μ.im=0 := by nlinarith only [ei]
    have e' := (mul_eq_zero.mp e).resolve_right hi
    have pos : 0 < μ.re := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hA.le]
    exact ⟨pos.le,fun _ => pos⟩
end OMA.X_mo_323612
open OMA.S_mo_323612 OMA.X_mo_323612 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_323612.main := by
  refine ⟨?_,?_,?_⟩
  · intro μ v hv eq
    have r0 := congrFun eq (0 : Fin 6)
    have r1 := congrFun eq (1 : Fin 6)
    have r2 := congrFun eq (2 : Fin 6)
    have r3 := congrFun eq (3 : Fin 6)
    have r4 := congrFun eq (4 : Fin 6)
    have r5 := congrFun eq (5 : Fin 6)
    simp only [A₁,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero] at r0 r1 r2 r3 r4 r5
    change 1*v 0+(0*v 1+(0*v 2+(-1*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 0 at r0
    change 0*v 0+(0*v 1+(0*v 2+(0*v 3+(-1*v 4+(0*v 5+(0)))))) = μ*v 1 at r1
    change 0*v 0+(0*v 1+(1*v 2+(0*v 3+(0*v 4+(-1*v 5+(0)))))) = μ*v 2 at r2
    change 2*v 0+(-2*v 1+(0*v 2+(0*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 3 at r3
    change -2*v 0+(4*v 1+(-2*v 2+(0*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 4 at r4
    change 0*v 0+(-2*v 1+(2*v 2+(0*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 5 at r5
    norm_num at r0 r1 r2 r3 r4 r5
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra! e
      obtain ⟨e0,e1,e2⟩ := e
      apply hv
      funext i; fin_cases i <;> simp_all
    have en := energy μ (v 0) (v 1) (v 2) 0 0 (by norm_num)
      (by linear_combination -μ*r0 + r3) (by linear_combination -μ*r1 + r4)
      (by linear_combination -μ*r2 + r5) h (by norm_num)
    exact en.1
  · refine ⟨![1,1,1,1,0,1],fun h => ?_,?_⟩
    · have e := congrFun h 0; norm_num at e
    · funext i; fin_cases i <;> norm_num [A₁,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · intro μ v hv eq
    have r0 := congrFun eq (0 : Fin 6)
    have r1 := congrFun eq (1 : Fin 6)
    have r2 := congrFun eq (2 : Fin 6)
    have r3 := congrFun eq (3 : Fin 6)
    have r4 := congrFun eq (4 : Fin 6)
    have r5 := congrFun eq (5 : Fin 6)
    simp only [A₂,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero] at r0 r1 r2 r3 r4 r5
    change 1*v 0+(0*v 1+(0*v 2+(-1*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 0 at r0
    change 0*v 0+(0*v 1+(0*v 2+(0*v 3+(-1*v 4+(0*v 5+(0)))))) = μ*v 1 at r1
    change 0*v 0+(0*v 1+(1*v 2+(0*v 3+(0*v 4+(-1*v 5+(0)))))) = μ*v 2 at r2
    change 3*v 0+(-2*v 1+(0*v 2+(0*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 3 at r3
    change -2*v 0+(5*v 1+(-2*v 2+(0*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 4 at r4
    change 0*v 0+(-2*v 1+(3*v 2+(0*v 3+(0*v 4+(0*v 5+(0)))))) = μ*v 5 at r5
    norm_num at r0 r1 r2 r3 r4 r5
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra! e
      obtain ⟨e0,e1,e2⟩ := e
      apply hv
      funext i; fin_cases i <;> simp_all
    have en := energy μ (v 0) (v 1) (v 2) 1 1 (by norm_num)
      (by linear_combination -μ*r0 + r3) (by linear_combination -μ*r1 + r4)
      (by linear_combination -μ*r2 + r5) h (by norm_num)
    exact en.2 (by norm_num)
