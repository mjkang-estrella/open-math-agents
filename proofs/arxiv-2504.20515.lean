import OMAStatements.S_arxiv_2504_20515

open Matrix Finset OMA.S_arxiv_2504_20515

namespace OMA.X_arxiv_2504_20515

lemma dot_derivative {n : ℕ} {I : Set ℝ} {t : ℝ} {f g : ℝ → Fin n → ℝ} {df dg : Fin n → ℝ}
    (hf : ∀ i, HasDerivWithinAt (fun s => f s i) (df i) I t)
    (hg : ∀ i, HasDerivWithinAt (fun s => g s i) (dg i) I t) :
    HasDerivWithinAt (fun s => f s ⬝ᵥ g s) (df ⬝ᵥ g t + f t ⬝ᵥ dg) I t := by
  have h := HasDerivWithinAt.fun_sum (u := univ) fun i (_ : i ∈ univ) => (hf i).mul (hg i)
  simpa only [dotProduct,sum_add_distrib,add_comm,mul_comm,Finset.sum_apply,Pi.mul_apply] using h

lemma matrix_derivative {n : ℕ} {I : Set ℝ} {t : ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    {f : ℝ → Fin n → ℝ} {df : Fin n → ℝ}
    (hf : ∀ i, HasDerivWithinAt (fun s => f s i) (df i) I t) (i : Fin n) :
    HasDerivWithinAt (fun s => (A *ᵥ f s) i) ((A *ᵥ df) i) I t := by
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply] using
    HasDerivWithinAt.fun_sum (u := univ) (fun j _ => (hf j).const_mul (A i j))

end OMA.X_arxiv_2504_20515

open OMA.X_arxiv_2504_20515

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_20515.main := by
  intro n m hm A ha q p I hI hq hp hdq hdp t u ht hu
  have skew (v : Fin n → ℝ) : v ⬝ᵥ (A *ᵥ v) = 0 := by
    have e := dotProduct_transpose_mulVec A v v
    rw [ha,neg_mulVec,dotProduct_neg] at e
    linarith
  let L (s : ℝ) := multiplier m A (q s) (p s)
  let E (s : ℝ) := firstIntegral m A (q s) (p s)
  have hE (s : ℝ) (h : s ∈ I) : HasDerivWithinAt E 0 I s := by
    let v := p s
    let w := q s
    let av := A *ᵥ v
    let aw := A *ᵥ w
    let dp := av + L s • w
    let dq := m⁻¹ • v
    have Hq : ∀ i, HasDerivWithinAt (fun t => q t i) (dq i) I s := hdq s h
    have Hp : ∀ i, HasDerivWithinAt (fun t => p t i) (dp i) I s := hdp s h
    have hpp : dp ⬝ᵥ v = 0 := by
      dsimp [dp]
      rw [add_dotProduct,smul_dotProduct,dotProduct_comm av,show v ⬝ᵥ av = 0 from skew _,
        dotProduct_comm w,show v ⬝ᵥ w = 0 from hp s h,smul_zero,add_zero]
    have hpq : dp ⬝ᵥ aw = av ⬝ᵥ aw := by
      dsimp [dp]
      rw [add_dotProduct,smul_dotProduct,show w ⬝ᵥ aw = 0 from skew _,smul_zero,add_zero]
    have hqq : v ⬝ᵥ (A *ᵥ dq) = 0 := by
      dsimp [dq]
      rw [mulVec_smul,dotProduct_smul,skew,smul_zero]
    have hAP : av ⬝ᵥ (A *ᵥ dp) = L s * (av ⬝ᵥ aw) := by
      dsimp [dp]
      rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,skew,zero_add,smul_eq_mul]
    have hL : HasDerivWithinAt L (av ⬝ᵥ aw) I s := by
      have H := (dot_derivative Hp (matrix_derivative A Hq)).sub
        ((dot_derivative Hp Hp).const_mul (m⁻¹ : ℝ))
      change HasDerivWithinAt L
        (dp ⬝ᵥ aw+v ⬝ᵥ (A *ᵥ dq)-m⁻¹*(dp ⬝ᵥ v+v ⬝ᵥ dp)) I s at H
      rwa [hpq,hqq,hpp,dotProduct_comm v dp,hpp,add_zero,add_zero,mul_zero,sub_zero] at H
    have H := (dot_derivative (matrix_derivative A Hp) (matrix_derivative A Hp)).sub (hL.pow 2)
    have he : (A *ᵥ dp) ⬝ᵥ av + av ⬝ᵥ (A *ᵥ dp) - (2 : ℝ)*L s^1*(av ⬝ᵥ aw) = 0 := by
      rw [dotProduct_comm (A *ᵥ dp),hAP]
      ring
    change HasDerivWithinAt E
      ((A *ᵥ dp) ⬝ᵥ av + av ⬝ᵥ (A *ᵥ dp) - (2 : ℝ)*L s^1*(av ⬝ᵥ aw)) I s at H
    rwa [he] at H
  have hb := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hE (fun _ _ => by simp) hu ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hb) (norm_nonneg _)))
