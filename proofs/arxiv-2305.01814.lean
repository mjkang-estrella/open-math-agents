import OMAStatements.S_arxiv_2305_01814

open MvPolynomial Finset OMA.S_arxiv_2305_01814

namespace OMA.X_arxiv_2305_01814

private theorem poisson_add (H u v : P) : poisson H (u+v) = poisson H u+poisson H v := by
  simp only [poisson,map_add,mul_add]
  ring

private theorem poisson_C_mul (H u : P) (d : ℝ) : poisson H (C d*u) = C d*poisson H u := by
  simp only [poisson,pderiv_C_mul]
  ring

private theorem one_step (s : ℝ) (k i j : ℕ) (hk : 2 ≤ k) :
    poisson (ξ^2+C s*x^k) (C ((2*((i:ℝ)+1))⁻¹)*(x^(i+1)*ξ^(2*j+1))) =
      x^i*ξ^(2*(j+1))-C (reductionFactor s k i j)*x^(i+k)*ξ^(2*j) := by
  have hx₁ : pderiv false x = 1 := pderiv_X_self _
  have hx₀ : pderiv true x = 0 := pderiv_X_of_ne (by decide)
  have hξ₁ : pderiv true ξ = 1 := pderiv_X_self _
  have hξ₀ : pderiv false ξ = 0 := pderiv_X_of_ne (by decide)
  simp only [poisson,map_add,pderiv_C_mul,pderiv_mul,pderiv_C,pderiv_pow,hx₁,hx₀,hξ₁,hξ₀,
    Nat.add_sub_cancel, Nat.reduceSub,mul_zero,zero_mul,add_zero,zero_add,mul_one,pow_one]
  have htwo : (↑(2:ℕ):P) = C (2:ℝ) := by
    rw [← Nat.cast_ofNat (R := ℝ),map_natCast]
  have he₁ : (↑(i+1):P) = C ((i:ℝ)+1) := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,map_natCast]
  have he₂ : (↑(2*j+1):P) = C (2*(j:ℝ)+1) := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_ofNat (R := ℝ),← Nat.cast_mul,← Nat.cast_add,map_natCast]
  have he₃ : (↑k:P) = C (k:ℝ) := (map_natCast C k).symm
  rw [htwo,he₁,he₂,he₃]
  have hi : (i:ℝ)+1 ≠ 0 := by positivity
  have hC₁ : (2:ℝ)*((2*((i:ℝ)+1))⁻¹)*((i:ℝ)+1) = 1 := by
    field_simp
  have hC₂ : s*(k:ℝ)*(2*((i:ℝ)+1))⁻¹*(2*(j:ℝ)+1) = reductionFactor s k i j := by
    simp [reductionFactor,div_eq_mul_inv]
    ring
  have hx : x^(k-1)*x^(i+1) = x^(i+k) := by rw [← pow_add]; congr 1; omega
  have hξ : ξ*ξ^(2*j+1) = ξ^(2*(j+1)) := by rw [← pow_succ']; congr 1
  calc
    _ = C ((2:ℝ)*((2*((i:ℝ)+1))⁻¹)*((i:ℝ)+1)) * x^i*(ξ*ξ^(2*j+1)) -
        C (s*(k:ℝ)*(2*((i:ℝ)+1))⁻¹*(2*(j:ℝ)+1)) * (x^(k-1)*x^(i+1))*ξ^(2*j) := by
      simp only [map_mul]
      ring
    _ = _ := by rw [hC₁,hC₂,map_one,one_mul,hx,hξ]

end OMA.X_arxiv_2305_01814

open OMA.X_arxiv_2305_01814

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01814.main := by
  intro s k i j _ hk hj
  clear hj
  induction j generalizing i with
  | zero =>
    simp [reductionPolynomial,poisson]
  | succ j ih =>
    rw [reductionPolynomial,poisson_add,one_step _ _ _ _ hk,poisson_C_mul]
    have h := ih (i+k)
    rw [h,Finset.prod_range_succ']
    have he :
        (∏ p ∈ range j, reductionFactor s k (i+(p+1)*k) (j+1-1-(p+1))) =
          ∏ p ∈ range j, reductionFactor s k (i+k+p*k) (j-1-p) := by
      apply prod_congr rfl
      intro p _
      rw [show i+(p+1)*k = i+k+p*k by ring]
      congr 1
      omega
    rw [he,map_mul]
    simp only [Nat.zero_mul,add_zero,Nat.add_sub_cancel,Nat.sub_zero]
    have ha : i+k+k*j = i+k*(j+1) := by ring
    rw [ha]
    ring
