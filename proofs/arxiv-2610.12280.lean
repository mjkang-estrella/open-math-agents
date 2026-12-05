import OMAStatements.S_arxiv_2610_12280

open OMA.S_arxiv_2610_12280

namespace OMA.X_arxiv_2610_12280

private theorem log_mul {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (x y : Rˣ) :
    logDerivative δ (x*y) = logDerivative δ x + logDerivative δ y := by
  have hx : (x:R) * (↑x⁻¹:R) = 1 := by simp
  have hy : (y:R) * (↑y⁻¹:R) = 1 := by simp
  simp only [logDerivative,Units.val_mul,mul_inv_rev,(Derivation.leibniz δ),smul_eq_mul]
  calc
    _ = (δ (x:R) * (↑x⁻¹:R))*((y:R)*(↑y⁻¹:R)) +
        (δ (y:R) * (↑y⁻¹:R))*((x:R)*(↑x⁻¹:R)) := by ring
    _ = _ := by rw [hx,hy,mul_one,mul_one]

private theorem log_inv {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (x : Rˣ) :
    logDerivative δ x⁻¹ = -logDerivative δ x := by
  have hx := log_mul δ x x⁻¹
  have h0 : logDerivative δ (1 : Rˣ) = 0 := by simp [logDerivative]
  rw [mul_inv_cancel,h0] at hx
  linear_combination -hx

end OMA.X_arxiv_2610_12280

open OMA.X_arxiv_2610_12280

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280.main := by
  intro K L _ _ ι σ τ δ d hσ hτ hι hd
  have hi (x : Kˣ) : logDerivative d (Units.map ι.toMonoidHom x) = ι (logDerivative δ x) := by
    simp only [logDerivative, ← map_inv,Units.coe_map,RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe,hd,map_mul]
  have hs (x : Kˣ) : logDerivative δ (Units.map σ.toMonoidHom x) = σ (logDerivative δ x) := by
    unfold logDerivative
    rw [← map_inv]
    change δ (σ (x:K)) * σ (↑x⁻¹ : K) = σ _
    rw [hσ,map_mul]
  have ht (x : Lˣ) : logDerivative d (Units.map τ.toMonoidHom x) = τ (logDerivative d x) := by
    unfold logDerivative
    rw [← map_inv]
    change d (τ (x:L)) * τ (↑x⁻¹ : L) = τ _
    rw [hτ,map_mul]
  constructor
  · rintro _ ⟨h,rfl⟩
    exact ⟨logDerivative δ h,by rw [div_eq_mul_inv,log_mul,log_inv,hs,sub_eq_add_neg]⟩
  · intro α x hx
    have he := congrArg (logDerivative d) hx
    rw [ht,log_mul,hi] at he
    exact sub_eq_iff_eq_add.mpr he
