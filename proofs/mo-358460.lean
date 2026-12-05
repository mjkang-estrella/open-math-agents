import OMAStatements.S_mo_358460

open OMA.S_mo_358460 in
theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  classical
  intro G _ _ n _ _ ρ w f
  have reindex (g : _) :
      (∑ x, f (g⁻¹*x) • (ρ x : Matrix n n ℂ)) =
        (ρ g : Matrix n n ℂ) * OMA.S_mo_358460.fourier f ρ := by
    rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun x => f (g⁻¹*x) • (ρ x : Matrix n n ℂ))]
    simp [OMA.S_mo_358460.fourier, Finset.mul_sum, Matrix.mul_smul, mul_assoc]
  unfold laplacian OMA.S_mo_358460.fourier
  simp only [mul_sub,Finset.sum_sub_distrib,sub_smul,Finset.sum_smul,Finset.sum_sub_distrib,
    sub_mul,smul_mul_assoc,one_mul,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    simp [mul_smul, Finset.smul_sum]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simpa only [mul_smul,← Finset.smul_sum,smul_mul_assoc,OMA.S_mo_358460.fourier] using congrArg (fun m => w g • m) (reindex g)
