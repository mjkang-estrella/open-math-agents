import OMAStatements.S_mo_236606

open Matrix Polynomial OMA.S_mo_236606

theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  classical
  intro m r Q a d₁ d₂ t hQ hQt ha hd hl
  dsimp only
  let A := Q * diagonal a * Qᵀ
  let D := fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
    (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
  let U := fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
  let W := Qᵀ*U
  let l (i : Index m r) := t-d₁-a i
  let L := diagonal l
  let J := diagonal (fun i => (l i)⁻¹)
  let c := d₂-d₁
  let T : Matrix (Index m r) (Index m r) ℝ := t • 1 - (A+D)
  change (A+D).charpoly.eval t = (∏ i, l i)*det (1-c • (Wᵀ*J*W))
  have hU : U*Uᵀ = fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0
      (1 : Matrix (Fin r) (Fin r) ℝ) := by
    dsimp only [U]
    rw [transpose_fromRows,fromRows_mul_fromCols]
    simp
  have hD : D = d₁ • 1 + c • (U*Uᵀ) := by
    rw [hU,← fromBlocks_one (l := Fin m) (m := Fin r),fromBlocks_smul,fromBlocks_smul,
      fromBlocks_add]
    simp [D,c,sub_smul]
  have hA : Qᵀ*A*Q = diagonal a := by
    calc
      _ = (Qᵀ*Q)*diagonal a*(Qᵀ*Q) := by simp [A,mul_assoc]
      _ = _ := by rw [hQ,one_mul,mul_one]
  have hI (s : ℝ) : Qᵀ*(s • 1 : Matrix (Index m r) (Index m r) ℝ)*Q = s • 1 := by
    rw [mul_smul_comm,smul_mul_assoc,mul_one,hQ]
  have hW : Wᵀ = Uᵀ*Q := by simp [W,transpose_mul]
  have hDt : Qᵀ*D*Q = d₁ • 1 + c • (W*Wᵀ) := by
    rw [hD,Matrix.mul_add,Matrix.add_mul,hI,mul_smul_comm,smul_mul_assoc,hW]
    simp only [W,Matrix.mul_assoc]
  have hL : (t • 1 : Matrix (Index m r) (Index m r) ℝ) - diagonal a - d₁ • 1 = L := by
    rw [smul_one_eq_diagonal,smul_one_eq_diagonal,diagonal_sub,diagonal_sub]
    congr 1
    funext i
    change t-a i-d₁ = t-d₁-a i
    ring
  have hT : Qᵀ*T*Q = L - c • (W*Wᵀ) := by
    calc
      _ = Qᵀ*(t • 1)*Q - Qᵀ*A*Q - Qᵀ*D*Q := by dsimp [T]; noncomm_ring
      _ = _ := by rw [hI,hA,hDt,← sub_sub,hL]
  have hdet : (Qᵀ*T*Q).det = T.det := by
    calc
      _ = (Qᵀ.det*Q.det)*T.det := by rw [det_mul,det_mul]; ring
      _ = _ := by rw [← det_mul,hQ,det_one,one_mul]
  have hLJ : L*J=1 := by
    change diagonal l * diagonal (fun i => (l i)⁻¹) = _
    rw [diagonal_mul_diagonal]
    have he : (fun i => l i * (l i)⁻¹) = (fun _ : Index m r => (1:ℝ)) :=
      funext fun i => mul_inv_cancel₀ (hl i)
    rw [he,diagonal_one]
  let B := c • (J*W)
  have hB : L*B = c • W := by
    rw [show B = c • (J*W) from rfl,Matrix.mul_smul,← Matrix.mul_assoc,hLJ,Matrix.one_mul]
  have hfact : L - c • (W*Wᵀ) = L*(1-B*Wᵀ) := by
    rw [Matrix.mul_sub,mul_one,← Matrix.mul_assoc,hB,Matrix.smul_mul]
  have hlast : Wᵀ*B = c • (Wᵀ*J*W) := by
    rw [show B = c • (J*W) from rfl,Matrix.mul_smul,Matrix.mul_assoc]
  rw [eval_charpoly,Matrix.scalar_apply,← smul_one_eq_diagonal]
  change T.det = _
  rw [← hdet,hT,hfact,det_mul,det_one_sub_mul_comm,hlast]
  simp [L,det_diagonal]
