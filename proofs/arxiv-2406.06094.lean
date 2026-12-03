import OMAStatements.S_arxiv_2406_06094

open Matrix OMA.S_arxiv_2406_06094

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d last hd _ hD hB
  let X : Matrix ι ι ℤ := ((U⁻¹ : (Matrix ι ι ℤ)ˣ) : Matrix ι ι ℤ)
  let Y : Matrix ι ι ℤ := ((V⁻¹ : (Matrix ι ι ℤ)ˣ) : Matrix ι ι ℤ)
  have hUX : (U : Matrix ι ι ℤ) * X = 1 := U.mul_inv
  have hVY : (V : Matrix ι ι ℤ) * Y = 1 := V.mul_inv
  have hDmul (B' : Matrix ι ι ℤ) (n : ℤ) (hb : A * B' = n • (1 : Matrix ι ι ℤ)) :
      diagonal d * (Y * B' * X) = n • (1 : Matrix ι ι ℤ) := by
    rw [← hD]
    calc
      _ = (U:Matrix ι ι ℤ) * A * ((V:Matrix ι ι ℤ)*Y) * B' * X := by noncomm_ring
      _ = _ := by
        rw [hVY,Matrix.mul_one,Matrix.mul_assoc (U:Matrix ι ι ℤ),hb]
        rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hUX]
  have hlast (B' : Matrix ι ι ℤ) (n : ℤ) (hb : A * B' = n • (1 : Matrix ι ι ℤ)) :
      d last * (Y*B'*X) last last = n := by
    have h := congrArg (fun M : Matrix ι ι ℤ => M last last) (hDmul B' n hb)
    simpa [diagonal_mul,Matrix.smul_apply] using h
  refine ⟨fun B' n hb => ⟨_,(hlast B' n hb).symm⟩,?_⟩
  intro p hp
  by_contra! h
  have hall (i j : ι) : (p:ℤ) ∣ B i j := by
    obtain ⟨k,v,hv⟩ := h j
    refine ⟨v (.some i),?_⟩
    have he := congrFun hv (.some i)
    simpa [dualColumn,omittedDirection,Pi.smul_apply] using he
  have hlastB := hlast B (d last) hB
  have hone : (Y*B*X) last last = 1 := by
    apply mul_left_cancel₀ (hd last).ne'
    simpa using hlastB
  have hprod (i j : ι) : (p:ℤ) ∣ (Y*B) i j := by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_right (hall k j) _)
  have hprod' : (p:ℤ) ∣ (Y*B*X) last last := by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_left (hprod last k) _)
  rw [hone] at hprod'
  have hnat : p ∣ 1 := by exact_mod_cast hprod'
  exact hp.ne_one (Nat.dvd_one.mp hnat)
