import OMAStatements.S_mo_352808

open OMA.S_mo_352808 Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_352808.main := by
  intro m hm h h0
  letI : NeZero m := ⟨by omega⟩
  let C := cartan m h
  let L : Matrix (Fin m) (Fin m) ℚ := fun k r => if r ≤ k then 1 else 0
  let U : Matrix (Fin m) (Fin m) ℚ := fun r t => if r ≤ t then h (t.val-r.val) else 0
  have hLU : L*U = C := by
    ext k t
    rw [Matrix.mul_apply]
    change (∑ r : Fin m, (if r ≤ k then (1:ℚ) else 0) *
      (if r ≤ t then (h (t.val-r.val) : ℚ) else 0)) = _
    simp_rw [ite_mul,one_mul,zero_mul,← ite_and]
    rw [← sum_filter]
    change _ = ∑ i ∈ Ico (t.val-k.val) (t.val+1), (h i : ℚ)
    refine sum_bij (fun r _ => t.val-r.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      have hrt := (mem_filter.mp hr).2
      have h₁ : r.val ≤ k.val := hrt.1
      have h₂ : r.val ≤ t.val := hrt.2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro a ha b hb e
      have h₁ : a.val ≤ t.val := (mem_filter.mp ha).2.2
      have h₂ : b.val ≤ t.val := (mem_filter.mp hb).2.2
      apply Fin.ext
      omega
    · intro i hi
      have hI := mem_Ico.mp hi
      let r : Fin m := ⟨t.val-i,by have := t.isLt; omega⟩
      refine ⟨r,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change t.val-i ≤ k.val ∧ t.val-i ≤ t.val
        omega
      · change t.val-(t.val-i)=i
        omega
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (by
      intro i j e
      have he : i < j := e
      simp [L,not_le.mpr he])]
    simp [L]
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := U) (by
      intro i j e
      have he : j < i := e
      simp [U,not_le.mpr he])]
    simp [U,h0]
  have hC : IsUnit C.det := by rw [← hLU,det_mul,hL,hU,mul_one]; exact isUnit_one
  let e : Fin m → ℚ := Pi.single 0 1
  have he : C *ᵥ e = fun _ => 1 := by
    change C *ᵥ Pi.single 0 1 = _
    rw [Matrix.mulVec_single_one]
    funext i
    simp [C,cartan,h0]
  have hi : C⁻¹ *ᵥ (fun _ => 1) = e := by
    rw [← he,mulVec_mulVec,nonsing_inv_mul _ hC,one_mulVec]
  unfold magnitude
  change ∑ k, ∑ t, C⁻¹ k t = 1
  have hsum (k : Fin m) : (∑ t, C⁻¹ k t) = e k := by
    simpa [Matrix.mulVec,dotProduct] using congrFun hi k
  simp_rw [hsum]
  simp [e]
