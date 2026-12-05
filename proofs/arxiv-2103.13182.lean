import OMAStatements.S_arxiv_2103_13182

open OMA.S_arxiv_2103_13182

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182.main := by
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · intro k
    obtain ⟨z, hz⟩ := (Int.even_mul_succ_self (d-k))
    refine ⟨z + k*(d-k+1), ?_⟩
    have h := congrArg (fun x : ℤ => (x : ℚ)) hz
    push_cast at h ⊢
    unfold bound
    linarith only [h, show ((d : ℚ)+k)*((d : ℚ)-k+1) =
      ((d : ℚ)-k)*((d : ℚ)-k+1)+2*k*((d : ℚ)-k+1) by ring]
  · intro a ha b hb hab
    have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha.1
    have hb' : (a : ℚ) < b := by exact_mod_cast hab
    unfold bound
    nlinarith only [mul_pos (sub_pos.mpr hb') (show 0 < (b : ℚ) + a - 1 by linarith)]
  · intro k hk _
    have hd' : (4 : ℚ) ≤ d := by exact_mod_cast hd
    have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
    have hne : (d : ℚ) + k - 2 ≠ 0 := by linarith
    have he : bound (d-1) (k-1) * ((d : ℚ) + k) / ((d : ℚ) + k - 2) =
      ((d : ℚ)+k)*((d : ℚ)-k+1)/2 := by
      unfold bound
      push_cast
      field_simp [hne]
      ring
    rw [he]
    unfold bound
    push_cast
    nlinarith only [hk']
