import OMAStatements.S_arxiv_2101_06705

open Set OMA.S_arxiv_2101_06705

namespace OMA.X_arxiv_2101_06705

private theorem square_parity (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rw [pow_two,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]

private theorem ratio_abs (x y : ℤ) (h : 0 < x * y) :
    (x : ℚ) / (y : ℚ) = (x.natAbs : ℚ) / (y.natAbs : ℚ) := by
  obtain ⟨hx,hy⟩ | ⟨hx,hy⟩ := mul_pos_iff.mp h
  · have e₁ : (x.natAbs : ℚ) = x := by
      simpa using congrArg (fun t : ℤ => (t : ℚ)) (Int.natAbs_of_nonneg hx.le)
    have e₂ : (y.natAbs : ℚ) = y := by
      simpa using congrArg (fun t : ℤ => (t : ℚ)) (Int.natAbs_of_nonneg hy.le)
    rw [e₁,e₂]
  · have e₁ : (x.natAbs : ℚ) = -(x : ℚ) := by
      rw [← Int.natAbs_neg x]
      simpa using congrArg (fun t : ℤ => (t : ℚ)) (Int.natAbs_of_nonneg (neg_nonneg.mpr hx.le))
    have e₂ : (y.natAbs : ℚ) = -(y : ℚ) := by
      rw [← Int.natAbs_neg y]
      simpa using congrArg (fun t : ℤ => (t : ℚ)) (Int.natAbs_of_nonneg (neg_nonneg.mpr hy.le))
    rw [e₁,e₂, neg_div_neg_eq]

end OMA.X_arxiv_2101_06705

open OMA.X_arxiv_2101_06705

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06705.main := by
  intro S m hm
  ext a
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hS,h1,t,f,hf,he,ha⟩
    have hpar : t % 2 = (f : ℤ) % 2 := by
      rw [← square_parity t, ← square_parity (f : ℤ)]
      omega
    let x : ℤ := (t + f) / 2
    let y : ℤ := (t - f) / 2
    have hx : 2 * x = t + f := by dsimp [x]; omega
    have hy : 2 * y = t - f := by dsimp [y]; omega
    have hxy : x * y = m := by
      have h : (2*x)*(2*y) = (t + f)*(t - f) := by rw [hx,hy]
      nlinarith only [h, he]
    have hpos : 0 < x * y := by rw [hxy]; exact_mod_cast hm
    have hxn : x ≠ 0 := left_ne_zero_of_mul (ne_of_gt hpos)
    have hyn : y ≠ 0 := right_ne_zero_of_mul (ne_of_gt hpos)
    have hm' : m = x.natAbs * y.natAbs := by
      simpa [Int.natAbs_mul] using (congrArg Int.natAbs hxy).symm
    have hx' : (2 : ℚ) * x = (t : ℚ) + (f : ℚ) := by exact_mod_cast hx
    have hy' : (2 : ℚ) * y = (t : ℚ) - (f : ℚ) := by exact_mod_cast hy
    rw [← hx', ← hy', mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0), ratio_abs x y hpos] at ha
    refine ⟨hS,h1,x.natAbs,y.natAbs, Int.natAbs_pos.mpr hxn, Int.natAbs_pos.mpr hyn, ?_,hm',ha⟩
    intro h
    rw [h, div_self (by exact_mod_cast Int.natAbs_ne_zero.mpr hyn)] at ha
    exact h1 ha
  · rintro ⟨hS,h1,d,e,hd,he,hde,hm',ha⟩
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    have hmZ : (m : ℤ) = (d : ℤ) * (e : ℤ) := by exact_mod_cast hm'
    refine ⟨hS,h1,?_⟩
    rcases lt_or_gt_of_ne hde with hlt | hgt
    · let f := e - d
      have hF : (f : ℤ) = (e : ℤ) - d := by exact_mod_cast Nat.cast_sub hlt.le
      have hFQ : (f : ℚ) = (e : ℚ) - d := by exact_mod_cast Nat.cast_sub hlt.le
      refine ⟨-((d : ℤ) + e), f, Nat.sub_pos_of_lt hlt, ?_, ?_⟩
      · rw [hF, hmZ]
        ring
      · rw [ha]
        push_cast
        rw [hFQ]
        ring_nf <;> field_simp [heq] <;> ring
    · let f := d - e
      have hF : (f : ℤ) = (d : ℤ) - e := by exact_mod_cast Nat.cast_sub hgt.le
      have hFQ : (f : ℚ) = (d : ℚ) - e := by exact_mod_cast Nat.cast_sub hgt.le
      refine ⟨(d : ℤ) + e, f, Nat.sub_pos_of_lt hgt, ?_, ?_⟩
      · rw [hF, hmZ]
        ring
      · rw [ha]
        push_cast
        rw [hFQ]
        ring_nf <;> field_simp [heq] <;> ring
