import OMAStatements.S_arxiv_2010_03340

open OMA.S_arxiv_2010_03340 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_03340.main := by
  classical
  intro m L η δ hL hη hη' hδ hm ⟨c,hc,hgrow⟩
  let b (n : ℕ) := m (timeGrid L η n)
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hb (n : ℕ) : b n ≤ b (n+1) := by apply hm; simp [timeGrid,Nat.cast_succ,add_div]
  let e := δ/2
  have he : 0 < e := by dsimp [e]; positivity
  let M := (c+1)*(1+e)/e
  let good (n : ℕ) := b (n+1)-b n ≤ M
  have bound (n : ℕ) : ((n:ℝ)-(Nat.count good n:ℝ))*M ≤ b n-b 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.count_succ,Nat.cast_succ]
      by_cases h : good n
      · simp only [if_pos h,Nat.cast_add,Nat.cast_one]; linarith [hb n]
      · simp only [if_neg h,Nat.add_zero]; change ¬ b (n+1)-b n ≤ M at h; nlinarith
  have countBound (n : ℕ) : (n:ℝ) ≤ (1+e)*Nat.count good n := by
    have h := (bound n).trans (hgrow n)
    change _*((c+1)*(1+e)/e) ≤ _ at h
    rw [← mul_div_assoc,div_le_iff₀ he] at h
    apply (mul_le_mul_iff_left₀ (show 0<c+1 by linarith)).mp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) he.le]
  have inf : (Set.ofPred good).Infinite := by
    intro fin
    obtain ⟨n,hn⟩ := exists_nat_gt ((1+e)*fin.toFinset.card)
    have card : Nat.count good n ≤ fin.toFinset.card := by
      rw [Nat.count_eq_card_filter_range]
      apply Finset.card_le_card
      intro i hi
      exact fin.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
    have card' : (Nat.count good n:ℝ) ≤ fin.toFinset.card := by exact_mod_cast card
    nlinarith [countBound n,mul_le_mul_of_nonneg_left card' (show 0≤1+e by linarith)]
  let k := Nat.nth good
  have hk (j : ℕ) : (k j:ℝ) ≤ (1+e)*j := by simpa [k,Nat.count_nth_of_infinite inf] using countBound (k j)
  refine ⟨k,Nat.nth_strictMono inf,?_,M,?_⟩
  · apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun n => by dsimp [timeGrid]; positivity))
    filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop (R := ℝ) (eventually_gt_atTop (η*L/e))] with j hj hj'
    change η*L/e < (j:ℝ) at hj'
    rw [div_lt_iff₀ he] at hj'
    have hjr : (0:ℝ)<j := by exact_mod_cast hj
    dsimp [timeGrid]
    rw [div_le_div_iff₀ hjr hL']
    have hcancel : ((k j:ℝ)/L)*L = k j := div_mul_cancel₀ _ hL'.ne'
    dsimp [e] at hk hj'
    nlinarith [hk j]
  · intro j
    have hg : good (k j) := Nat.nth_mem_of_infinite inf j
    have eq (n : ℕ) : timeGrid L η (n+1)=timeGrid L η n+1/L := by simp [timeGrid,Nat.cast_succ,add_div,add_assoc]
    rw [← eq]
    exact ⟨sub_nonneg.mpr (hb _),hg⟩
