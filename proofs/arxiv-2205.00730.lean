import OMAStatements.S_arxiv_2205_00730

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hcont hconv hbdd
  let s := Icc (0 : ℝ) 1
  let f (x : ℝ) := ⨆ p, F p x
  have lower : LowerSemicontinuousOn f s :=
    lowerSemicontinuousOn_ciSup hbdd (fun p => (hcont p).lowerSemicontinuousOn)
  have convex : ConvexOn ℝ s f := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    apply ciSup_le
    intro p
    exact ((hconv p).2 hx hy ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd x hx) p) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (hbdd y hy) p) hb))
  let chord (x : ℝ) := (1-x)*f 0 + x*f 1
  have major (x : ℝ) (hx : x ∈ s) : f x ≤ chord x := by
    have h := convex.2 (x := 0) (y := 1) (by constructor <;> norm_num)
      (by constructor <;> norm_num) (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
    simpa [smul_eq_mul, chord] using h
  have boundary (x : ℝ) (hx : x ∈ s) (he : f x = chord x) : ContinuousWithinAt f s x := by
    apply tendsto_order.mpr
    refine ⟨lower x hx, ?_⟩
    intro b hb
    have hc : Continuous chord := by dsimp [chord]; fun_prop
    rw [he] at hb
    filter_upwards [self_mem_nhdsWithin, hc.continuousAt.continuousWithinAt (gt_mem_nhds hb)]
      with y hy hyb using (major y hy).trans_lt hyb
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h|h
  · subst x
    exact boundary 0 hx (by simp [chord])
  rcases eq_or_lt_of_le hx.2 with h'|h'
  · subst x
    exact boundary 1 hx (by simp [chord])
  have interiorMem : x ∈ interior s := by simpa [s, interior_Icc] using And.intro h h'
  exact (convex.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds interiorMem)).continuousWithinAt
