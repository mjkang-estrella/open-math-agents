import OMAStatements.S_arxiv_2610_33897

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  classical
  intro Ray _ _ _ _ position _ ν hν
  let V := OMA.S_arxiv_2610_33897.optimum position
  let q (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n
  let B (n K : ℕ) : Set Ray :=
    { ξ | ∃ k ≥ K, OMA.S_arxiv_2610_33897.occupation position k ξ < V - q n }
  have hq (n : ℕ) : 0 < q n := by
    dsimp [q]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  have hs : ∀ n, ∃ K, (ν 0 : Measure Ray) (B n K) ≤ q (n + 2) := by
    intro n
    have hn := (hν (q n) (hq n)).eventually (gt_mem_nhds (hq (n+2)))
    obtain ⟨K, hK⟩ := hn.exists
    refine ⟨K, le_of_lt (lt_of_le_of_lt ?_ hK)⟩
    exact le_iSup (fun m : ℕ => (ν m : Measure Ray) (B n K)) 0
  choose K hK using hs
  have hsum : (∑' n : ℕ, q (n+2)) < 1 := by
    dsimp only [q]
    simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    norm_num
  have hμ : (ν 0 : Measure Ray) (⋃ n, B n (K n)) < 1 :=
    (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum hK).trans_lt hsum)
  have hn : (⋃ n, B n (K n)) ≠ univ := by
    intro e
    rw [e, measure_univ] at hμ
    exact (lt_irrefl _ hμ)
  obtain ⟨ξ, hξ⟩ := Set.nonempty_compl.mpr hn
  refine ⟨ξ, le_antisymm (le_iSup (fun ξ => liminf
    (fun k => OMA.S_arxiv_2610_33897.occupation position k ξ) atTop) ξ) ?_⟩
  let A := liminf (fun k => OMA.S_arxiv_2610_33897.occupation position k ξ) atTop
  have hA (n : ℕ) : V - q n ≤ A := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (K n)] with k hk
    refine le_of_not_gt ?_
    intro hk'
    exact hξ (mem_iUnion.2 ⟨n, k, hk, hk'⟩)
  have hlim : Tendsto q atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num)
  have hlim' : Tendsto (fun n => A + q n) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds.add hlim (a := A))
  change V ≤ A
  exact ge_of_tendsto' hlim' (fun n => tsub_le_iff_right.mp (hA n))
