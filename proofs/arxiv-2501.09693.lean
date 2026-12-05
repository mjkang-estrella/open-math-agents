import OMAStatements.S_arxiv_2501_09693

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_09693.main := by
  intro α ℓ hα hℓ μ hμ hs β hβ
  let g (n : ℕ) := (α (n+1)-α n)*β (n+1)
  have hβ0 (n : ℕ) : 0 ≤ β n := hβ n ▸ tsum_nonneg (fun j => hμ (n+j))
  have hrec (n : ℕ) : β n = μ n + β (n+1) := by
    have h := (summable_nat_add_iff n).2 hs
    have h' : Summable (fun j => μ (n+j)) := by simpa [Nat.add_comm] using h
    rw [hβ n,hβ (n+1),h'.tsum_eq_zero_add]
    simp only [Nat.add_zero,← Nat.add_assoc,Nat.add_right_comm]
  have htel (n : ℕ) : α 0*β 0 + (∑ i ∈ Finset.range n,g i) =
      (∑ i ∈ Finset.range n, μ i*α i) + α n*β n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,← add_assoc,ih,hrec n]
      dsimp [g]
      ring
  let A := max |α 0| |ℓ|
  have hb (n : ℕ) : |α n| ≤ A := by
    apply abs_le.mpr
    exact ⟨by
      have h := hα (Nat.zero_le n)
      have h' := (le_max_left |α 0| |ℓ|).trans' (neg_le_abs (α 0))
      linarith,
      (hℓ n).trans ((le_abs_self ℓ).trans (le_max_right ..))⟩
  have hs' : Summable (fun n => μ n * α n) := by
    apply Summable.of_norm_bounded (g := fun n => μ n*A) (hs.mul_right A)
    intro n
    simpa [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hμ n)] using
      mul_le_mul_of_nonneg_left (hb n) (hμ n)
  have htail : Tendsto β atTop (𝓝 0) := by
    have h : Tendsto (fun n => (∑' j, μ j) - (∑ j ∈ Finset.range n, μ j)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' j, μ j)).sub hs.hasSum.tendsto_sum_nat
    refine h.congr (fun n => ?_)
    have hsum := hs.sum_add_tsum_nat_add n
    rw [hβ n]
    have he : (∑' j, μ (n+j)) = ∑' j, μ (j+n) := by simp_rw [Nat.add_comm]
    rw [he]
    linarith
  have hzero : Tendsto (fun n => α n*β n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => A*β n)
    · intro n
      simpa [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hβ0 n)] using
        mul_le_mul_of_nonneg_right (hb n) (hβ0 n)
    · simpa using htail.const_mul A
  have hlim : Tendsto (fun n => ∑ i ∈ Finset.range n,g i) atTop
      (𝓝 ((∑' i, μ i*α i) - α 0*β 0)) := by
    have h := (hs'.hasSum.tendsto_sum_nat.add hzero).sub_const (α 0*β 0)
    simp only [add_zero] at h
    exact h.congr (fun n => by linarith [htel n])
  have hg : HasSum g ((∑' i, μ i*α i)-α 0*β 0) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg
      (sub_nonneg.mpr (hα (Nat.le_succ n))) (hβ0 _)) _).mpr hlim
  refine ⟨hg.summable,?_⟩
  change α 0*β 0 + ∑' n,g n = _
  rw [hg.tsum_eq]
  ring
