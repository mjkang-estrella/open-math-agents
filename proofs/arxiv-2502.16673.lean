import OMAStatements.S_arxiv_2502_16673

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := by
  intro ψ γ hcont hlim hmono ζ
  let L := γ (ζ - 1)
  let R := γ (ζ + 1)
  have hLR : L ≤ R := hmono (by linarith)
  let η (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hnz (n : ℕ) : η n ≠ 0 := inv_ne_zero (by positivity)
  have hnum : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have heta : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnum
  have hetap : Tendsto η atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨heta, Eventually.of_forall hnz⟩
  have hL : ∀ᶠ n in atTop, ψ L (η n) < ζ :=
    hetap.eventually ((hlim (ζ - 1)).eventually_lt_const (by linarith))
  have hR : ∀ᶠ n in atTop, ζ < ψ R (η n) :=
    hetap.eventually ((hlim (ζ + 1)).eventually_const_lt (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.and hR)
  have hex (t : ℕ) : ∃ x : ℝ, x ∈ Icc L R ∧ ψ x (η (t + N)) = ζ := by
    have hc : ContinuousOn (fun x : ℝ ↦ ψ x (η (t + N))) (Icc L R) :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ ↦ ⟨mem_univ x, hnz _⟩)
    have hval := hN (t + N) (by omega)
    exact intermediate_value_Icc hLR hc ⟨hval.1.le, hval.2.le⟩
  choose x hx hψ using hex
  refine ⟨x, fun t ↦ η (t + N), ⟨max |L| |R|, fun t ↦ ?_⟩, fun t ↦ hnz _,
    heta.comp (tendsto_add_atTop_nat N), hψ⟩
  exact abs_le.2 ⟨(neg_le_neg (le_max_left |L| |R|)).trans ((neg_abs_le L).trans (hx t).1),
    (hx t).2.trans ((le_abs_self R).trans (le_max_right |L| |R|))⟩
