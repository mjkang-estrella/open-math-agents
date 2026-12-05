import OMAStatements.S_arxiv_2501_11654

open Set
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11654.main := by
  intro Hcurl Hdiv Hvol _ _ _ _ _ _ curl div hcomplex hexact B E dB B₀ hB₀ hdiv₀ hd hw
  have strong (t : ℝ) (ht : t ∈ Ici 0) : dB t + curl (E t) = 0 := by
    have h := hw t ht (dB t + curl (E t))
    rw [← inner_add_left] at h
    exact inner_self_eq_zero.mp h
  have dd (t : ℝ) (ht : t ∈ Ici 0) : div (dB t) = 0 := by
    have h := congrArg div (strong t ht)
    simpa [map_add, hcomplex] using h
  have hdivD (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt (fun s => div (B s)) 0 (Ici 0) t := by
    simpa only [dd t ht, Function.comp_def] using div.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  intro t ht
  have hpres : div (B t) = div B₀ := by
    rw [← hB₀]
    exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hdivD s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hdivD s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ hs)]
        simp)
      ht self_mem_Ici
  have hz := hpres.trans hdiv₀
  exact ⟨strong t ht, hpres, hz, hexact (B t) hz⟩
