import OMAStatements.S_mo_482705

open OMA.S_mo_482705

theorem OMA.solution : type_of% @OMA.S_mo_482705.main := by
  intro i types mult hi htypes
  let z : ℂ := i
  let G (a : ℕ × ℕ) (s : ℂ) := Complex.Gammaℂ (s - (min a.1 a.2 : ℕ))
  have hn (a : ℕ × ℕ) (ha : a ∈ types) : G a z ≠ 0 := by
    have hlt : min a.1 a.2 < i := by
      have hs := htypes a ha
      have h₁ := min_le_left a.1 a.2
      have h₂ := min_le_right a.1 a.2
      omega
    have hre : 0 < (z - ((min a.1 a.2 : ℕ) : ℂ)).re := by
      change 0 < ((i : ℂ) - ((min a.1 a.2 : ℕ) : ℂ)).re
      rw [Complex.sub_re, Complex.natCast_re, Complex.natCast_re, sub_pos]
      exact_mod_cast hlt
    simp only [G, Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [Real.pi_ne_zero])))) (Complex.Gamma_ne_zero_of_re_pos hre)
  have hG (a : ℕ × ℕ) (ha : a ∈ types) : AnalyticAt ℂ (G a) z := by
    have hinv : AnalyticAt ℂ (fun s => (G a s)⁻¹) z :=
      (Complex.differentiable_Gammaℂ_inv.analyticAt _).comp
        (show AnalyticAt ℂ (fun s : ℂ => s - ((min a.1 a.2 : ℕ) : ℂ)) z by fun_prop)
    have he := hinv.inv (inv_ne_zero (hn a ha))
    change AnalyticAt ℂ (fun s => ((G a s)⁻¹)⁻¹) z at he
    simpa only [inv_inv] using he
  let arch := infinityFactor types mult
  have harch : AnalyticAt ℂ arch z := types.analyticAt_fun_prod fun a ha => (hG a ha).pow _
  have harch₀ : arch z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (hn a ha)
  have order_right (g F : ℂ → ℂ) (hg : AnalyticAt ℂ g z) (hg₀ : g z ≠ 0) :
      meromorphicOrderAt (fun s => F s * g s) z = meromorphicOrderAt F z := by
    calc
      _ = meromorphicOrderAt (g * F) z := by
        congr 1
        funext s
        exact mul_comm _ _
      _ = _ := meromorphicOrderAt_mul_of_ne_zero hg hg₀
  refine ⟨harch,harch₀,fun F _ => order_right arch F harch harch₀,?_⟩
  intro m norm denom _ hd
  let g (j : Fin m) (s : ℂ) := (denom j).eval (Complex.exp (-s * (Real.log (norm j : ℝ) : ℂ)))
  have hg (j : Fin m) : AnalyticAt ℂ (g j) z := by
    have he : AnalyticAt ℂ (fun s : ℂ => Complex.exp (-s * (Real.log (norm j : ℝ) : ℂ))) z := by
      fun_prop
    simpa only [g, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      he.aeval_polynomial (denom j)
  let bad := finiteFactor norm denom
  have hbad : AnalyticAt ℂ bad z :=
    Finset.univ.analyticAt_fun_prod fun j _ => (hg j).inv (hd j)
  have hbad₀ : bad z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hd j)
  refine ⟨hbad,hbad₀,?_⟩
  intro F _
  exact (order_right arch (fun s => F s * bad s) harch harch₀).trans
    (order_right bad F hbad hbad₀)
