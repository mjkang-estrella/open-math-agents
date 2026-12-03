import OMAStatements.S_arxiv_2409_15691

open OMA.S_arxiv_2409_15691

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have he := h 1 (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => 1)
  have hE (k : ℕ) : MvPolynomial.eval (fun _ => (1 : ℚ))
      (MvPolynomial.esymm (Fin 2) ℚ k) = (Nat.choose 2 k : ℚ) := by
    simp [MvPolynomial.esymm,Finset.card_powersetCard]
  have hm (k : ℕ) : m (Fin.cons k (fun _ : Fin 1 => 0)) (fun _ => (1 : ℚ)) =
      (((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
        (fun σ : Equiv.Perm (Fin 2) => Fin.cons k (fun _ : Fin 1 => (0 : ℕ)) ∘ ⇑σ)).card : ℚ) := by
    simp [m]
  simp only [hE,hm,Finset.sum_range_succ,Finset.sum_range_zero] at he
  have h₀ : (((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
      (fun σ : Equiv.Perm (Fin 2) => Fin.cons 0 (fun _ : Fin 1 => (0 : ℕ)) ∘ ⇑σ)).card) = 1 := by decide +kernel
  have h₁ : (((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
      (fun σ : Equiv.Perm (Fin 2) => Fin.cons 1 (fun _ : Fin 1 => (0 : ℕ)) ∘ ⇑σ)).card) = 2 := by decide +kernel
  have h₂ : (((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
      (fun σ : Equiv.Perm (Fin 2) => Fin.cons 2 (fun _ : Fin 1 => (0 : ℕ)) ∘ ⇑σ)).card) = 2 := by decide +kernel
  norm_num [h₀,h₁,h₂,Nat.choose] at he
