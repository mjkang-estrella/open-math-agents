import OMAStatements.S_mo_363969

open Finset
open scoped Sym2

theorem OMA.solution : type_of% @OMA.S_mo_363969.main := by
  dsimp only
  let p : Σ n : ℕ, Fin (n+1) → Fin 5 := ⟨8, ![0,1,2,0,1,2,0,3,4]⟩
  refine ⟨p,?_ ,?_ ,?_⟩
  · decide
  · intro h
    have hh := h (a₁ := (0 : Fin 9)) (a₂ := (3 : Fin 9)) (by rfl)
    exact (by decide : (0 : Fin 9) ≠ 3) hh
  · intro S hS z hz hz'
    have hp : p ∉ S := by
      intro h
      have ht := (hS p h).2
      have hh := ht (a₁ := (0 : Fin 9)) (a₂ := (3 : Fin 9)) (by rfl)
      exact (by decide : (0 : Fin 9) ≠ 3) hh
    have hpow (n : ℕ) : 0 < z^(n+1) ∧ z^(n+1) < 1 :=
      ⟨pow_pos hz _, pow_lt_one₀ hz.le hz' (by omega)⟩
    have hpos : 0 < ∏ w ∈ S, (1-z^(w.1+1))⁻¹ :=
      prod_pos fun w _ => inv_pos.mpr (sub_pos.mpr (hpow w.1).2)
    have hgt : 1 < (1-z^(p.1+1))⁻¹ := by
      apply (one_lt_inv₀ (sub_pos.mpr (hpow p.1).2)).mpr
      linarith [(hpow p.1).1]
    rw [prod_insert hp]
    exact (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hgt hpos)
