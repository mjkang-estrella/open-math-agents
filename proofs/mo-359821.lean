import OMAStatements.S_mo_359821

/-!
Disproof with `p = 2`, `n = 2`. The group `GL(2, 2)` has `6` elements, and an element of order
`2^2 - 1 = 3` satisfies `g^3 = 1` and `g ≠ 1`; a finite check shows only `2` elements do. So at most
`2` of the `6` elements have order `3`, which is not a majority.
-/

namespace OMA.X_mo_359821

abbrev G := GL (Fin 2) (ZMod 2)

theorem card_G : Fintype.card G = 6 := by decide

theorem card_cube : (Finset.univ.filter (fun g : G => g ^ 3 = 1 ∧ g ≠ 1)).card = 2 := by decide

theorem card_order : Nat.card {g : G // orderOf g = 3} ≤ 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans (Finset.card_le_card ?_) card_cube.le
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  refine ⟨hg ▸ pow_orderOf_eq_one g, fun h1 => ?_⟩
  rw [h1, orderOf_one] at hg
  exact absurd hg (by norm_num)

end OMA.X_mo_359821

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359821.main) := by
  intro H
  have h := H 2 Nat.prime_two 2 (by norm_num)
  have e : (2 : ℕ) ^ 2 - 1 = 3 := rfl
  rw [e] at h
  have h1 := OMA.X_mo_359821.card_order
  have h2 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Nat.card_eq_fintype_card]; exact OMA.X_mo_359821.card_G
  rw [h2] at h
  have h1' : Nat.card {g : GL (Fin 2) (ZMod 2) // orderOf g = 3} ≤ 2 := h1
  omega
