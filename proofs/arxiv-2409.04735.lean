import OMAStatements.S_arxiv_2409_04735

theorem OMA.X_arxiv_2409_04735.os {K X : Type*} [Group K] [MulAction K X] (x : X) :
    Nat.card (MulAction.orbit K x) * Nat.card (MulAction.stabilizer K x) = Nat.card K := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K x),
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

open MulAction in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_04735.main := by
  intro G X _ _ _ _ s n hyp
  set H := stabilizer G s with hH
  have hst : Nat.card (stabilizer H n) = Nat.card (stabilizer G (s + n)) := by
    apply Nat.card_congr
    exact {
      toFun := fun h => ⟨h.1.1, by
        have h1 : h.1.1 • s = s := h.1.2
        have h2 : h.1.1 • n = n := h.2
        show h.1.1 • (s + n) = s + n
        rw [smul_add, h1, h2]⟩
      invFun := fun g => ⟨⟨g.1, (hyp g.1 g.2).1⟩, (hyp g.1 g.2).2⟩
      left_inv := fun h => rfl
      right_inv := fun g => rfl }
  have e1 := OMA.X_arxiv_2409_04735.os (K := G) (s + n)
  have e2 := OMA.X_arxiv_2409_04735.os (K := H) n
  have hpos : 0 < Nat.card (stabilizer G (s + n)) := Nat.card_pos
  have hpos2 : 0 < Nat.card (orbit H n) := by
    have : Nonempty (orbit H n) := ⟨⟨n, mem_orbit_self n⟩⟩
    have : Finite (orbit H n) := Set.Finite.to_subtype (Set.finite_range (fun h : H => h • n))
    exact Nat.card_pos
  rw [← e1, ← e2, hst]
  rw [show Nat.card (orbit G (s + n)) * Nat.card (stabilizer G (s + n)) * Nat.card (orbit H n) =
    Nat.card (orbit G (s + n)) * (Nat.card (orbit H n) * Nat.card (stabilizer G (s + n))) by ring]
  rw [Nat.mul_div_cancel _ (Nat.mul_pos hpos2 hpos)]
