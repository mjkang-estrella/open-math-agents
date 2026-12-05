import OMAStatements.S_mo_348891
import Mathlib

open SimpleGraph
open OMA.S_mo_348891

theorem OMA.solution : type_of% @OMA.S_mo_348891.main := by
  classical
  constructor
  · intro n G H q _ _ hq hrows
    have hsmall : qᶜ.card ≤ 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    ext u v
    by_cases huv : u = v
    · subst v
      simp
    · have hrow : u ∈ q ∨ v ∈ q := by
        by_contra! h
        exact (not_lt_of_ge hsmall) (Finset.one_lt_card.mpr
          ⟨u, Finset.mem_compl.mpr h.1, v, Finset.mem_compl.mpr h.2, huv⟩)
      rw [← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj]
      rcases hrow with hu | hv
      · rw [hrows u hu v]
      · rw [G.dist_comm (u := u) (v := v), H.dist_comm (u := u) (v := v), hrows v hv u]
  · intro n q hn hq
    have hlarge : 1 < qᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨a, haq, b, hbq, hab⟩ := Finset.one_lt_card.mp hlarge
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
      by_contra! h
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
        intro i _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hi : i = a
        · exact Or.inl hi
        · exact Or.inr (h i hi)
      have hle := Finset.card_le_card hsub
      simp [hab] at hle
      omega
    let H : SimpleGraph (Fin n) :=
      { Adj := fun i j => i ≠ j ∧ ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a)
        symm := ⟨by intro i j h; exact ⟨h.1.symm, fun h' => h.2.2 h'.symm,
          fun h' => h.2.1 h'.symm⟩⟩
        loopless := ⟨by intro i h; exact h.1 rfl⟩ }
    refine ⟨H, Connected.of_isUniversal (v := c) ?_, ?_, ?_⟩
    · intro j hcj
      exact ⟨hcj, fun h => hca h.1, fun h => hcb h.1⟩
    · intro he
      have ht : (⊤ : SimpleGraph (Fin n)).Adj a b := by simpa using hab
      have hh : H.Adj a b := he ▸ ht
      exact hh.2.1 ⟨rfl, rfl⟩
    · intro i hi j
      by_cases hij : i = j
      · subst j
        simp
      · have ha : i ≠ a := fun h => Finset.mem_compl.mp haq (h ▸ hi)
        have hb : i ≠ b := fun h => Finset.mem_compl.mp hbq (h ▸ hi)
        have ht : (⊤ : SimpleGraph (Fin n)).Adj i j := by simpa using hij
        have hh : H.Adj i j := ⟨hij, fun h => ha h.1, fun h => hb h.1⟩
        rw [dist_eq_one_iff_adj.mpr ht, dist_eq_one_iff_adj.mpr hh]
