import OMAStatements.S_mo_90430
import Mathlib

open Function Matrix

theorem OMA.solution : type_of% @OMA.S_mo_90430.main := by
  classical
  intro n L hn h01 hsum
  have row (i : Fin n) : ∃ j : Fin n, L i j = 1 ∧ ∀ k, L i k = 1 → k = j := by
    let A := Finset.univ.filter (fun j => L i j = 1)
    have hA : A.card = 1 := by
      calc
        A.card = ∑ j ∈ A, L i j := by
          symm
          rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)]
          simp [A]
        _ = ∑ j, L i j := by
          unfold A
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          rcases h01 i j with hj | hj <;> simp [hj]
        _ = 1 := hsum i
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hA
    refine ⟨j, (Finset.mem_filter.mp (show j ∈ A by rw [hj]; simp)).2, ?_⟩
    intro k hk
    have hk' : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rwa [hj, Finset.mem_singleton] at hk'
  choose f hf huniq using row
  have Lform (i j : Fin n) : L i j = if j = f i then 1 else 0 := by
    split_ifs with h
    · subst j
      exact hf i
    · rcases h01 i j with hz | ho
      · exact hz
      · exact (h (huniq i j ho)).elim
  let S := Finset.univ.filter (fun i : Fin n => i ∈ periodicPts f)
  have memS (i : Fin n) : i ∈ S ↔ i ∈ periodicPts f := by simp [S]
  have hSne : S.Nonempty := by
    let x : Fin n := ⟨0, hn⟩
    obtain ⟨a, b, he, hne⟩ : ∃ a b : ℕ, f^[a] x = f^[b] x ∧ a ≠ b := by
      simpa [Function.Injective] using not_injective_infinite_finite (fun i : ℕ => f^[i] x)
    have step (a b : ℕ) (hab : a < b) (he : f^[a] x = f^[b] x) : (f^[a] x) ∈ S := by
      apply (memS _).mpr
      refine mk_mem_periodicPts (Nat.sub_pos_of_lt hab) ?_
      change f^[b - a] (f^[a] x) = f^[a] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, he]
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact ⟨_, step a b hab he⟩
    · exact ⟨_, step b a hba he.symm⟩
  refine ⟨S.card, Finset.card_pos.mpr hSne, by simpa using Finset.card_le_univ S, S, ⟨rfl, ?_⟩, ?_⟩
  · let g : S → S := fun i => ⟨f i, (memS _).mpr ((bijOn_periodicPts f).mapsTo ((memS _).mp i.property))⟩
    have hbij : Bijective g := by
      constructor
      · intro x y h
        apply Subtype.ext
        exact (bijOn_periodicPts f).injOn ((memS _).mp x.property) ((memS _).mp y.property) (congrArg Subtype.val h)
      · intro y
        obtain ⟨z, hz, he⟩ := (bijOn_periodicPts f).surjOn ((memS _).mp y.property)
        exact ⟨⟨z, (memS _).mpr hz⟩, Subtype.ext he⟩
    let σ : Equiv.Perm S := Equiv.ofBijective g hbij
    refine ⟨σ, fun i j => ?_⟩
    rw [Lform]
    have he : (j : Fin n) = f i ↔ j = σ i := by
      change (j : Fin n) = (σ i : Fin n) ↔ j = σ i
      exact Subtype.coe_inj
    simp only [he]
  · intro T hT
    obtain ⟨hcard, σ, hσ⟩ := hT
    apply Finset.eq_of_subset_of_card_le ?_ hcard.ge
    intro x hx
    apply (memS x).2
    have hcomm : Semiconj (fun j : T => (j : Fin n)) σ f := by
      intro j
      have he := hσ j (σ j)
      rw [if_pos rfl, Lform] at he
      split_ifs at he with h
      exact h
    exact hcomm.mapsTo_periodicPts (σ.injective.mem_periodicPts (⟨x, hx⟩ : T))
