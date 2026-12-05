import OMAStatements.S_mo_346972

open OMA.S_mo_346972 Matrix

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_346972.main := by
  let avoid (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (c : K) :
      Finset (Matrix (Fin 2) (Fin 2) K) := Finset.univ.filter (fun A => A.det ≠ c)
  have least (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (n : ℕ)
      (h : ∀ c : K, (avoid K c).card < n)
      (hmax : ∃ c : K, (avoid K c).card + 1 = n) :
      IsLeast {m : ℕ | Covers K 2 m} n := by
    constructor
    · intro Q hQ c
      by_contra hc
      have sub : Q ⊆ avoid K c := fun A hA =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun he => hc ⟨A, hA, he⟩⟩
      exact (not_lt_of_ge (hQ.trans (Finset.card_le_card sub))) (h c)
    · intro m hm
      obtain ⟨c, hc⟩ := hmax
      by_contra hmn
      have hle : m ≤ (avoid K c).card := by omega
      obtain ⟨A, hA, hdet⟩ := hm (avoid K c) hle c
      exact (Finset.mem_filter.mp hA).2 hdet
  have h₂ : N 2 2 = 11 := by decide
  have h₃ : N 3 2 = 58 := by decide
  rw [h₂, h₃]
  exact ⟨least (ZMod 2) 11 (by decide) ⟨1, by decide⟩,
    least (ZMod 3) 58 (by decide) ⟨1, by decide⟩⟩
