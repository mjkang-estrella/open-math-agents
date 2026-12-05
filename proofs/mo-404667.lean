import OMAStatements.S_mo_404667

namespace OMA.X_mo_404667

/-- Nonempty subsets of a two-point set, ordered by inclusion. -/
abbrev M := {s : Finset (Fin 2) // s.Nonempty}

def part (x y : M) : Prop := x.1 ⊆ y.1

theorem overlap_iff (x y : M) :
    OMA.S_mo_404667.mereologicalOverlap part x y ↔ ∃ a, a ∈ x.1 ∧ a ∈ y.1 := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    obtain ⟨a, ha⟩ := z.2
    exact ⟨a, hzx ha, hzy ha⟩
  · rintro ⟨a, hax, hay⟩
    refine ⟨⟨{a}, Finset.singleton_nonempty a⟩, ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr hax
    · exact Finset.singleton_subset_iff.mpr hay

end OMA.X_mo_404667

open OMA.X_mo_404667 in
theorem OMA.solution : type_of% @OMA.S_mo_404667.main := by
  classical
  refine ⟨⟨M, part, inferInstance, ?_⟩, ?_⟩
  · refine ⟨⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩, fun x => Finset.Subset.refl _,
      fun x y z hxy hyz => Finset.Subset.trans hxy hyz,
      fun x y hxy hyx => Subtype.ext (Finset.Subset.antisymm hxy hyx), ?_, ?_⟩
    · intro x y hxy
      obtain ⟨a, hax, hay⟩ := Finset.not_subset.mp hxy
      refine ⟨⟨{a}, Finset.singleton_nonempty a⟩, Finset.singleton_subset_iff.mpr hax, ?_⟩
      rw [overlap_iff]
      rintro ⟨b, hb, hby⟩
      rw [Finset.mem_singleton] at hb
      subst hb
      exact hay hby
    · intro S hS
      obtain ⟨s₀, hs₀⟩ := hS
      obtain ⟨a₀, ha₀⟩ := s₀.2
      refine ⟨⟨Finset.univ.filter (fun a => ∃ s ∈ S, a ∈ s.1), ⟨a₀, ?_⟩⟩, fun y => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨s₀, hs₀, ha₀⟩
      · rw [overlap_iff]
        constructor
        · rintro ⟨a, hay, hau⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hau
          obtain ⟨s, hs, has⟩ := hau
          exact ⟨s, hs, (overlap_iff y s).mpr ⟨a, hay, has⟩⟩
        · rintro ⟨s, hs, hov⟩
          obtain ⟨a, hay, has⟩ := (overlap_iff y s).mp hov
          refine ⟨a, hay, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s, hs, has⟩
  · rintro N mem ⟨hext, ⟨e, he⟩, hpair⟩
    choose p hp using hpair
    have hinj : Function.Injective (fun x => p x x) := by
      intro x y hxy
      have h1 : mem x (p x x) := (hp x x x).mpr (Or.inl rfl)
      simp only at hxy
      rw [hxy, hp y y x] at h1
      rcases h1 with h | h <;> exact h
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) e
    have h1 : mem x (p x x) := (hp x x x).mpr (Or.inl rfl)
    simp only at hx
    rw [hx] at h1
    exact he x h1
