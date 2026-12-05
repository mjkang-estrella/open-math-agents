import OMAStatements.S_mo_93081
import Mathlib

open OMA.S_mo_93081 in
theorem OMA.solution : type_of% @OMA.S_mo_93081.main := by
  intro f A hA
  by_cases hfin : ∃ c, (A ∩ f ⁻¹' {c}).Infinite
  · obtain ⟨c, hc⟩ := hfin
    exact ⟨A ∩ f ⁻¹' {c}, Set.inter_subset_left, hc, Or.inl ⟨c, fun x hx => hx.2⟩⟩
  · simp only [not_exists, Set.not_infinite] at hfin
    have key : ∀ M N : ℕ, ∃ x ∈ A, M < x ∧ N < f x := by
      intro M N
      have hfinite : (A ∩ {x | f x ≤ N}).Finite := by
        refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Iic N) (fun c _ => hfin c)) ?_
        intro x hx
        simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, exists_prop]
        exact ⟨f x, hx.2, hx.1, rfl⟩
      have hinf : ((A \ (A ∩ {x | f x ≤ N})) \ Set.Iic M).Infinite :=
        (hA.sdiff hfinite).sdiff (Set.finite_Iic M)
      obtain ⟨x, hx⟩ := hinf.nonempty
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iic, not_and,
        not_le] at hx
      exact ⟨x, hx.1.1, hx.2, hx.1.2 hx.1.1⟩
    choose g hgA hg1 hg2 using key
    let s : ℕ → ℕ := fun k => Nat.rec (g 0 0) (fun _ y => g y (f y)) k
    have hs_succ : ∀ k, s (k + 1) = g (s k) (f (s k)) := fun k => rfl
    have hsA : ∀ k, s k ∈ A := by
      intro k
      cases k with
      | zero => exact hgA 0 0
      | succ k => rw [hs_succ]; exact hgA _ _
    have hmono : StrictMono s := strictMono_nat_of_lt_succ (fun k => by rw [hs_succ]; exact hg1 _ _)
    have hfmono : StrictMono (f ∘ s) :=
      strictMono_nat_of_lt_succ (fun k => by simp only [Function.comp, hs_succ]; exact hg2 _ _)
    refine ⟨Set.range s, ?_, Set.infinite_range_of_injective hmono.injective, Or.inr ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hsA k
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hfmono (hmono.lt_iff_lt.1 hij)
