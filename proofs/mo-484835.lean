import OMAStatements.S_mo_484835
import Mathlib

open OMA.S_mo_484835 in
theorem OMA.solution : type_of% @OMA.S_mo_484835.main := by
  refine ⟨fun X _ r => ?_, ?_⟩
  · have hout : ∀ x : X, r.r x (Quotient.mk r x).out := fun x => r.symm (Quotient.mk_out (s := r) x)
    have hsame : ∀ (c : Quotient r) (x : X), r.r x c.out → c = Quotient.mk r x := by
      intro c x h
      rw [← Quotient.out_eq c]
      exact Quotient.sound (r.symm h)
    have key : StronglyDense r ↔ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ x : X, {y | r.r x y} ⊆ U := by
      constructor
      · intro hS U hU hne
        by_contra hcon
        push Not at hcon
        have hex : ∀ x, ∃ y, r.r x y ∧ y ∉ U := by
          intro x
          obtain ⟨y, hy, hyU⟩ := Set.not_subset.1 (hcon x)
          exact ⟨y, hy, hyU⟩
        choose g hg hgU using hex
        let T := Set.range (fun c : Quotient r => g c.out)
        have hT : IsTransversal r T := by
          intro x
          refine ⟨g (Quotient.mk r x).out, ⟨⟨_, rfl⟩, r.trans (hout x) (hg _)⟩, ?_⟩
          rintro y ⟨⟨c, rfl⟩, hy⟩
          have hc : c = Quotient.mk r x := hsame c x (r.trans hy (r.symm (hg _)))
          rw [hc]
        obtain ⟨t, htU, htT⟩ := (hS T hT).inter_open_nonempty U hU hne
        obtain ⟨c, rfl⟩ := htT
        exact hgU _ htU
      · intro h T hT
        rw [dense_iff_inter_open]
        intro U hU hne
        obtain ⟨x, hx⟩ := h U hU hne
        obtain ⟨y, ⟨hyT, hxy⟩, _⟩ := hT x
        exact ⟨y, hx hxy, hyT⟩
    refine ⟨key, fun hS => ⟨Set.range (fun c : Quotient r => c.out), ?_, hS _ ?_⟩⟩ <;>
    · intro x
      refine ⟨(Quotient.mk r x).out, ⟨⟨_, rfl⟩, hout x⟩, ?_⟩
      rintro y ⟨⟨c, rfl⟩, hy⟩
      rw [hsame c x hy]
  · letI τ : TopologicalSpace Bool :=
      { IsOpen := fun s => s = ∅ ∨ true ∈ s
        isOpen_univ := Or.inr trivial
        isOpen_inter := by
          rintro s t (hs | hs) (ht | ht)
          · exact Or.inl (by rw [hs, Set.empty_inter])
          · exact Or.inl (by rw [hs, Set.empty_inter])
          · exact Or.inl (by rw [ht, Set.inter_empty])
          · exact Or.inr ⟨hs, ht⟩
        isOpen_sUnion := by
          intro S hS
          by_cases h : ∃ t ∈ S, true ∈ t
          · obtain ⟨t, ht, htt⟩ := h
            exact Or.inr ⟨t, ht, htt⟩
          · push Not at h
            left
            ext b
            simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro t ht hb
            rcases hS t ht with h0 | h1
            · rw [h0] at hb
              exact hb
            · exact h t ht h1 }
    have hopen : ∀ s : Set Bool, IsOpen s ↔ (s = ∅ ∨ true ∈ s) := fun s => Iff.rfl
    have htrans : ∀ b : Bool, IsTransversal (⊤ : Setoid Bool) {b} := by
      intro b x
      refine ⟨b, ⟨rfl, trivial⟩, ?_⟩
      rintro y ⟨hy, _⟩
      exact hy
    refine ⟨τ, ⟨{true}, htrans true, ?_⟩, ?_⟩
    · rw [dense_iff_inter_open]
      intro U hU hne
      rcases (hopen U).1 hU with h0 | h1
      · rw [h0] at hne
        exact absurd hne Set.not_nonempty_empty
      · exact ⟨true, h1, rfl⟩
    · intro hS
      have hd := hS {false} (htrans false)
      rw [dense_iff_inter_open] at hd
      obtain ⟨x, hx1, hx2⟩ := hd {true} ((hopen _).2 (Or.inr rfl)) ⟨true, rfl⟩
      rw [Set.mem_singleton_iff] at hx1 hx2
      rw [hx1] at hx2
      exact Bool.noConfusion hx2
