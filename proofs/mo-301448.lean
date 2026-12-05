import OMAStatements.S_mo_301448

namespace OMA.X_mo_301448

open Finset OMA.S_mo_301448

private theorem row_sum {p : ℕ} [Fact p.Prime]
    (f g : ZMod p → ℤ) (hf : ∃ s t, f s ≠ f t) (hg : ∃ s t, g s ≠ g t) :
    2 * p - 2 ≤ (univ.filter (fun x : ZMod p × ZMod p ↦ f x.1 + g x.2 ≠ 0)).card := by
  classical
  let row (a : ZMod p) := univ.filter fun b ↦ f a + g b ≠ 0
  have hcard : (univ.filter (fun x : ZMod p × ZMod p ↦ f x.1 + g x.2 ≠ 0)).card =
      ∑ a, (row a).card := by
    calc
      _ = ∑ z : ZMod p × ZMod p, if f z.1 + g z.2 ≠ 0 then (1 : ℕ) else 0 :=
        natCast_card_filter _ _
      _ = ∑ a : ZMod p, ∑ b : ZMod p, if f a + g b ≠ 0 then (1 : ℕ) else 0 := by
        rw [← univ_product_univ, sum_product]
      _ = _ := sum_congr rfl fun a _ ↦ sum_boole (fun b ↦ f a + g b ≠ 0) univ
  have hpos (a : ZMod p) : 1 ≤ (row a).card := by
    obtain ⟨s, t, hst⟩ := hg
    apply card_pos.2
    by_cases hs : f a + g s ≠ 0
    · exact ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩⟩
    · have ht : f a + g t ≠ 0 := by
        intro ht
        exact hst (by push Not at hs; omega)
      exact ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
  rw [hcard]
  by_cases hsmall : ∃ a, (row a).card = 1
  · obtain ⟨a, ha⟩ := hsmall
    obtain ⟨b, hb⟩ := card_eq_one.1 ha
    obtain ⟨a', ha'⟩ : ∃ a', f a' ≠ f a := by
      obtain ⟨s, t, hst⟩ := hf
      by_cases hs : f s = f a
      · exact ⟨t, fun ht ↦ hst (hs.trans ht.symm)⟩
      · exact ⟨s, hs⟩
    have hbig : p - 1 ≤ (row a').card := by
      have hsub : univ.erase b ⊆ row a' := by
        intro j hj
        have hji : j ∉ row a := by rw [hb]; simpa using (mem_erase.1 hj).1
        have hzero : f a + g j = 0 := by
          by_contra h
          exact hji (mem_filter.2 ⟨mem_univ _, h⟩)
        exact mem_filter.2 ⟨mem_univ _, fun h ↦ ha' (by omega)⟩
      simpa [ZMod.card] using card_le_card hsub
    have hother : p - 1 ≤ ∑ y ∈ univ.erase a', (row y).card := by
      have hl : (∑ _y ∈ univ.erase a', (1 : ℕ)) ≤ ∑ y ∈ univ.erase a', (row y).card :=
        sum_le_sum fun y _ ↦ hpos y
      simpa [ZMod.card] using hl
    have hsum := sum_erase_add (s := (univ : Finset (ZMod p))) (fun y ↦ (row y).card) (mem_univ a')
    omega
  · have hle : (∑ _a : ZMod p, (2 : ℕ)) ≤ ∑ a, (row a).card := by
      apply sum_le_sum
      intro a _
      have hp := hpos a
      have hne : (row a).card ≠ 1 := fun he ↦ hsmall ⟨a, he⟩
      omega
    have htwo : p * 2 ≤ ∑ a, (row a).card := by simpa [ZMod.card] using hle
    omega

end OMA.X_mo_301448

open Finset OMA.S_mo_301448

theorem OMA.solution : type_of% @OMA.S_mo_301448.main := by
  classical
  intro p _ _ d₁ d₂ hdet w₁ w₂ h₁ h₂
  let f (x : ZMod p × ZMod p) := (lineIdx p d₁ x, lineIdx p d₂ x)
  have hi : Function.Injective f := by
    intro x y h
    have h1 : lineIdx p d₁ x = lineIdx p d₁ y := congrArg Prod.fst h
    have h2 : lineIdx p d₂ x = lineIdx p d₂ y := congrArg Prod.snd h
    dsimp [lineIdx] at h1 h2
    apply Prod.ext
    · apply mul_left_cancel₀ hdet
      linear_combination d₁.1 * h2 - d₂.1 * h1
    · apply mul_left_cancel₀ hdet
      linear_combination d₁.2 * h2 - d₂.2 * h1
  let e := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  have he : (univ.filter (fun x ↦ w₁ (lineIdx p d₁ x) + w₂ (lineIdx p d₂ x) ≠ 0)).map
      e.toEmbedding = univ.filter (fun x : ZMod p × ZMod p ↦ w₁ x.1 + w₂ x.2 ≠ 0) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change w₁ (e (e.symm x)).1 + w₂ (e (e.symm x)).2 ≠ 0
      simpa only [e.apply_symm_apply] using hx
  rw [← card_map e.toEmbedding, he]
  exact OMA.X_mo_301448.row_sum w₁ w₂ h₁ h₂
