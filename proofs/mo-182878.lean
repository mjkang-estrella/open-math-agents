import OMAStatements.S_mo_182878
import Mathlib

open OMA.S_mo_182878

namespace OMA.X_mo_182878

def Hits {n : ℕ} (B : Finset (Finset (Fin n))) (H : Finset (Fin n)) : Prop :=
  ∀ b ∈ B, ∃ t ∈ b, t ∈ H

theorem cand_hits {n : ℕ} {B : Finset (Finset (Fin n))} {s : Finset (Fin n)}
    (hs : s ∈ candidates B) : Hits B s := by
  obtain ⟨c, hc, rfl⟩ := hs
  intro b hb
  exact ⟨c ⟨b, hb⟩, hc ⟨b, hb⟩, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩

theorem hits_cand {n : ℕ} {B : Finset (Finset (Fin n))} {H : Finset (Fin n)}
    (h : Hits B H) : ∃ s ∈ candidates B, s ⊆ H := by
  classical
  let c : B → Fin n := fun b => Classical.choose (h b.1 b.2)
  have hc : ∀ b : B, c b ∈ b.val ∧ c b ∈ H := fun b => Classical.choose_spec (h b.1 b.2)
  refine ⟨B.attach.image c, ⟨c, fun b => (hc b).1, rfl⟩, fun t ht => ?_⟩
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ht
  exact (hc b).2

theorem free_iff {n : ℕ} (B : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    (∀ b ∈ B, ¬ b ⊆ x) ↔ Hits B xᶜ := by
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  rw [Finset.not_subset]
  simp [Finset.mem_compl]

end OMA.X_mo_182878

open OMA.X_mo_182878 in
theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  intro n B x
  classical
  rw [free_iff]
  constructor
  · rintro ⟨hH, hmax⟩
    -- minimality of xᶜ among hitting sets
    have hmin : ∀ H', H' ⊆ xᶜ → Hits B H' → H' = xᶜ := by
      intro H' hsub hH'
      have hy : x ⊆ H'ᶜ := by
        intro t ht
        rw [Finset.mem_compl]
        intro ht'
        exact (Finset.mem_compl.mp (hsub ht')) ht
      have := hmax H'ᶜ hy (by rw [free_iff, compl_compl]; exact hH')
      rw [← this, compl_compl]
    refine ⟨?_, fun s hs hsub => hmin s hsub (cand_hits hs)⟩
    -- build a choice function whose image is exactly xᶜ
    have hcrit : ∀ t ∈ xᶜ, ∃ b ∈ B, t ∈ b ∧ ∀ u ∈ b, u ∈ xᶜ → u = t := by
      intro t ht
      by_contra hno
      push Not at hno
      have : Hits B (xᶜ.erase t) := by
        intro b hb
        obtain ⟨u, hub, hu⟩ := hH b hb
        by_cases hut : u = t
        · subst hut
          obtain ⟨v, hvb, hv, hvt⟩ := hno b hb hub
          exact ⟨v, hvb, Finset.mem_erase.mpr ⟨hvt, hv⟩⟩
        · exact ⟨u, hub, Finset.mem_erase.mpr ⟨hut, hu⟩⟩
      have := hmin _ (Finset.erase_subset _ _) this
      have h2 : t ∉ xᶜ.erase t := Finset.notMem_erase t _
      rw [this] at h2
      exact h2 ht
    let c : B → Fin n := fun b => Classical.choose (hH b.1 b.2)
    have hc : ∀ b : B, c b ∈ b.val ∧ c b ∈ xᶜ := fun b => Classical.choose_spec (hH b.1 b.2)
    refine ⟨c, fun b => (hc b).1, ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨b, hb, htb, huniq⟩ := hcrit t ht
      exact Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _,
        huniq _ (hc ⟨b, hb⟩).1 (hc ⟨b, hb⟩).2⟩
    · intro ht
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ht
      exact (hc b).2
  · rintro ⟨hcand, hmin⟩
    refine ⟨cand_hits hcand, fun y hxy hy => ?_⟩
    rw [free_iff] at hy
    obtain ⟨s, hs, hsub⟩ := hits_cand hy
    have hyx : yᶜ ⊆ xᶜ := Finset.compl_subset_compl.mpr hxy
    have := hmin s hs (hsub.trans hyx)
    have heq : yᶜ = xᶜ := le_antisymm hyx (this ▸ hsub)
    exact compl_injective heq
