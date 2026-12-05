import OMAStatements.S_mo_146864
import Mathlib

open OMA.S_mo_146864

theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  classical
  intro X A hX d hd hsep hcomplete f hf hcontract
  have hnonneg (α : A) (x y : X) : 0 ≤ d α x y := by
    have ht := (hd α).2.2 x y x
    rw [(hd α).1 x, (hd α).2.1 y x] at ht
    linarith
  let u (n : ℕ) := f^[n] (Classical.choice hX)
  have hu (n : ℕ) : u (n + 1) = f (u n) := Function.iterate_succ_apply' f n _
  have hCauchy : FamCauchySeq d u := by
    intro α ε hε
    obtain ⟨γ, c, hc, hctrl⟩ := hcontract α
    let S (n : ℕ) := (d γ (u 0) (u 1) - d γ (u n) (u (n + 1))) / c
    have hs (n : ℕ) : d α (u n) (u (n + 1)) ≤ S (n + 1) - S n := by
      have h := hctrl (u n) (u (n + 1))
      rw [← hu, ← hu] at h
      dsimp [S]
      rw [← sub_div, le_div_iff₀ hc]
      linarith
    have hmon : Monotone S := monotone_nat_of_le_succ (fun n => by
      have := (hnonneg α (u n) (u (n + 1))).trans (hs n)
      linarith)
    have hbdd : BddAbove (Set.range S) := by
      refine ⟨d γ (u 0) (u 1) / c, ?_⟩
      rintro y ⟨n, rfl⟩
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (hnonneg γ (u n) (u (n + 1)))) hc.le
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup
      (Set.range_nonempty S) (sub_lt_self (sSup (Set.range S)) hε)
    have htail (m k : ℕ) : d α (u m) (u (m + k)) ≤ S (m + k) - S m := by
      induction k with
      | zero => simp [(hd α).1]
      | succ k ih =>
        have h := (hd α).2.2 (u m) (u (m + k)) (u (m + (k+1)))
        rw [← Nat.add_assoc] at h ⊢
        linarith [hs (m+k)]
    have hdist (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) : d α (u m) (u n) < ε := by
      have h := htail m (n - m)
      rw [Nat.add_sub_of_le hmn] at h
      have hupper := le_csSup hbdd (Set.mem_range_self n)
      linarith [hmon hm]
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hdist m n hm hmn
    · rw [(hd α).2.1]
      exact hdist n m hn hnm
  obtain ⟨x, hx⟩ := hcomplete u hCauchy
  have hfixed : f x = x := by
    by_contra hne
    obtain ⟨α, hα⟩ := hsep (f x) x hne
    have hpos : 0 < d α (f x) x := lt_of_le_of_ne (hnonneg α _ _) (Ne.symm hα)
    let ε := d α (f x) x / 2
    have hε : 0 < ε := half_pos hpos
    obtain ⟨F, δ, hδ, hF⟩ := hf x α ε hε
    choose M hM using fun β : A => hx β δ hδ
    obtain ⟨K, hK⟩ := hx α ε hε
    let n := max K (F.sup M)
    have hlocal : d α (f x) (f (u n)) < ε := hF (u n) fun β hβ => by
      rw [(hd β).2.1]
      exact hM β n ((Finset.le_sup hβ).trans (le_max_right _ _))
    have hlimit := hK (n + 1) (by dsimp [n]; omega)
    rw [hu] at hlimit
    have htri := (hd α).2.2 (f x) (f (u n)) x
    dsimp [ε] at hlocal hlimit
    linarith
  refine ⟨x, hfixed, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨α, hα⟩ := hsep y x hne
  obtain ⟨γ, c, hc, h⟩ := hcontract α
  have hpos : 0 < c * d α y x :=
    mul_pos hc (lt_of_le_of_ne (hnonneg α _ _) (Ne.symm hα))
  have hh := h y x
  rw [hy, hfixed] at hh
  linarith
