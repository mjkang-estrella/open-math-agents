import OMAStatements.S_mo_464445
import Mathlib

open Finset OMA.S_mo_464445

namespace OMA.X_mo_464445

private theorem parity {V : Type} [DecidableEq V] (A B : Finset (Sym2 V)) (v : V) :
    deg (symmDiff A B) v % 2 = (deg A v + deg B v) % 2 := by
  let s := A.filter (fun e => v ∈ e)
  let t := B.filter (fun e => v ∈ e)
  have hfilter : (symmDiff A B).filter (fun e => v ∈ e) = symmDiff s t := by
    ext e
    simp only [s,t,Finset.mem_filter,Finset.mem_symmDiff]
    tauto
  unfold deg
  rw [hfilter]
  change (symmDiff s t).card % 2 = (s.card+t.card) % 2
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro z hs ht
    exact (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1
  have hl := card_sdiff_add_card_eq_card (inter_subset_left : s∩t ⊆ s)
  have hr := card_sdiff_add_card_eq_card (inter_subset_right : s∩t ⊆ t)
  have hh₁ : s \ (s∩t) = s \ t := by ext e; simp
  have hh₂ : t \ (s∩t) = t \ s := by ext e; simp
  rw [hh₁] at hl
  rw [hh₂] at hr
  change ((s \ t) ∪ (t \ s)).card % 2 = _
  rw [Finset.card_union_of_disjoint hd]
  omega

private theorem subset_diff {U : Type} [DecidableEq U] {A B C : Finset U} (ha : A ⊆ C)
    (hb : B ⊆ C) : symmDiff A B ⊆ C :=
  Finset.symmDiff_subset_union.trans (Finset.union_subset ha hb)

private theorem even_iff_mod {n : ℕ} : Even n ↔ n % 2 = 0 :=
  even_iff_two_dvd.trans Nat.dvd_iff_mod_eq_zero

end OMA.X_mo_464445

open OMA.X_mo_464445 in
theorem OMA.solution : type_of% @OMA.S_mo_464445.main := by
  intro V _ _ G _
  refine ⟨⟨empty_subset _,fun v => by simp [deg]⟩, ?_, ?_⟩
  · intro A B ⟨ha,he⟩ ⟨hb,hf⟩
    refine ⟨subset_diff ha hb,fun v => even_iff_mod.mpr ?_⟩
    rw [parity, Nat.add_mod, even_iff_mod.mp (he v), even_iff_mod.mp (hf v)]
  · intro O ⟨ho,hodd⟩
    refine ⟨?_,?_,?_⟩
    · rintro F ⟨hf,he⟩
      refine ⟨subset_diff ho hf,fun v => Nat.odd_iff.mpr ?_⟩
      rw [parity, Nat.add_mod, Nat.odd_iff.mp (hodd v), even_iff_mod.mp (he v)]
    · intro F hF H hH he
      have hh := congrArg (symmDiff O) he
      simpa only [symmDiff_symmDiff_cancel_left] using hh
    · rintro F ⟨hF,hFodd⟩
      refine ⟨symmDiff O F, ⟨subset_diff ho hF,fun v => even_iff_mod.mpr ?_⟩,
        symmDiff_symmDiff_cancel_left _ _⟩
      rw [parity, Nat.add_mod, Nat.odd_iff.mp (hodd v), Nat.odd_iff.mp (hFodd v)]
