import OMAStatements.S_mo_430389
import Mathlib

open Filter Set
open scoped unitInterval Topology

theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  classical
  intro u f hu hf
  let P : I × I → ℕ → Prop := fun w N =>
    w.2.val = 0 ∨ ∀ m ≥ N, ∀ n ≥ N, dist (u m w.1) (u n w.1) ≤ w.2.val / 2
  have ex (w : I × I) : ∃ N, P w N := by
    by_cases h : w.2.val = 0
    · exact ⟨0, Or.inl h⟩
    have hε : 0 < w.2.val / 4 := div_pos (lt_of_le_of_ne w.2.property.1 (Ne.symm h)) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf w.1) _ hε
    refine ⟨N, Or.inr fun m hm n hn => ?_⟩
    have hd := dist_triangle (u m w.1) (f w.1) (u n w.1)
    rw [dist_comm (f w.1)] at hd
    linarith [hN m hm, hN n hn]
  let Ψ : I × I → ℕ := fun w => Nat.find (ex w)
  have hle (w : I × I) (N : ℕ) : Ψ w ≤ N ↔ P w N := by
    constructor
    · intro h
      rcases Nat.find_spec (ex w) with hw|hw
      · exact Or.inl hw
      · exact Or.inr fun m hm n hn => hw m (h.trans hm) n (h.trans hn)
    · exact Nat.find_min' (ex w)
  refine ⟨Ψ, lowerSemicontinuous_iff_isClosed_preimage.mpr ?_, ?_⟩
  · intro N
    change IsClosed {w : I × I | Ψ w ≤ N}
    simp only [hle]
    have he : {w : I × I | P w N} =
        {w | w.2.val = 0} ∪ ⋂ m, ⋂ (_ : m ≥ N), ⋂ n, ⋂ (_ : n ≥ N),
          {w | dist (u m w.1) (u n w.1) ≤ w.2.val / 2} := by
      ext w
      simp [P]
    change IsClosed {w | P w N}
    rw [he]
    have hv : Continuous (fun w : I × I => w.2.val) := continuous_subtype_val.comp continuous_snd
    exact (isClosed_eq hv continuous_const).union
      (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun n =>
        isClosed_iInter fun _ => isClosed_le
          (((hu m).comp continuous_fst).dist ((hu n).comp continuous_fst))
          (hv.div_const 2))
  · intro x ε hε m hm
    have hw := (hle (x, ε) m).mp hm
    obtain h|h := hw
    · linarith
    have hh : dist (u m x) (f x) ≤ ε.val/2 := by
      apply le_of_tendsto (tendsto_const_nhds.dist (hf x))
      exact (eventually_ge_atTop m).mono fun n hn => h m le_rfl n hn
    linarith
