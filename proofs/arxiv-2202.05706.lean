import OMAStatements.S_arxiv_2202_05706
import Mathlib

open OMA.S_arxiv_2202_05706

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv _ _
  constructor
  · refine ⟨⟨w,?_⟩,fun _ => rfl⟩
    intro u v
    change ((w u < w v ∧ (Fintype.card V : ℤ) - lv (w.symm (w v)) <
      (Fintype.card V : ℤ) - lv (w.symm (w u))) ∨
        (w v < w u ∧ (Fintype.card V : ℤ) - lv (w.symm (w u)) <
      (Fintype.card V : ℤ) - lv (w.symm (w v)))) ↔
      ((lv u < lv v ∧ w u < w v) ∨ (lv v < lv u ∧ w v < w u))
    rw [w.symm_apply_apply,w.symm_apply_apply]
    omega
  · intro root parent _ hroot _ _
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    obtain ⟨u,v⟩ := p
    constructor
    · rintro ⟨hu,_,hd,ha,hw | ⟨hw,hl⟩⟩
      · exact ⟨hu,hd,hw,ha⟩
      · have he := congrArg lv (w.injective hw)
        exact (ne_of_lt hl he.symm).elim
    · rintro ⟨hu,hd,hw,ha⟩
      have hv : v ≠ root := by
        rintro rfl
        obtain ⟨k,_,hk⟩ := hd
        exact hu (hk.symm.trans (Function.iterate_fixed hroot k))
      exact ⟨hu,hv,hd,ha,Or.inl hw⟩
