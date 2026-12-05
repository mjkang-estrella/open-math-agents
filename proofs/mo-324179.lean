import OMAStatements.S_mo_324179
import Mathlib

open Set OMA.S_mo_324179

theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ _ _ f hf ⟨s, hs, hfs⟩ d hX
  intro ι _ U hU hcov
  obtain ⟨k, V, hVo, hVcov, hVsub, hVmult⟩ := hX (fun i => f ⁻¹' U i)
    (fun i => (hU i).preimage hf) (fun x => hcov (f x))
  refine ⟨k, fun j => s ⁻¹' V j, fun j => (hVo j).preimage hs, fun y => hVcov (s y),
    fun j => ?_, fun y => ?_⟩
  · obtain ⟨i, hi⟩ := hVsub j
    refine ⟨i, fun y hy => ?_⟩
    have := hi hy
    simpa [hfs y] using this
  · have : OMA.S_mo_324179.multiplicity (fun j => s ⁻¹' V j) y =
        OMA.S_mo_324179.multiplicity V (s y) := by
      unfold OMA.S_mo_324179.multiplicity
      rfl
    rw [this]
    exact hVmult (s y)
