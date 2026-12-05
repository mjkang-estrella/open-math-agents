import OMAStatements.S_mo_371353
import Mathlib

namespace OMA.X_mo_371353

open Submodule OMA.S_mo_371353

abbrev V := Fin 3 → ZMod 2

private theorem check (W : Fin 4 → Submodule (ZMod 2) V)
    (P : Fin 4 → V → Prop) (hP : ∀ i v, v ∈ W i ↔ P i v)
    (h₁ : ∀ i, ∃ v, ¬ P i v) (h₂ : ∀ v, ∃ i, P i v)
    (h₃ : ∀ i, ∃ v, P i v ∧ ∀ j, j ≠ i → ¬ P j v)
    (h₄ : ∀ v, (∀ i, P i v) → v = 0) : IsIrredundantCover W := by
  refine ⟨?_, ?_, ?_, bot_unique ?_⟩
  · intro i hi
    obtain ⟨v,hv⟩ := h₁ i
    exact hv ((hP i v).1 (hi ▸ mem_top))
  · intro v
    obtain ⟨i,hi⟩ := h₂ v
    exact ⟨i,(hP i v).2 hi⟩
  · intro i
    obtain ⟨v,hv,hx⟩ := h₃ i
    exact ⟨v,(hP i v).2 hv, fun j hj h ↦ hx j hj ((hP j v).1 h)⟩
  · intro v hv
    exact (mem_bot (ZMod 2)).2 (h₄ v fun i ↦ (hP i v).1 (((mem_iInf W).1 hv) i))

private def pair (x y v : V) : Prop := ∃ a b : ZMod 2, a • x + b • y = v
private def single (x v : V) : Prop := ∃ a : ZMod 2, a • x = v

private instance (x y v : V) : Decidable (pair x y v) := by unfold pair; infer_instance
private instance (x v : V) : Decidable (single x v) := by unfold single; infer_instance

private def P (t : Bool) (i : Fin 4) (v : V) : Prop :=
  if i=0 then pair x y v else if i=1 then pair x z v else if i=2 then
    if t then pair y z v else single (y+z) v else single (x+y+z) v

private instance (t : Bool) (i : Fin 4) (v : V) : Decidable (P t i v) := by
  unfold P
  infer_instance

private theorem covers (t : Bool) :
    ∀ (W : Fin 4 → Submodule (ZMod 2) V), (∀ i v, v ∈ W i ↔ P t i v) →
    IsIrredundantCover W := by
  intro W hW
  apply check W (P t) hW
  · cases t <;> decide +kernel
  · cases t <;> decide +kernel
  · cases t <;> decide +kernel
  · cases t <;> decide +kernel

theorem result : type_of% @OMA.S_mo_371353.main := by
  constructor
  · apply covers true
    intro i v
    fin_cases i <;>
      simp [P, pair, single, Submodule.mem_span_pair, Submodule.mem_span_singleton]
  · apply covers false
    intro i v
    fin_cases i <;>
      simp [P, pair, single, Submodule.mem_span_pair, Submodule.mem_span_singleton]

end OMA.X_mo_371353

theorem OMA.solution : type_of% @OMA.S_mo_371353.main := OMA.X_mo_371353.result
