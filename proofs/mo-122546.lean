import OMAStatements.S_mo_122546
import Mathlib

open Set
open OMA.S_mo_122546

namespace OMA.X_mo_122546

private def A : NFA Unit Unit where
  step _ _ := univ
  start := univ
  accept := univ

private def B : NFA Unit Bool where
  step q _ := if q then ∅ else univ
  start := univ
  accept := {true}

private theorem stepSet_B (a : Unit) : B.stepSet univ a = univ := by
  apply eq_univ_of_forall
  intro q
  exact B.mem_stepSet.mpr ⟨false, mem_univ _, by simp [B]⟩

private theorem eval_B (x : List Unit) : B.evalFrom B.start x = univ := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [NFA.evalFrom_cons, show B.start = univ by rfl, stepSet_B]
    exact ih

end OMA.X_mo_122546

open OMA.X_mo_122546 in
theorem OMA.solution : type_of% @OMA.S_mo_122546.main := by
  refine ⟨Unit, Unit, Bool, inferInstance, inferInstance, inferInstance, A, B, ?_, ?_⟩
  · intro x _
    exact B.mem_accepts.mpr ⟨true, by simp [B], by rw [eval_B]; exact mem_univ _⟩
  · intro h
    let w : ℕ → Unit := fun _ => ()
    have hA : BuchiAccepts A w :=
      ⟨fun _ => (), mem_univ _, fun _ => mem_univ _, fun N => ⟨N, le_rfl, mem_univ _⟩⟩
    obtain ⟨r, _, hstep, haccept⟩ := h w hA
    obtain ⟨n, _, hn⟩ := haccept 0
    have heq : r n = true := hn
    have hs := hstep n
    simp [B, heq] at hs
