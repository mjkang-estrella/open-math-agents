import OMAStatements.S_mse_4932367

namespace OMA.X_mse_4932367
open OMA.S_mse_4932367

theorem step_lift {n : ℕ} (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  rcases c with ⟨tape, head, state⟩
  cases state with
  | none => rfl
  | some q =>
    rcases h : M q (tape head) with ⟨col, r, s⟩
    have hq : (Fin.castSucc q).val < n := q.isLt
    simp only [step, lift, Option.map_some, extend, dif_pos hq]
    simp only [Fin.val_castSucc, Fin.eta, h]

theorem run_lift {n : ℕ} (M : Rule n) (c : Configuration n) (t : ℕ) :
    run (extend M) (lift c) t = lift (run M c t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih, step_lift]

end OMA.X_mse_4932367

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  refine ⟨OMA.X_mse_4932367.run_lift M c t, ?_⟩
  rw [OMA.X_mse_4932367.run_lift M c t]
  simp [OMA.S_mse_4932367.lift]
