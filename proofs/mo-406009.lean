import OMAStatements.S_mo_406009

namespace OMA.X_mo_406009

lemma rotate_pow_val {k : ℕ} (i : Fin k) (m : ℕ) :
    ((finRotate k ^ m) i).val = (i.val + m) % k := by
  letI := i.neZero
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
        ← Nat.add_mod, Nat.add_assoc]

lemma flip_eq_rotate (n m : ℕ) :
    ((finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n))) =
      finRotate (n + m) ^ m := by
  ext i
  rw [rotate_pow_val]
  rcases i with ⟨i, hi⟩
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  by_cases hn : i < n
  · rw [finAddFlip_apply_mk_left hn]
    change m + i = (i + m) % (n + m)
    rw [Nat.mod_eq_of_lt (by omega : i + m < n + m)]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (Nat.le_of_not_gt hn)]
    change i - n = (i + m) % (n + m)
    rw [show i + m = (i - n) + (n + m) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i - n < n + m)]

end OMA.X_mo_406009

open OMA.X_mo_406009 in
theorem OMA.solution : type_of% @OMA.S_mo_406009.main := by
  intro n m
  rw [flip_eq_rotate, map_pow, sign_finRotate, ← pow_mul]
  by_cases hm : m = 0
  · simp [hm]
  · have h : (n + m - 1) * m = n * m + m * (m - 1) := by
      rw [show n + m - 1 = n + (m - 1) by omega, add_mul, Nat.mul_comm (m - 1)]
    apply Units.ext
    change (-1 : ℤ) ^ ((n + m - 1) * m) = (-1 : ℤ) ^ (n * m)
    rw [h, pow_add, (Nat.even_mul_pred_self m).neg_one_pow, mul_one]
