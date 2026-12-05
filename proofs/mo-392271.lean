import OMAStatements.S_mo_392271
import Mathlib

namespace OMA.X_mo_392271

private def plane (d : ℕ) (a b : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.cons a (Fin.cons b 0))

private theorem norm_plane (d : ℕ) (a b : ℝ) :
    ‖plane d a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp [plane]

private theorem dist_plane (d : ℕ) (a b c e : ℝ) :
    dist (plane d a b) (plane d c e) ^ 2 = (a - c) ^ 2 + (b - e) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [plane, Real.dist_eq, sq_abs]

end OMA.X_mo_392271

open OMA.X_mo_392271

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392271.main) := by
  rintro ⟨d, hd⟩
  let u := plane d (4/5) (3/5)
  let v := plane d (4/5) (-3/5)
  let w := plane d 1 0
  let x : Fin 3 → EuclideanSpace ℝ (Fin (d + 2)) := ![u,v,w]
  have hnorm (i : Fin 3) : ‖x i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    fin_cases i <;> norm_num [x, u, v, w, norm_plane]
  have huv : dist u v ^ 2 = 36/25 := by norm_num [u, v, dist_plane]
  have huw : dist u w ^ 2 = 2/5 := by norm_num [u, w, dist_plane]
  have hvw : dist v w ^ 2 = 2/5 := by norm_num [v, w, dist_plane]
  have h := hd (d + 2) (by omega) 8 (by norm_num) 3 x hnorm ![1,1,-2]
  have hp (r : ℝ) : r ^ (8 : ℝ) = (r ^ (2 : ℕ)) ^ (4 : ℕ) := by
    calc
      r ^ (8 : ℝ) = r ^ (8 : ℕ) := Real.rpow_natCast r 8
      _ = (r ^ (2 : ℕ)) ^ (4 : ℕ) := by rw [← pow_mul] 
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val_fin_one, x, hp, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), neg_zero, Real.exp_zero] at h
  simp [Matrix.vecHead, Matrix.vecTail] at h
  rw [dist_comm v u, dist_comm w u, dist_comm w v, huv, huw, hvw] at h
  have hfar : Real.exp (-((36/25 : ℝ) ^ 4)) ≤ 1/5 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((36/25 : ℝ) ^ 4)]
  have hnear : 97/100 ≤ Real.exp (-((2/5 : ℝ) ^ 4)) := by
    linarith [Real.add_one_le_exp (-((2/5 : ℝ) ^ 4))]
  linarith
