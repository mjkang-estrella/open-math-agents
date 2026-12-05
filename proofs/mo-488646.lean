import OMAStatements.S_mo_488646
import Mathlib.Tactic

namespace OMA.X_mo_488646
open Matrix OMA.S_mo_488646

def slot : Fin 3 → Fin 2 × Fin 2 := ![(0,0),(1,0),(0,1)]

def obs : Matrix (Fin 3) (Fin 2 × Fin 2) ℝ :=
  of fun i j => if j = slot i then 1 else 0

def response : Fin 3 → ℝ := ![0,1,1]

lemma obs_rank : obs.rank = 3 := by
  have sub : obs.submatrix id slot = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [obs, slot, Matrix.one_apply, submatrix]
  have lb := obs.rank_submatrix_le id slot
  rw [sub, rank_one, Fintype.card_fin] at lb
  exact le_antisymm (by simpa using obs.rank_le_card_height) lb

lemma loss_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    loss obs response X = (X 0 0)^2 + (1-X 0 1)^2 + (1-X 1 0)^2 := by
  have h (i : Fin 3) : (obs *ᵥ X.vec) i = X.vec (slot i) := by
    simp [obs, Matrix.mulVec, dotProduct, Finset.sum_ite_eq', ite_mul]
  simp [loss, h, Fin.sum_univ_succ, response, slot, Matrix.vec, add_assoc]

noncomputable def approx (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  vecMulVec ![t, 1] ![1, t⁻¹]

lemma approx_rank (t : ℝ) : (approx t).rank = 1 := by
  have sub : (approx t).submatrix (fun _ : Unit => 1) (fun _ : Unit => 0) = 1 := by
    ext i j
    cases i; cases j
    simp [approx, submatrix, vecMulVec]
  have lb := (approx t).rank_submatrix_le (fun _ : Unit => 1) (fun _ : Unit => 0)
  rw [sub, rank_one, Fintype.card_unit] at lb
  exact le_antisymm (rank_vecMulVec_le ..) lb

lemma approx_loss {t : ℝ} (h : t ≠ 0) : loss obs response (approx t) = t^2 := by
  simp [loss_eq, approx, vecMulVec, h]

end OMA.X_mo_488646

open Matrix OMA.X_mo_488646 OMA.S_mo_488646 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488646.main) := by
  intro H
  obtain ⟨X, hr, best⟩ := H 2 3 (by decide) (by decide) obs obs_rank response
  let e := loss obs response X
  have h0 : 0 ≤ e := by dsimp [e]; rw [loss_eq]; positivity
  have hz : e = 0 := by
    by_contra hn
    have hp : 0 < Real.sqrt e := Real.sqrt_pos.2 (lt_of_le_of_ne h0 (Ne.symm hn))
    have hb := best (approx (Real.sqrt e / 2)) (approx_rank _)
    rw [approx_loss (by positivity)] at hb
    change e ≤ _ at hb
    nlinarith [Real.sq_sqrt h0]
  change loss obs response X = 0 at hz
  rw [loss_eq] at hz
  have xx : X 0 0 = 0 := by nlinarith [sq_nonneg (1-X 0 1), sq_nonneg (1-X 1 0), sq_nonneg (X 0 0)]
  have xy : X 0 1 = 1 := by nlinarith [sq_nonneg (1-X 0 1), sq_nonneg (1-X 1 0), sq_nonneg (X 0 0)]
  have yx : X 1 0 = 1 := by nlinarith [sq_nonneg (1-X 0 1), sq_nonneg (1-X 1 0), sq_nonneg (X 0 0)]
  have hdet : X.det ≠ 0 := by norm_num [det_fin_two, xx, xy, yx]
  have := rank_of_det_ne_zero hdet
  simp [hr] at this
