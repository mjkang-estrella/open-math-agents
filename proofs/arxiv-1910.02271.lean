import OMAStatements.S_arxiv_1910_02271
import Mathlib

open OMA.S_arxiv_1910_02271

namespace OMA.X_arxiv_1910_02271

private theorem step_right (n : ℕ) (ν x : ℂ) :
    R (n+2) ν x = 2*(ν+(n+1 : ℕ))/x * R (n+1) ν x - R n ν x := rfl

private theorem step_left (n : ℕ) (ν x : ℂ) :
    R (n+2) ν x = 2*ν/x * R (n+1) (ν+1) x - R n (ν+2) x := by
  induction n using Nat.twoStepInduction generalizing ν x with
  | zero => simp [R]; ring
  | one => simp [R]; ring
  | more n ih ih' =>
    rw [step_right (n+2) ν x, ih' ν x, ih ν x,
      step_right (n+1) (ν+1) x, step_right n (ν+2) x]
    push_cast
    ring

private theorem argument_sign (n : ℕ) (ν x : ℂ) :
    R n ν (-x) = (-1)^n * R n ν x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [R]
  | one => simp [R, div_neg]
  | more n ih ih' =>
    rw [step_right, step_right, ih, ih']
    simp only [pow_succ, div_neg]
    ring

private theorem order_sign (n : ℕ) (ν x : ℂ) :
    R n (1-n-ν) x = (-1)^n * R n ν x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [R]
  | one => simp [R, neg_div]
  | more n ih ih' =>
    rw [step_left n, step_right n, show 1-((n+2:ℕ):ℂ)-ν+1 = 1-((n+1:ℕ):ℂ)-ν by push_cast; ring,
      show 1-((n+2:ℕ):ℂ)-ν+2 = 1-(n:ℂ)-ν by push_cast; ring, ih, ih']
    push_cast
    simp only [pow_succ]
    ring

end OMA.X_arxiv_1910_02271

open OMA.X_arxiv_1910_02271 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main := by
  intro n
  refine ⟨fun ν x _ => ⟨argument_sign n ν x, (order_sign n ν x).symm⟩, ?_⟩
  intro α _ z
  unfold Q
  rw [show (1 - (n:ℂ) - n*(-z))/2 = 1 - n - (1-n-n*z)/2 by ring]
  exact order_sign _ _ _
