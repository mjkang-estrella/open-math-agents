import OMAStatements.S_arxiv_1810_12693
import Mathlib

open MulOpposite

namespace OMA.X_arxiv_1810_12693

variable {D : Type*} [Ring D] {m : ℕ}

def f (A : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) : Matrix (Fin m) (Fin m) D := A.transpose.map unop

def f' (B : Matrix (Fin m) (Fin m) D) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ := B.transpose.map op

theorem fmul (A B : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) : f (A * B) = f B * f A := by
  have := congrArg unop (map_mul (RingEquiv.mopMatrix (m := Fin m) (α := D)) A B)
  simpa [f] using this

theorem f1 : f (1 : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) = 1 := by
  have := congrArg unop (map_one (RingEquiv.mopMatrix (m := Fin m) (α := D)))
  simpa [f] using this

theorem f'mul (A B : Matrix (Fin m) (Fin m) D) : f' (A * B) = f' B * f' A := by
  ext i j; simp [f', Matrix.mul_apply]

theorem f'1 : f' (1 : Matrix (Fin m) (Fin m) D) = 1 := by
  ext i j; simp [f', Matrix.one_apply]; split_ifs <;> simp_all [eq_comm]

theorem f'f (A : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) : f' (f A) = A := by ext i j; simp [f, f']

theorem ff' (B : Matrix (Fin m) (Fin m) D) : f (f' B) = B := by ext i j; simp [f, f']

end OMA.X_arxiv_1810_12693

open OMA.X_arxiv_1810_12693 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  refine ⟨{
    toFun := fun g => ⟨f (↑g⁻¹ : Matrix (Fin m) (Fin m) Dᵐᵒᵖ), f (↑g : Matrix (Fin m) (Fin m) Dᵐᵒᵖ),
      by rw [← fmul, Units.mul_inv, f1], by rw [← fmul, Units.inv_mul, f1]⟩
    invFun := fun h => ⟨f' (↑h⁻¹ : Matrix (Fin m) (Fin m) D), f' (↑h : Matrix (Fin m) (Fin m) D),
      by rw [← f'mul, Units.mul_inv, f'1], by rw [← f'mul, Units.inv_mul, f'1]⟩
    left_inv := fun g => by
      ext1
      show f' (f (↑g : Matrix (Fin m) (Fin m) Dᵐᵒᵖ)) = ↑g
      exact f'f _
    right_inv := fun h => by
      ext1
      show f (f' (↑h : Matrix (Fin m) (Fin m) D)) = ↑h
      exact ff' _
    map_mul' := fun g h => by
      ext1
      show f (↑(g * h)⁻¹ : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) = f ↑g⁻¹ * f ↑h⁻¹
      rw [mul_inv_rev, Units.val_mul, fmul] }, fun g => rfl⟩
