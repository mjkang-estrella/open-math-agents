import OMAStatements.S_mo_191946

namespace OMA.X_mo_191946
open OMA.S_mo_191946

def w : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

def Y : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def sa : FreeSlot w := ⟨(0, 0), by decide⟩
def sb : FreeSlot w := ⟨(0, 1), by decide⟩
def sc : FreeSlot w := ⟨(2, 1), by decide⟩

def Emat (a b c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, b, 1, 0; 1, 0, 0, 0; 0, c, 0, 1; 0, 1, 0, 0]

theorem E_eq (x : FreeSlot w → ℂ) : echelonMatrix w x = Emat (x sa) (x sb) (x sc) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def xv (a b c : ℂ) : FreeSlot w → ℂ := fun s =>
  if s.1 = (0, 0) then a else if s.1 = (0, 1) then b else c

theorem xv_a (a b c : ℂ) : xv a b c sa = a := rfl
theorem xv_b (a b c : ℂ) : xv a b c sb = b := rfl
theorem xv_c (a b c : ℂ) : xv a b c sc = c := rfl

theorem hY : StrictlyUpper Y := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem nec (x : FreeSlot w → ℂ) (hx : x ∈ springerIntersection Y w) : x sa * x sc = 0 := by
  obtain ⟨U, hU, he⟩ := hx
  rw [E_eq] at he
  have e01 := congrFun (congrFun he 0) 1
  have e11 := congrFun (congrFun he 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_four] at e01 e11
  have u11 := hU 1 1 le_rfl
  have u21 := hU 2 1 (by decide)
  have u31 := hU 3 1 (by decide)
  simp [Y, Emat, u11, u21, u31] at e01 e11
  rw [← e11] at e01
  rcases e01 with h | h
  · rw [h]; ring
  · rw [h]; ring

theorem mem_of (a b c : ℂ) (hac : a * c = 0) : xv a b c ∈ springerIntersection Y w := by
  refine ⟨!![0, c, 0, 1; 0, 0, 0, 0; 0, 0, 0, -a; 0, 0, 0, 0], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · rw [E_eq, xv_a, xv_b, xv_c]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, Emat, Matrix.mul_apply, Fin.sum_univ_four, hac]

end OMA.X_mo_191946

open OMA.X_mo_191946 in
theorem OMA.solution : type_of% @OMA.S_mo_191946.main := by
  refine ⟨4, Y, w, hY, ⟨_, mem_of 1 0 0 (by simp)⟩, ?_⟩
  rintro ⟨d, f, g, hfg⟩
  dsimp only at hfg
  obtain ⟨h1, h2⟩ := hfg
  have hprod : g sa * g sc = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [MvPolynomial.eval_mul, map_zero]
    exact nec _ (h2 y).1
  rcases mul_eq_zero.mp hprod with h | h
  · have := congrFun (h1 _ (mem_of 1 0 0 (by simp))) sa
    simp only [h, map_zero, xv_a] at this
    exact zero_ne_one this
  · have := congrFun (h1 _ (mem_of 0 0 1 (by simp))) sc
    simp only [h, map_zero, xv_c] at this
    exact zero_ne_one this
