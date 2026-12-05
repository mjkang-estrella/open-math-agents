import OMAStatements.S_mo_287471

open Matrix Polynomial
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_287471.main := by
  intro n hn
  let d : Fin n → ℂ[X] := fun _ => X ^ 2 + 1
  refine ⟨1, d, ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.map_one _ (by simp) (by simp)]
    exact Matrix.PosDef.one
  · intro t
    rw [diagonal_map (by simp)]
    apply Matrix.PosDef.diagonal
    intro i
    simp only [Function.comp_apply, d, eval_add, eval_pow, eval_X, eval_one]
    exact_mod_cast show (0 : ℝ) < t ^ 2 + 1 by positivity
  · rintro ⟨U, hU⟩
    let ev := Polynomial.evalRingHom Complex.I
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ[X] => M.map ev) hU
    have hz : (Matrix.diagonal d).map ev = 0 := by
      rw [Matrix.diagonal_map (map_zero ev)]
      ext i j
      simp [Matrix.diagonal_apply, d, ev, Complex.I_sq]
    have ho : (1 : Matrix (Fin n) (Fin n) ℂ[X]).map ev = 1 :=
      Matrix.map_one ev (map_zero ev) (map_one ev)
    simp only [Matrix.map_mul, hz, ho, mul_zero, zero_mul] at he
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ⟨0, hn⟩ ⟨0, hn⟩) he
    simpa using h
