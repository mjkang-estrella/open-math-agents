import OMAStatements.S_mo_231938
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  classical
  intro n A
  constructor
  · intro h
    let d (i j : Fin n) : ℂ := if j = i then -1 else 1
    have hd (i : Fin n) : diagonal (d i) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      apply Matrix.mem_unitaryGroup_iff.mpr
      change diagonal (d i) * (diagonal (d i)).conjTranspose = 1
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      by_cases h : j = i <;> simp [d,h]
    have hoff (i j : Fin n) (hij : i ≠ j) : A i j = 0 := by
      have he := congrFun (congrFun (h _ (hd i)) i) j
      change (A * diagonal (d i)) i j = (diagonal (d i) * A) i j at he
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have hz : A i j = -A i j := by simpa [d,hij.symm] using he
      linear_combination (1/2 : ℂ) * hz
    let f (i : Fin n) := A i i
    have hf : A = diagonal f := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [f]
      · rw [diagonal_apply_ne _ hij, hoff i j hij]
    have hfconst (i j : Fin n) : f i = f j := by
      let σ := Equiv.swap i j
      let U := σ.permMatrix ℂ
      have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        apply Matrix.mem_unitaryGroup_iff.mpr
        change σ.permMatrix ℂ * (σ.permMatrix ℂ).conjTranspose = 1
        rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
      have hij : U i j = 1 := by
        simp [U, σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      have he := h U hU
      rw [hf] at he
      have hp := congrFun (congrFun he i) j
      change (diagonal f * U) i j = (U * diagonal f) i j at hp
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hij, mul_one, one_mul] at hp
      exact hp
    by_cases hn : 0 < n
    · let i : Fin n := ⟨0, hn⟩
      refine ⟨f i, ?_⟩
      rw [hf]
      congr 1
      exact funext fun j => hfconst j i
    · have hz : n = 0 := by omega
      subst n
      exact ⟨0, Subsingleton.elim _ _⟩
  · rintro ⟨c,rfl⟩ U _
    exact (Matrix.scalar_commute (n := Fin n) c (Commute.all c) U).eq
