import OMAStatements.S_arxiv_2312_16776
import Mathlib

open Finset Function OMA.S_arxiv_2312_16776

namespace OMA.X_arxiv_2312_16776

private theorem up_length {n : ℕ} (i j : Fin n) (hij : i ≠ j) (S : Finset (Fin n)) :
    IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} (lengthUp i j S) := by
  let L := lengthUp i j S
  have hjump (r : ℕ) : (step i j)^[r] none = none := iterate_fixed rfl r
  have hL : (step i j)^[L] (some S) ≠ none := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [L,lengthUp,hi,hj,step,iterate_succ_apply',mem_insert,mem_erase,hij,hij.symm]
  have hN : (step i j)^[L+1] (some S) = none := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [L,lengthUp,hi,hj,step,iterate_succ_apply',mem_insert,mem_erase,hij,hij.symm]
  refine ⟨hL,?_⟩
  intro r hr
  by_contra! hgt
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show L+1 ≤ r by omega)
  apply hr
  rw [hu,add_comm (L+1) u,iterate_add_apply,hN,hjump]

private theorem step_nonempty {n : ℕ} {i j : Fin n} (hij : i ≠ j) {S C : Finset (Fin n)}
    (h : step i j (some S) = some C) : C.Nonempty := by
  by_cases hj : j ∈ S <;> by_cases hi : i ∈ S
  · simp [step,hj,hi] at h
    subst C
    exact ⟨i,mem_erase.mpr ⟨hij,hi⟩⟩
  · simp [step,hj,hi] at h
    subst C
    exact ⟨i,mem_insert_self _ _⟩
  · simp [step,hj] at h
  · simp [step,hj] at h

private theorem inverse_step {n : ℕ} {i j : Fin n} (hij : i ≠ j) {S C : Finset (Fin n)}
    (h : step i j (some S) = some C) : step j i (some C) = some S := by
  by_cases hj : j ∈ S <;> by_cases hi : i ∈ S
  · simp [step,hj,hi] at h
    subst C
    simp [step,hi,hj,mem_erase,hij]
  · simp [step,hj,hi] at h
    subst C
    simp [step,hi,hj,erase_insert]
  · simp [step,hj] at h
  · simp [step,hj] at h

private theorem step_weight {n : ℕ} {i j : Fin n} {S C : Finset (Fin n)}
    (h : step i j (some S) = some C) :
    weight C - weight S = if Even (lengthUp i j S) then Pi.single i 1 else -(Pi.single j 1) := by
  by_cases hj : j ∈ S <;> by_cases hi : i ∈ S
  · simp [step,hj,hi] at h
    subst C
    funext k
    by_cases hk : k = j
    · subst k
      norm_num [weight,lengthUp,hj,hi,Pi.single_apply]
    · simp [weight,lengthUp,hj,hi,hk,mem_erase,Pi.single_apply]
  · simp [step,hj,hi] at h
    subst C
    funext k
    by_cases hk : k = i
    · subst k
      norm_num [weight,lengthUp,hj,hi,Pi.single_apply]
    · simp [weight,lengthUp,hj,hi,hk,mem_insert,Pi.single_apply]
  · simp [step,hj] at h
  · simp [step,hj] at h

end OMA.X_arxiv_2312_16776

open OMA.X_arxiv_2312_16776 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hadj S _
  have hij : i ≠ j := by
    rintro rfl
    omega
  refine ⟨up_length i j hij S, up_length j i hij.symm S,?_,?_,?_,?_⟩
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [lengthUp,hi,hj]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [lengthUp,weight,hi,hj]
  · intro C h
    exact h.elim (step_nonempty hij) (step_nonempty hij.symm)
  · intro C
    exact ⟨⟨inverse_step hij,inverse_step hij.symm⟩,step_weight⟩
