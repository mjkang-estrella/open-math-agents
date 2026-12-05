import Mathlib

/-!
https://mathoverflow.net/questions/103880

Give conditions on a nonsingular matrix ensuring diagonal dominance of its
inverse, including matrices with negative entries. For each i, delete column
i and test whether the remaining part of row i is a linear combination of
the other shortened rows with sum of coefficient norms at most one.
Over the reals this is membership in the convex hull of those rows, their
negatives, and zero, so it is a finite linear feasibility test on the input.
The criterion is necessary and sufficient for weak row diagonal dominance.
It works over any normed field, in particular for real and complex matrices.
The MathOverflow thread supplies references but no answer to the question.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_103880

open Finset Matrix
open scoped BigOperators

def DiagonallyDominant {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} (B : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ i, ∑ j ∈ univ.erase i, ‖B i j‖ ≤ ‖B i i‖

def DeletedRowTest {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ i, ∃ w : Fin n → 𝕜, (∑ j ∈ univ.erase i, ‖w j‖) ≤ 1 ∧
    ∀ k, k ≠ i → A i k = ∑ j ∈ univ.erase i, w j*A j k

theorem main : ∀ (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜),
    IsUnit A.det → (DiagonallyDominant A⁻¹ ↔ DeletedRowTest A) := by
  sorry

end OMA.S_mo_103880
