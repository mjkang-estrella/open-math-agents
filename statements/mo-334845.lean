import Mathlib

/-!
https://mathoverflow.net/questions/334845 asks, in its second question,
for a planting whose visibility count dominates all competitors at every
radius. Each half-open unit lattice square in the first quadrant receives
exactly d distinct trees. Complex numbers model the Euclidean plane.
A tree is visible if an unobstructed segment from the origin reaches its
bounding circle. As stipulated in the question, visibility is zero when
a disk engulfs the origin. Cardinality allows infinitely many visible
trees. The universal optimum does not exist for any d at least two.
The posted MathOverflow answer gives a heuristic for the separate random
planting question rather than settling this optimization question.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_334845
open Set

structure Planting (d : ℕ) where
  tree : ℕ → ℕ → Fin d → ℂ
  re_mem : ∀ (i j : ℕ) (k : Fin d), (tree i j k).re ∈ Ioc (i:ℝ) (i+1)
  im_mem : ∀ (i j : ℕ) (k : Fin d), (tree i j k).im ∈ Ioc (j:ℝ) (j+1)
  distinct : ∀ i j, Function.Injective (tree i j)

def centers {d : ℕ} (A : Planting d) : Set ℂ := {z | ∃ i j k, A.tree i j k = z}

def visible {d : ℕ} (A : Planting d) (r : ℝ) : Set ℂ :=
  {p | p ∈ centers A ∧ (∀ z ∈ centers A, r < ‖z‖) ∧
    ∃ q : ℂ, ‖q-p‖ = r ∧ ∀ t ∈ Ico (0:ℝ) 1, ∀ z ∈ centers A, r < ‖t • q-z‖}

theorem main : ∀ d : ℕ, 0 < d → ∃ A : Planting d, ∀ (B : Planting d) (r : ℝ), 0 < r →
    Cardinal.mk (visible B r) ≤ Cardinal.mk (visible A r) := by
  sorry

end OMA.S_mo_334845
