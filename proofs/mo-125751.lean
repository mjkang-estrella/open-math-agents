import OMAStatements.S_mo_125751

/-!
For each of the 30 nonempty proper sets of conditions, one of the explicit pairs of matchings below
(on at most 10 points) satisfies the selected conditions while their composite violates one of
them. The pairs were found by an exhaustive search and are checked here in the kernel.
-/

namespace OMA.X_mo_125751

open OMA.S_mo_125751

def W : List (ℕ × List ℕ × List ℕ) :=
  [(4, [2, 4, 0, 5, 1, 3, 7, 6], [1, 0, 3, 2, 5, 4, 7, 6]),
    (4, [1, 0, 3, 2, 5, 4, 7, 6], [1, 0, 4, 6, 2, 7, 3, 5]),
    (3, [3, 5, 4, 0, 2, 1], [1, 0, 3, 2, 5, 4]),
    (3, [1, 0, 3, 2, 5, 4], [4, 3, 5, 1, 0, 2]),
    (4, [1, 0, 4, 5, 2, 3, 7, 6], [2, 4, 0, 5, 1, 3, 7, 6]),
    (4, [1, 0, 4, 6, 2, 7, 3, 5], [1, 0, 4, 5, 2, 3, 7, 6]),
    (5, [1, 0, 3, 2, 5, 4, 8, 9, 6, 7], [1, 0, 5, 6, 7, 2, 3, 4, 9, 8]),
    (5, [1, 0, 5, 6, 7, 2, 3, 4, 9, 8], [2, 3, 0, 1, 5, 4, 7, 6, 9, 8])]

def good (s : Finset (Fin 5)) (w : ℕ × List ℕ × List ℕ) : Prop :=
  IsMatching w.1 w.2.1 = true ∧ IsMatching w.1 w.2.2 = true ∧
    (∀ c ∈ s, Holds w.1 w.2.1 c = true ∧ Holds w.1 w.2.2 c = true) ∧
    ∃ c ∈ s, Holds w.1 (compose w.1 w.2.1 w.2.2) c = false

instance (s : Finset (Fin 5)) (w : ℕ × List ℕ × List ℕ) : Decidable (good s w) := by
  unfold good; infer_instance

theorem check : ∀ s ∈ (Finset.univ : Finset (Finset (Fin 5))), s.Nonempty → s ≠ Finset.univ →
    ∃ w ∈ W, good s w := by
  decide +kernel

end OMA.X_mo_125751

open OMA.X_mo_125751 in
theorem OMA.solution : type_of% @OMA.S_mo_125751.main := by
  intro s hne hnu
  obtain ⟨w, _, h⟩ := check s (Finset.mem_univ _) hne hnu
  exact ⟨w.1, w.2.1, w.2.2, h⟩
