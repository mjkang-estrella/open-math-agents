import OMAStatements.S_arxiv_1905_07554

theorem OMA.X_arxiv_1905_07554.aux {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (G : ℕ → Submodule ℝ L)
    (hdeg : ∀ m n : ℕ, (0 < m ∨ 0 < n) → ∀ x ∈ G m, ∀ y ∈ G n, ⁅x, y⁆ ∈ G (m + n - 1)) :
    ∀ (xs : List L), (∀ x ∈ xs, x ∈ G 0) → ∀ (n : ℕ) (y : L), y ∈ G n → xs.length ≤ n →
      xs.foldr (fun x z => ⁅x, z⁆) y ∈ G (n - xs.length) := by
  intro xs
  induction xs with
  | nil => intro _ n y hy _; simpa using hy
  | cons a rest ih =>
    intro hxs n y hy hlen
    simp only [List.length_cons] at hlen
    have h1 := ih (fun x hx => hxs x (List.mem_cons_of_mem a hx)) n y hy (by omega)
    have h2 := hdeg 0 (n - rest.length) (Or.inr (by omega)) a (hxs a List.mem_cons_self) _ h1
    simp only [List.foldr_cons, List.length_cons]
    have : 0 + (n - rest.length) - 1 = n - (rest.length + 1) := by omega
    rw [this] at h2
    exact h2

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hdeg habel n xs hlen hxs y hy
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
    simp only [List.length_cons] at hlen
    have h1 := OMA.X_arxiv_1905_07554.aux G hdeg rest
      (fun x hx => hxs x (List.mem_cons_of_mem a hx)) n y hy (by omega)
    rw [show n - rest.length = 0 by omega] at h1
    simp only [List.foldr_cons]
    exact habel a (hxs a List.mem_cons_self) _ h1
