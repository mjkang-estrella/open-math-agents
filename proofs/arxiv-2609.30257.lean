import OMAStatements.S_arxiv_2609_30257

namespace OMA.X_arxiv_2609_30257

open OMA.S_arxiv_2609_30257

theorem descents_cons_cons (a b : ℕ) (rest : List ℕ) :
    descents (a :: b :: rest) = decide (b ≤ a) :: descents (b :: rest) := rfl

theorem descents_map_add (m : ℕ) : ∀ l : List ℕ, descents (l.map (m + ·)) = descents l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [List.map_cons, List.map_cons, descents_cons_cons, descents_cons_cons, ← List.map_cons,
      descents_map_add m (b :: rest)]
    simp

theorem main_lemma (p : ℕ → Bool) (b : Bool)
    (H : ∀ x y, p x = true → p y = false → decide (x ≤ y) = b ∧ decide (y ≤ x) = !b) :
    ∀ π : List ℕ, (descents (π.filter p)).Sublist (descents π) ∧
      (∀ y rest, π = y :: rest → p y = false → π.filter p ≠ [] →
        (b :: descents (π.filter p)).Sublist (descents π)) := by
  intro π
  induction π with
  | nil => exact ⟨by simp [descents], fun y rest h => by simp at h⟩
  | cons x π' ih =>
    obtain ⟨ihM, ihN⟩ := ih
    cases π' with
    | nil =>
      refine ⟨?_, ?_⟩
      · by_cases hx : p x = true
        · simp [List.filter_cons, hx, descents]
        · simp [List.filter_cons, hx, descents]
      · intro y rest h hy hne
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [List.filter_cons, hy] at hne
    | cons y rest =>
      rw [descents_cons_cons]
      refine ⟨?_, ?_⟩
      · by_cases hx : p x = true
        · rw [List.filter_cons_of_pos hx]
          cases hf : (y :: rest).filter p with
          | nil => simp [descents]
          | cons z zs =>
            rw [descents_cons_cons, ← hf]
            by_cases hy : p y = true
            · have hz : z = y := by
                rw [List.filter_cons_of_pos hy] at hf
                exact (List.cons.inj hf).1.symm
              subst hz
              exact ihM.cons₂ _
            · have hy' : p y = false := by simpa using hy
              by_cases hzb : decide (z ≤ x) = b
              · rw [hzb]
                have := ihN y rest rfl hy' (by rw [hf]; simp)
                exact this.cons _
              · have hyx := (H x y hx hy').2
                have : decide (z ≤ x) = decide (y ≤ x) := by
                  rw [hyx]; cases b <;> simp_all
                rw [this]
                exact ihM.cons₂ _
        · have hx' : p x = false := by simpa using hx
          rw [List.filter_cons_of_neg (by simp [hx'])]
          exact ihM.cons _
      · intro x' rest' h hx hne
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rw [List.filter_cons_of_neg (by simp [hx])] at hne ⊢
        by_cases hy : p y = true
        · have hyx := (H y x hy hx).1
          rw [hyx]
          exact ihM.cons₂ _
        · have hy' : p y = false := by simpa using hy
          exact (ihN y rest rfl hy' hne).cons _

end OMA.X_arxiv_2609_30257

open OMA.S_arxiv_2609_30257 OMA.X_arxiv_2609_30257 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30257.main := by
  intro u v t ⟨m, n, σ, τ, π, hm, hn, hσ, hτ, hπ, hfσ, hfτ, hu, hv, ht⟩
  subst hu hv ht
  constructor
  · rw [← hfσ]
    refine (main_lemma (fun i => decide (i < m)) true ?_ π).1
    intro x y hx hy
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hx hy
    constructor
    · simp; omega
    · simp; omega
  · rw [← descents_map_add m τ, ← hfτ]
    refine (main_lemma (fun i => decide (m ≤ i)) false ?_ π).1
    intro x y hx hy
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hx hy
    constructor
    · simp; omega
    · simp; omega
