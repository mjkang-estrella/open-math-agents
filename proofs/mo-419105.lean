import OMAStatements.S_mo_419105
import Mathlib

theorem OMA.X_mo_419105.closed_const (f : OMA.S_mo_419105.Matrix Empty) :
    ∀ {A A' : Type} (P : A → Prop) (P' : A' → Prop) (s : Empty → A) (s' : Empty → A'),
      (f.holds P s ↔ f.holds P' s') := by
  induction f with
  | atom v => exact v.elim
  | top => intros; exact Iff.rfl
  | neg f ih => intro A A' P P' s s'; exact not_congr (ih P P' s s')
  | conj f g ihf ihg => intro A A' P P' s s'; exact and_congr (ihf P P' s s') (ihg P P' s s')

theorem OMA.X_mo_419105.unit_dep (f : OMA.S_mo_419105.Matrix Unit) :
    ∀ {A A' : Type} (P : A → Prop) (P' : A' → Prop) (s : Unit → A) (s' : Unit → A'),
      (P (s ()) ↔ P' (s' ())) → (f.holds P s ↔ f.holds P' s') := by
  induction f with
  | atom v => intro A A' P P' s s' h; exact h
  | top => intros; exact Iff.rfl
  | neg f ih => intro A A' P P' s s' h; exact not_congr (ih P P' s s' h)
  | conj f g ihf ihg => intro A A' P P' s s' h; exact and_congr (ihf P P' s s' h) (ihg P P' s s' h)

open OMA.S_mo_419105 in
theorem OMA.solution : type_of% @OMA.S_mo_419105.main := by
  let f : OMA.S_mo_419105.Matrix Bool :=
    .conj (.neg (.conj (.atom true) (.atom false))) (.neg (.conj (.neg (.atom true)) (.neg (.atom false))))
  have hφ : ∀ {A : Type} (P : A → Prop), (Sentence.allEx f).holds P ↔
      ∀ x, ∃ y, ¬ (P y ∧ P x) ∧ ¬ (¬ P y ∧ ¬ P x) := by
    intro A P
    simp only [Sentence.holds, f, OMA.S_mo_419105.Matrix.holds, if_true, Bool.false_eq_true, if_false]
  refine ⟨Sentence.allEx f, ?_, ?_⟩
  · intro A B _ _ P Q i hPQ h
    rw [hφ] at h ⊢
    obtain ⟨a0⟩ := ‹Nonempty A›
    obtain ⟨y0, hy0⟩ := h a0
    have hex : ∃ a1 a2, P a1 ∧ ¬ P a2 := by
      by_cases ha : P a0
      · exact ⟨a0, y0, ha, fun hy => hy0.1 ⟨hy, ha⟩⟩
      · exact ⟨y0, a0, by_contra fun hy => hy0.2 ⟨hy, ha⟩, ha⟩
    obtain ⟨a1, a2, h1, h2⟩ := hex
    intro x
    by_cases hx : Q x
    · exact ⟨i a2, fun h => h2 ((hPQ a2).2 h.1), fun h => h.2 hx⟩
    · exact ⟨i a1, fun h => hx h.2, fun h => h.1 ((hPQ a1).1 h1)⟩
  · rintro ⟨ψ, hψe, hψ⟩
    have hBool : (Sentence.allEx f).holds (fun b : Bool => b = true) := by
      rw [hφ]
      intro x
      refine ⟨!x, ?_, ?_⟩ <;> cases x <;> simp
    have hUnit : ∀ c : Prop, ¬ (Sentence.allEx f).holds (fun _ : Unit => c) := by
      intro c h
      rw [hφ] at h
      obtain ⟨y, h1, h2⟩ := h ()
      by_cases hc : c
      · exact h1 ⟨hc, hc⟩
      · exact h2 ⟨hc, hc⟩
    cases ψ with
    | closed g =>
      have h1 := (hψ Bool (fun b : Bool => b = true)).1 hBool
      have h2 : (Sentence.closed g).holds (fun _ : Unit => True) :=
        (OMA.X_mo_419105.closed_const g _ _ _ _).1 h1
      exact hUnit True ((hψ Unit (fun _ : Unit => True)).2 h2)
    | ex g =>
      have h1 := (hψ Bool (fun b : Bool => b = true)).1 hBool
      obtain ⟨x, hx⟩ := h1
      have h2 : (Sentence.ex g).holds (fun _ : Unit => x = true) :=
        ⟨(), (OMA.X_mo_419105.unit_dep g (fun b : Bool => b = true) (fun _ : Unit => x = true)
          (fun _ => x) (fun _ => ()) Iff.rfl).1 hx⟩
      exact hUnit (x = true) ((hψ Unit (fun _ : Unit => x = true)).2 h2)
    | all g => exact hψe.elim
    | allEx g => exact hψe.elim
