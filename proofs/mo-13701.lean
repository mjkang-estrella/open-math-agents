import OMAStatements.S_mo_13701

namespace OMA.X_mo_13701

open OMA.S_mo_13701 Finset

variable {A : Type} [DecidableEq A] (value : A → ℕ → ℤ)

private theorem can_mono (n q : ℕ) {t s : Finset A} (hts : t ⊆ s)
    (hs : CanWin value q s n) : CanWin value q t n := by
  induction n generalizing q t s with
  | zero =>
    change s = ∅ at hs
    change t = ∅
    simpa [hs] using hts
  | succ n ih =>
    simp only [CanWin] at hs ⊢
    rcases hs with h|⟨g,hl,hr⟩
    · exact Or.inl (by simpa [h] using hts)
    · exact Or.inr ⟨g,ih _ (filter_subset_filter _ hts) hl,ih _ (filter_subset_filter _ hts) hr⟩

private theorem choose_threshold (q : ℕ) {s : Finset A} (hs : s.Nonempty) (g : ℤ) :
    ∃ a ∈ s, (s.filter (fun p => value p q < value a q)) ⊆ s.filter (fun p => value p q < g) ∧
      (s.filter (fun p => value a q < value p q)) ⊆ s.filter (fun p => g < value p q) := by
  let T := s.filter (fun p => g ≤ value p q)
  by_cases hT : T.Nonempty
  · obtain ⟨a,ha,hmin⟩ := T.exists_min_image (fun p => value p q) hT
    have ha' := mem_filter.mp ha
    refine ⟨a,ha'.1,?_,?_⟩
    · intro p hp
      obtain ⟨hps,hpa⟩ := mem_filter.mp hp
      refine mem_filter.2 ⟨hps,?_⟩
      by_contra hg
      exact (not_le_of_gt hpa) (hmin p (mem_filter.2 ⟨hps,le_of_not_gt hg⟩))
    · intro p hp
      obtain ⟨hp,hap⟩ := mem_filter.mp hp
      exact mem_filter.2 ⟨hp,ha'.2.trans_lt hap⟩
  · obtain ⟨a,ha,hmax⟩ := s.exists_max_image (fun p => value p q) hs
    refine ⟨a,ha,?_,?_⟩
    · intro p hp
      have hp' := (mem_filter.mp hp).1
      apply mem_filter.2
      refine ⟨hp',?_⟩
      by_contra hg
      exact hT ⟨p,mem_filter.2 ⟨hp',le_of_not_gt hg⟩⟩
    · intro p hp
      obtain ⟨hp',hap⟩ := mem_filter.mp hp
      exact ((not_le_of_gt hap) (hmax p hp')).elim

private theorem search_iff (n q : ℕ) (s : Finset A) :
    searchWin value q s n = true ↔ CanWin value q s n := by
  induction n generalizing q s with
  | zero => simp [searchWin,CanWin]
  | succ n ih =>
    by_cases he : s = ∅
    · simp [searchWin,CanWin,he]
    · simp only [searchWin,CanWin,he,if_false,false_or,List.any_eq_true,
        mem_sort,mem_image,Bool.and_eq_true,ih]
      constructor
      · rintro ⟨g,_,h⟩
        exact ⟨g,h⟩
      · rintro ⟨g,hg,hg'⟩
        obtain ⟨a,ha,hl,hr⟩ := choose_threshold value q (nonempty_iff_ne_empty.2 he) g
        exact ⟨value a q,⟨a,ha,rfl⟩,can_mono value n _ hl hg,can_mono value n _ hr hg'⟩

private theorem can_of_card (n q : ℕ) (s : Finset A) (h : s.card ≤ n) :
    CanWin value q s n := by
  induction n generalizing q s with
  | zero => exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    by_cases he : s = ∅
    · exact Or.inl he
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.2 he
      have drop (P : A → Prop) [DecidablePred P] (hn : ¬ P a) : (s.filter P).card ≤ n := by
        have hs : s.filter P ⊂ s := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
          intro e
          have hf : a ∈ s.filter P := e.symm ▸ ha
          exact hn (mem_filter.mp hf).2
        exact Nat.le_of_lt_succ ((card_lt_card hs).trans_le h)
      exact Or.inr ⟨value a q, ih _ _ (drop _ (lt_irrefl _)), ih _ _ (drop _ (lt_irrefl _))⟩

theorem result : type_of% @OMA.S_mo_13701.main := by
  intro d q n s value
  exact ⟨search_iff value n q s, (search_iff value s.card q s).2 (can_of_card value s.card q s le_rfl)⟩

end OMA.X_mo_13701

theorem OMA.solution : type_of% @OMA.S_mo_13701.main := OMA.X_mo_13701.result
