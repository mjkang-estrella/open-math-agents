import OMAStatements.S_mo_235978

open OMA.S_mo_235978 Finset

theorem OMA.solution : type_of% @OMA.S_mo_235978.main := by
  intro S _ _ P
  let U : Finset S := univ
  have dim (X : Finset S) : (↑((U \ X).card) : ℤ) + X.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show X ⊆ U from subset_univ _)
  have invol (X : Finset S) : U \ (U \ X) = X := by ext; simp [U]
  have grow (X D : Finset S) : P.f (X ∪ D) ≤ P.f X + 2*(D.card : ℤ) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert d D hd ih =>
      have sub := P.submod (X ∪ D) {d}
      have nonneg := P.mono ∅ ((X ∪ D) ∩ {d}) (empty_subset _)
      rw [P.empty] at nonneg
      have he : X ∪ insert d D = (X ∪ D) ∪ {d} := by ext; simp <;> tauto
      rw [he,card_insert_of_notMem hd,Nat.cast_add,Nat.cast_one]
      linarith [P.singleton d]
  have ds (X : Finset S) : IsSpanning (dualFun P) X ↔ IsMatching P.f (U \ X) := by
    unfold IsSpanning IsMatching dualFun
    simp only [sdiff_self, P.empty, add_zero]
    have hc := dim X
    dsimp [U] at *
    have := P.empty
    omega
  have dm (X : Finset S) : IsMatching (dualFun P) X ↔ IsSpanning P.f (U \ X) := by
    unfold IsMatching IsSpanning dualFun
    dsimp [U]
    omega
  have wt (w : S → ℤ) (X : Finset S) : weight w (U \ X) = weight w U - weight w X :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ X)
  refine ⟨by simp [dualFun], ?_, ?_, ?_, dm, ds, wt, ?_, ?_⟩
  · intro X Y h
    have inc : U \ Y ⊆ U \ X := by intro i hi; grind
    let D := (U \ X) \ (U \ Y)
    have eq : (U \ Y) ∪ D = U \ X := by rw [union_comm]; exact sdiff_union_of_subset inc
    have hb := grow (U \ Y) D
    rw [eq] at hb
    have dc : (D.card : ℤ) + (U \ Y).card = (U \ X).card := by exact_mod_cast card_sdiff_add_card_eq_card inc
    change 2*(X.card : ℤ)-P.f U+P.f (U \ X) ≤ 2*(Y.card : ℤ)-P.f U+P.f (U \ Y)
    linarith [dim X,dim Y]
  · intro X Y
    have sub := P.submod (U \ X) (U \ Y)
    have card : ((X ∪ Y).card : ℤ) + (X ∩ Y).card = X.card + Y.card := by exact_mod_cast card_union_add_card_inter X Y
    unfold dualFun
    rw [sdiff_union_distrib,sdiff_inter_distrib_right]
    dsimp [U] at sub
    linarith
  · intro x
    simp only [dualFun,card_singleton,Nat.cast_one,mul_one]
    linarith [P.mono (univ \ {x}) univ (subset_univ _)]
  · intro w t
    constructor
    · rintro ⟨X,h,hw⟩
      exact ⟨U \ X,(ds _).mpr (by simpa [invol] using h),by rw [wt,hw]⟩
    · rintro ⟨Y,h,hw⟩
      exact ⟨U \ Y,(ds _).mp h,by rw [wt,hw]; ring⟩
  · intro w t
    constructor
    · rintro ⟨X,h,hw⟩
      exact ⟨U \ X,(dm _).mpr (by simpa [invol] using h),by rw [wt,hw]⟩
    · rintro ⟨Y,h,hw⟩
      exact ⟨U \ Y,(dm _).mp h,by rw [wt,hw]; ring⟩
