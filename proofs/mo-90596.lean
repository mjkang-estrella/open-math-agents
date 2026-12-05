import OMAStatements.S_mo_90596

open OMA.S_mo_90596

namespace OMA.X_mo_90596

private def completion {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) :
    Arr (Option I)
  | some i, some j, some k => a i j k
  | some i, some j, none => u Ω a i j
  | some i, none, some k => u Ω a i k
  | none, some j, some k => u Ω a j k
  | some i, none, none => v Ω a i
  | none, some j, none => v Ω a j
  | none, none, some k => v Ω a k
  | none, none, none => w Ω a

private theorem specified {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    {b : Arr (Option I)} (hb : Extends Ω a b) : b = completion Ω a := by
  obtain ⟨⟨⟨hs₁,hs₂⟩,_,hm⟩,ha⟩ := hb
  have hu (i j : I) : b (some i) (some j) none = u Ω a i j := by
    have he := hm (some i) (some j)
    rw [Fintype.sum_option] at he
    simp only [ha] at he
    unfold u
    linarith
  have hv (i : I) : b (some i) none none = v Ω a i := by
    have he := hm (some i) none
    rw [Fintype.sum_option] at he
    simp_rw [← hs₂ (some i) _ none, hu] at he
    unfold v
    linarith
  have hv' (i : I) : b none none (some i) = v Ω a i := by
    rw [hs₂ none none (some i), hs₁ none (some i) none, hv]
  have hw : b none none none = w Ω a := by
    have he := hm none none
    rw [Fintype.sum_option] at he
    simp only [hv'] at he
    unfold w
    linarith
  funext i j k
  cases i <;> cases j <;> cases k
  · exact hw
  · exact hv' _
  · exact (hs₁ _ _ _).trans (hv _)
  · exact (hs₁ _ _ _).trans ((hs₂ _ _ _).trans (hu _ _))
  · exact hv _
  · exact (hs₂ _ _ _).trans (hu _ _)
  · exact hu _ _
  · exact ha _ _ _

end OMA.X_mo_90596

open OMA.X_mo_90596

theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  intro I _ Ω a
  constructor
  · constructor
    · rintro ⟨hΩ, ⟨ha₁,ha₂⟩, hb, hu, hv, hw⟩
      have hsu (i j : I) : u Ω a i j = u Ω a j i := by
        unfold u
        rw [hΩ (some i) (some j)]
        simp_rw [ha₁ i j]
      refine ⟨completion Ω a, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun _ _ _ => rfl⟩
      · intro i j k
        cases i <;> cases j <;> cases k <;> simp [completion, ha₁, hsu]
      · intro i j k
        cases i <;> cases j <;> cases k <;> simp [completion, ha₂, hsu]
      · intro i j k
        cases i <;> cases j <;> cases k <;> simpa only [completion] using
          (by first | exact hw | apply hv | apply hu | apply hb)
      · intro i j
        cases i <;> cases j <;> rw [Fintype.sum_option] <;> simp only [completion]
        · simp [w]
        · rw [hΩ none (some _)]
          simp [v]
        · simp [v]
        · simp [u]
    · rintro ⟨b,hb⟩
      have h := specified hb
      subst b
      obtain ⟨⟨⟨hs₁,hs₂⟩,hbit,hm⟩,_⟩ := hb
      refine ⟨?_, ⟨fun i j k => hs₁ (some i) (some j) (some k),
          fun i j k => hs₂ (some i) (some j) (some k)⟩,
        fun i j k => hbit (some i) (some j) (some k),
        fun i j => hbit (some i) (some j) none, fun i => hbit (some i) none none,
        hbit none none none⟩
      intro i j
      rw [← hm i j, ← hm j i]
      exact Finset.sum_congr rfl fun k _ => hs₁ i j k
  · intro b c hb hc
    exact (specified hb).trans (specified hc).symm
