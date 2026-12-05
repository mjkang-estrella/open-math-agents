import OMAStatements.S_mo_373299

open OMA.S_mo_373299

theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  constructor
  · intro m₁ m₂ m₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
    let S := step m₂ (step m₁ {0})
    have hmem (m : Fin 6 → Fin 6) (s : Finset (Fin 6)) (v : Fin 6) :
        v ∈ step m s ↔ v ∈ s ∨ m v ∈ s := by simp [step]
    have h0 : (0 : Fin 6) ∈ step m₁ {0} := (hmem _ _ _).2 (Or.inl (by simp))
    have h1 : m₁ 0 ∈ step m₁ {0} := (hmem _ _ _).2 (Or.inr (by simp [(h₁ 0).1]))
    have ha : (0 : Fin 6) ∈ S := (hmem _ _ _).2 (Or.inl h0)
    have hb : m₁ 0 ∈ S := (hmem _ _ _).2 (Or.inl h1)
    have hc : m₂ 0 ∈ S := (hmem _ _ _).2 (Or.inr (by rwa [(h₂ 0).1]))
    have hd : m₂ (m₁ 0) ∈ S := (hmem _ _ _).2 (Or.inr (by rwa [(h₂ (m₁ 0)).1]))
    have h01 := (h₁ 0).2
    have h02 := (h₂ 0).2
    have h12 := h₁₂ 0
    have h13 := (h₂ (m₁ 0)).2
    have h03 : m₂ (m₁ 0) ≠ 0 := by
      intro e
      exact h12 (by simpa [(h₂ (m₁ 0)).1] using (congrArg m₂ e))
    have h23 : m₂ (m₁ 0) ≠ m₂ 0 := by
      intro e
      exact h01 (by simpa [(h₂ (m₁ 0)).1, (h₂ 0).1] using congrArg m₂ e)
    ext v
    change (v ∈ step m₃ S) ↔ v ∈ Finset.univ
    simp only [Finset.mem_univ, iff_true]; rw [hmem]
    by_contra! hv
    have hv' := (h₃ v).2
    have hv0 : (0 : Fin 6) ≠ v := fun e => hv.1 (e ▸ ha)
    have hv1 : m₁ 0 ≠ v := fun e => hv.1 (e ▸ hb)
    have hv2 : m₂ 0 ≠ v := fun e => hv.1 (e ▸ hc)
    have hv3 : m₂ (m₁ 0) ≠ v := fun e => hv.1 (e ▸ hd)
    have hmv0 : (0 : Fin 6) ≠ m₃ v := fun e => hv.2 (e ▸ ha)
    have hmv1 : m₁ 0 ≠ m₃ v := fun e => hv.2 (e ▸ hb)
    have hmv2 : m₂ 0 ≠ m₃ v := fun e => hv.2 (e ▸ hc)
    have hmv3 : m₂ (m₁ 0) ≠ m₃ v := fun e => hv.2 (e ▸ hd)
    have hcovered (w : Fin 6) :
        w = 0 ∨ w = m₁ 0 ∨ w = m₂ 0 ∨ w = m₂ (m₁ 0) ∨ w = v ∨ w = m₃ v := by
      let T : Finset (Fin 6) := {0, m₁ 0, m₂ 0, m₂ (m₁ 0), v, m₃ v}
      have hcard : T.card = 6 := by
        simp [T, Finset.card_insert_of_notMem, h01.symm, h02.symm, h12, h13.symm,
          h03.symm, h23.symm, hv0, hv1, hv2, hv3, hmv0, hmv1, hmv2, hmv3, hv'.symm]
      have hT : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hcard)
      have hw : w ∈ T := hT ▸ Finset.mem_univ w
      simpa [T] using hw
    have hn (w : Fin 6) (hw : w ≠ v) (hw' : w ≠ m₃ v) : w ∈ S := by
      rcases hcovered w with h | h | h | h | h | h
      · exact h ▸ ha
      · exact h ▸ hb
      · exact h ▸ hc
      · exact h ▸ hd
      · exact (hw h).elim
      · exact (hw' h).elim
    have hm₂v : m₂ v = m₃ v := by
      by_contra hne'
      have hq := hn (m₂ v) (h₂ v).2 hne'
      have hs₂ (x : Fin 6) (hx : x ∈ S) : m₂ x ∈ S := by
        rcases (hmem _ _ _).mp hx with h | h
        · exact (hmem _ _ _).2 (Or.inr (by simpa [(h₂ x).1] using h))
        · exact (hmem _ _ _).2 (Or.inl h)
      exact hv.1 (by simpa [(h₂ v).1] using hs₂ _ hq)
    exact h₂₃ v hm₂v
  · refine ⟨![1, 0, 3, 2, 5, 4], ![2, 4, 0, 5, 1, 3], ![3, 5, 4, 0, 2, 1], ?_⟩
    unfold IsPM step
    decide
