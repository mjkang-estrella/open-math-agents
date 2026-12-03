import OMAStatements.S_arxiv_2112_08886

open OMA.S_arxiv_2112_08886

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  have hsymm (r : ℝ) (a b : EReal) : (r : EReal) - a ≤ b ↔ (r : EReal) - b ≤ a := by
    cases a using EReal.rec <;> cases b using EReal.rec <;>
      simp [← EReal.coe_sub, sub_le_iff_le_add, add_comm]
  have hgc (f : X → EReal) (g : Y → EReal) : rightConj Φ g ≤ f ↔ leftConj Φ f ≤ g := by
    constructor
    · intro h y
      apply iSup_le
      intro x
      exact (hsymm (Φ x y) (g y) (f x)).mp ((le_iSup _ y).trans (h x))
    · intro h x
      apply iSup_le
      intro y
      exact (hsymm (Φ x y) (f x) (g y)).mp ((le_iSup _ x).trans (h y))
  have hdown (g : X → EReal) : rightConj Φ (leftConj Φ g) ≤ g := (hgc g _).mpr le_rfl
  have hanti : Antitone (rightConj Φ) := by
    intro g₁ g₂ h x
    exact iSup_mono fun y => EReal.sub_le_sub le_rfl (h y)
  have henv (g : Y → EReal) :
      envelope Φ {s | g s.1 ≤ (s.2 : EReal)} = rightConj Φ g := by
    funext x
    apply le_antisymm
    · apply iSup_le
      intro s
      apply le_iSup_of_le s.val.1
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub le_rfl s.property
    · apply iSup_le
      intro y
      by_cases htop : g y = ⊤
      · simp [htop]
      by_cases hbot : g y = ⊥
      · suffices ht : envelope Φ {s | g s.1 ≤ (s.2 : EReal)} x = ⊤ by rw [ht]; exact le_top
        apply (EReal.eq_top_iff_forall_lt _).mpr
        intro r
        let p : {s : Y × ℝ // g s.1 ≤ (s.2 : EReal)} :=
          ⟨(y, Φ x y - (r + 1)), by simp [hbot]⟩
        apply lt_of_lt_of_le (b := ((r + 1 : ℝ) : EReal)) (by exact_mod_cast (show r < r + 1 by linarith))
        apply le_iSup_of_le p
        change ((r + 1 : ℝ) : EReal) ≤ ((Φ x y - (Φ x y - (r + 1)) : ℝ) : EReal)
        exact_mod_cast (show r + 1 ≤ Φ x y - (Φ x y - (r + 1)) by linarith)
      · let p : {s : Y × ℝ // g s.1 ≤ (s.2 : EReal)} :=
          ⟨(y, (g y).toReal), by simp [EReal.coe_toReal htop hbot]⟩
        apply le_iSup_of_le p
        change (Φ x y : EReal) - g y ≤ ((Φ x y - (g y).toReal : ℝ) : EReal)
        rw [EReal.coe_sub, EReal.coe_toReal htop hbot]
  constructor
  · constructor
    · rintro ⟨S, he⟩
      apply le_antisymm (hdown f)
      intro x
      rw [he]
      apply iSup_le
      intro p
      have hp (x' : X) : ((Φ x' p.val.1 : ℝ) : EReal) - p.val.2 ≤ f x' := by
        rw [← EReal.coe_sub, he]
        exact le_iSup (fun q : S => ((Φ x' q.val.1 - q.val.2 : ℝ) : EReal)) p
      have hj : leftConj Φ f p.val.1 ≤ (p.val.2 : EReal) :=
        iSup_le fun x' => (hsymm _ _ _).mp (hp x')
      apply le_iSup_of_le p.val.1
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub le_rfl (by rw [← he]; exact hj)
    · intro h
      exact ⟨_, h.symm.trans (henv (leftConj Φ f)).symm⟩
  · constructor
    · intro h
      exact ⟨_, h.symm⟩
    · rintro ⟨g, rfl⟩
      exact le_antisymm (hdown _) (hanti ((hgc (rightConj Φ g) g).mp le_rfl))
