import OMAStatements.S_arxiv_2002_11999

open OMA.S_arxiv_2002_11999

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_11999.main := by
  intro a b
  let f (i : ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let k := min i.1 i.2
    (k, if i.2 ≤ i.1 then i.1 - k else (a - k) + (i.2 - k), k)
  let g (p : ℕ × ℕ × ℕ) : ℕ × ℕ :=
    if p.2.1 ≤ a - p.1 then (p.1 + p.2.1, p.1)
    else (p.1, p.1 + (p.2.1 - (a - p.1)))
  let e : Fin (a + 1) × Fin (b + 1) ≃ criticalPoints a b := by
    refine
      { toFun := fun ij => ⟨f (ij.1.val, ij.2.val), ?_⟩
        invFun := fun p => ⟨⟨(g p.val).1, ?_⟩, ⟨(g p.val).2, ?_⟩⟩
        left_inv := ?_
        right_inv := ?_ }
    · obtain ⟨i,j⟩ := ij
      have hi := i.isLt
      have hj := j.isLt
      change min i.val j.val ≤ a ∧ min i.val j.val ≤ b ∧
        min i.val j.val +
            (if j.val ≤ i.val then i.val - min i.val j.val else
              (a - min i.val j.val) + (j.val - min i.val j.val)) +
            min i.val j.val ≤ a + b ∧ min i.val j.val = min i.val j.val
      by_cases h : j.val ≤ i.val
      · simp only [min_eq_right h, if_pos h]; exact ⟨by omega, by omega, by omega, trivial⟩
      · have h' : i.val ≤ j.val := by omega
        simp only [min_eq_left h', if_neg h]; exact ⟨by omega, by omega, by omega, trivial⟩
    · obtain ⟨⟨k,y,l⟩,hk,hb,hs,he⟩ := p
      simp only [Prod.fst, Prod.snd] at hk hb hs he
      change (g (k,y,l)).1 < a + 1
      dsimp [g]
      split <;> omega
    · obtain ⟨⟨k,y,l⟩,hk,hb,hs,he⟩ := p
      simp only [Prod.fst, Prod.snd] at hk hb hs he
      change (g (k,y,l)).2 < b + 1
      dsimp [g]
      split <;> omega
    · rintro ⟨i,j⟩
      have hi := i.isLt
      have hj := j.isLt
      apply Prod.ext <;> apply Fin.ext <;> dsimp [f,g]
      all_goals
        by_cases h : j.val ≤ i.val
        · simp only [min_eq_right h, if_pos h]
          rw [if_pos (by omega)] <;> omega
        · have h' : i.val ≤ j.val := by omega
          simp only [min_eq_left h', if_neg h]
          rw [if_neg (by omega)] <;> omega
    · rintro ⟨⟨k,y,l⟩,hk,hb,hs,he⟩
      simp only [Prod.fst, Prod.snd] at hk hb hs he
      subst l
      apply Subtype.ext
      change f (g (k,y,k)) = _
      by_cases hle : y ≤ a - k
      · have hmin : min (k+y) k = k := min_eq_right (by omega)
        simp only [g, if_pos hle, f, hmin, if_pos (show k ≤ k+y by omega)]
        congr 2 <;> omega
      · have hlt : ¬ k + (y - (a-k)) ≤ k := by omega
        have hmin : min k (k+(y-(a-k))) = k := min_eq_left (by omega)
        simp only [g, if_neg hle, f, hmin, if_neg hlt]
        congr 2 <;> omega
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
