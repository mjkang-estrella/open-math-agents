import OMAStatements.S_arxiv_2509_16868

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a hn hc hg i
  have ratio (p : ℤ) (m : ℕ) (h : ∀ j ∈ Icc p (p + (m : ℤ) + 1), 0 < a j) :
      a (p + m + 1) / a (p + m) ≤ a (p + 1) / a p := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hprev : ∀ j ∈ Icc p (p + (m : ℤ) + 1), 0 < a j := by
        intro j hj
        exact h j ⟨hj.1, by have := hj.2; omega⟩
      have hp₁ := h (p + m + 1) (by constructor <;> omega)
      have hp₀ := h (p + m) (by constructor <;> omega)
      apply le_trans ?_ (ih hprev)
      rw [show p + ((m + 1 : ℕ) : ℤ) = p + m + 1 by omega]
      apply (div_le_div_iff₀ hp₁ hp₀).2
      have hs := hc (p + (m : ℤ) + 1)
      rw [show p + (m : ℤ) + 1 - 1 = p + m by omega] at hs
      rw [← sq, mul_comm]
      exact hs
  have nonnegRadius (k : ℕ) : a (i - (k : ℤ)) * a (i + k) ≤ a i ^ 2 := by
    induction k with
    | zero => simp [pow_two]
    | succ k ih =>
      let p := i - (k.succ : ℤ)
      let q := i + (k.succ : ℤ)
      change a p * a q ≤ a i ^ 2
      by_cases hP : a p = 0
      · simpa [hP] using sq_nonneg (a i)
      by_cases hQ : a q = 0
      · simpa [hQ] using sq_nonneg (a i)
      have hpos (j : ℤ) (hj : j ∈ Icc p q) : 0 < a j := by
        apply lt_of_le_of_ne (hn j)
        intro hz
        have hpj := hj.1
        have hjq := hj.2
        by_cases hp : p = j
        · exact hP (hp ▸ hz.symm)
        by_cases hq : j = q
        · exact hQ (hq ▸ hz.symm)
        exact hg p j q (lt_of_le_of_ne hpj hp) (lt_of_le_of_ne hjq hq) hP hQ hz.symm
      have he₁ : p + ((2 * k + 1 : ℕ) : ℤ) = i + k := by dsimp [p]; omega
      have he₂ : p + ((2 * k + 1 : ℕ) : ℤ) + 1 = q := by dsimp [q]; omega
      have he₃ : p + 1 = i - k := by dsimp [p]; omega
      have hh := ratio p (2 * k + 1) (by simpa only [he₂] using hpos)
      rw [he₂, he₁, he₃] at hh
      have hp := hpos p (by constructor <;> dsimp [p, q] <;> omega)
      have hq := hpos (i + k) (by constructor <;> dsimp [p, q] <;> omega)
      have hle := (div_le_div_iff₀ hq hp).mp hh
      exact (by simpa only [mul_comm (a p) (a q)] using hle : a p * a q ≤ _).trans ih
  intro k
  cases k with
  | ofNat k => exact nonnegRadius k
  | negSucc k =>
    have hn' : Int.negSucc k = -(k.succ : ℤ) := by omega
    rw [hn', sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    exact nonnegRadius k.succ
