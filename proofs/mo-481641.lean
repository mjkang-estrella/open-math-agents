import OMAStatements.S_mo_481641

open Finset OMA.S_mo_481641

namespace OMA.X_mo_481641

private lemma edge_formula {k : ℕ} {F G : Finset (Fin (k + 1))}
    (hF : F.Nonempty) (hFG : F ⊆ G) :
    edgeLen F G = Real.sqrt (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) := by
  have ha : (F.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hF).ne'
  have hb : (G.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (hF.mono hFG)).ne'
  have h (i : Fin (k + 1)) :
      (bary F i - bary G i) ^ 2 =
        (if i ∈ F then (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) ^ 2 else 0) +
          (if i ∈ G \ F then (1 / (G.card : ℝ)) ^ 2 else 0) := by
    by_cases hi : i ∈ F
    · simp [bary, hi, hFG hi]
    by_cases hg : i ∈ G
    · simp [bary, hi, hg]
    · simp [bary, hi, hg]
  have trunc (S : Finset (Fin (k + 1))) (x : ℝ) :
      (∑ i : Fin (k + 1), if i ∈ S then x else 0) = (S.card : ℝ) * x := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  unfold edgeLen
  congr 1
  simp_rw [h]
  rw [Finset.sum_add_distrib, trunc, trunc, card_sdiff_of_subset hFG, Nat.cast_sub (card_mono hFG)]
  field_simp [ha, hb]
  ring

end OMA.X_mo_481641

open OMA.X_mo_481641

theorem OMA.solution : type_of% @OMA.S_mo_481641.main := by
  intro k hk
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : 0 < (k : ℝ) + 1 := by positivity
  have hsqrt : 1 / Real.sqrt ((k : ℝ) * (k + 1)) =
      Real.sqrt (1 / ((k : ℝ) * (k + 1))) := by simp only [one_div, Real.sqrt_inv]
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hFG
    let a := (F.card : ℝ)
    let b := (G.card : ℝ)
    have hab : F.card < G.card := card_lt_card hFG
    have hbN : G.card ≤ k + 1 := by simpa using card_le_univ G
    have ha₁ : 1 ≤ a := by
      dsimp [a]
      exact_mod_cast (Nat.succ_le_iff.mpr (card_pos.mpr hF))
    have ha : 0 < a := by linarith
    have hb : 0 < b := by
      dsimp [b]
      exact_mod_cast (hF.mono hFG.le).card_pos
    have hbk : b ≤ (k : ℝ) + 1 := by dsimp [b]; exact_mod_cast hbN
    have hak : a ≤ (k : ℝ) := by dsimp [a]; exact_mod_cast (show F.card ≤ k by omega)
    have hgap : 1 ≤ b - a := by
      have ht : a + 1 ≤ b := by dsimp [a, b]; exact_mod_cast (show F.card + 1 ≤ G.card by omega)
      linarith
    have h₁ : 1 / a ≤ 1 := by
      simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) ha₁)
    have h₂ : 1 / ((k : ℝ) + 1) ≤ 1 / b := one_div_le_one_div_of_le hb hbk
    rw [edge_formula hF hFG.le, hsqrt]
    change Real.sqrt (1 / ((k : ℝ) * (k + 1))) ≤ Real.sqrt (1/a - 1/b) ∧
      Real.sqrt (1/a - 1/b) ≤ Real.sqrt ((k : ℝ)/(k+1))
    constructor
    · apply Real.sqrt_le_sqrt
      have hmul : a * b ≤ (k : ℝ) * (k + 1) := mul_le_mul hak hbk hb.le hk₀.le
      calc
        _ ≤ 1 / (a * b) := one_div_le_one_div_of_le (mul_pos ha hb) hmul
        _ ≤ (b - a) / (a * b) := div_le_div_of_nonneg_right hgap (by positivity)
        _ = _ := by field_simp [ha.ne', hb.ne'] <;> ring
    · apply Real.sqrt_le_sqrt
      have he : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / (k + 1) := by field_simp <;> ring
      linarith
  · let G : Finset (Fin (k + 1)) := univ
    have hg : G.card = k + 1 := by simp [G]
    have hF : ({0} : Finset (Fin (k + 1))).Nonempty := singleton_nonempty _
    have hFG : ({0} : Finset (Fin (k + 1))) ⊂ G := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp [G], ?_⟩
      intro he
      have hec := congrArg Finset.card he
      simp [hg] at hec
      omega
    refine ⟨{0}, G, hF, hFG, ?_⟩
    rw [edge_formula hF hFG.le, card_singleton, hg]
    congr 1
    push_cast
    field_simp <;> ring
  · let G : Finset (Fin (k + 1)) := univ
    let F := G.erase 0
    have hg : G.card = k + 1 := by simp [G]
    have hf : F.card = k := by simp [F, card_erase_of_mem (show 0 ∈ G by simp [G]), hg]
    have hF : F.Nonempty := card_pos.mp (hf.symm ▸ (show 0 < k by omega))
    have hFG : F ⊂ G := erase_ssubset (by simp [G])
    refine ⟨F, G, hF, hFG, ?_⟩
    rw [edge_formula hF hFG.le, hf, hg, hsqrt]
    congr 1
    push_cast
    field_simp [hk₀.ne', hk₁.ne']
    ring
