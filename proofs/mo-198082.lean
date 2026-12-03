import OMAStatements.S_mo_198082

namespace OMA.X_mo_198082

theorem sub_sum {X : Type} [DecidableEq X] (f : Finset X → ℝ)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (S : Finset X) (O : Finset X) :
    f (O ∪ S) - f S ≤ ∑ o ∈ O, (f (insert o S) - f S) := by
  induction O using Finset.induction_on with
  | empty => simp
  | insert a O ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hb : a ∈ O ∪ S
    · have : insert a O ∪ S = O ∪ S := by
        rw [Finset.insert_union]; exact Finset.insert_eq_of_mem hb
      rw [this]
      by_cases haS : a ∈ S
      · rw [Finset.insert_eq_of_mem haS]; linarith
      · exfalso
        rcases Finset.mem_union.1 hb with h | h
        · exact ha h
        · exact haS h
    · have h1 := dr S (O ∪ S) Finset.subset_union_right a hb
      rw [Finset.insert_union]
      linarith

theorem gain {X : Type} [DecidableEq X] (f : Finset X → ℝ) (mf : Monotone f)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (S T : Finset X) (O : Finset X) (k : ℕ) (hc : O.card ≤ k)
    (best : ∀ x, f (insert x S) - f S ≤ f T - f S) (hST : f S ≤ f T) :
    f O - f S ≤ k * (f T - f S) := by
  have h1 : f O ≤ f (O ∪ S) := mf Finset.subset_union_left
  have h2 := sub_sum f dr S O
  have h3 : ∑ o ∈ O, (f (insert o S) - f S) ≤ ∑ o ∈ O, (f T - f S) :=
    Finset.sum_le_sum (fun o _ => best o)
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : (O.card : ℝ) * (f T - f S) ≤ k * (f T - f S) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  linarith

end OMA.X_mo_198082

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hq0 : 0 ≤ 1 - 1 / (k:ℝ) := by
    rw [sub_nonneg, div_le_one hkpos]; exact_mod_cast hk
  have hstep : ∀ i, f O - f (S (i+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S i)) := by
    intro i
    have hmono : f (S i) ≤ f (S (i+1)) := by
      rw [step i]; exact mf (Finset.subset_insert _ _)
    have hg := OMA.X_mo_198082.gain f mf dr (S i) (S (i+1)) O k hc (best i) hmono
    have : (f O - f (S i)) / k ≤ f (S (i+1)) - f (S i) := by
      rw [div_le_iff₀ hkpos]; linarith
    have e : (1 - 1/(k:ℝ)) * (f O - f (S i)) = (f O - f (S i)) - (f O - f (S i)) / k := by ring
    rw [e]; linarith
  have hall : ∀ i, f O - f (S i) ≤ (1 - 1/(k : ℝ))^i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc f O - f (S (i+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S i)) := hstep i
        _ ≤ (1 - 1/(k:ℝ)) * ((1 - 1/(k : ℝ))^i * (f O - f (S 0))) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = (1 - 1/(k : ℝ))^(i+1) * (f O - f (S 0)) := by ring
  refine ⟨hall, fun h0 => ?_⟩
  have := hall k
  rw [h0] at this
  nlinarith
