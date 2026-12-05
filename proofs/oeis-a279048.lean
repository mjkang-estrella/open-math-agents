import OMAStatements.S_oeis_a279048

open Finset OMA.S_oeis_a279048

namespace OMA.X_oeis_a279048

private theorem binary_sum (k b : ℕ) (hb : b < 2^k) :
    ∃ A : Finset ℕ, (∀ i ∈ A, i < k) ∧ (∑ i ∈ A, 2^i) = b := by
  induction k generalizing b with
  | zero =>
    have h : b=0 := by simpa using hb
    exact ⟨∅,by simp,by simp [h]⟩
  | succ k ih =>
    by_cases h : b < 2^k
    · obtain ⟨A,hA,hs⟩ := ih b h
      exact ⟨A,fun i hi => (hA i hi).trans (Nat.lt_succ_self _),hs⟩
    · rw [pow_succ] at hb
      obtain ⟨A,hA,hs⟩ := ih (b-2^k) (by omega)
      have hk : k ∉ A := fun hh => (Nat.lt_irrefl k) (hA k hh)
      refine ⟨insert k A,?_ ,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · omega
        · exact (hA i hi).trans (Nat.lt_succ_self _)
      · rw [sum_insert hk,hs]
        omega

private theorem powers_inj : Function.Injective (fun i : ℕ => (2:ℕ)^i) :=
  (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective

end OMA.X_oeis_a279048

open OMA.X_oeis_a279048

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  intro n hn
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  refine ⟨m,?_⟩
  rw [← mul_assoc, ← pow_add]
  let k := m+e
  change Practical (2^k*m)
  intro b hb hbn
  have hm0 : 0 < m := hm.pos
  have hmb : m ≤ 2^k := (show m < 2^m from Nat.lt_two_pow_self).le.trans
    (pow_right_mono₀ (by decide : (1:ℕ) ≤ 2) (by dsimp [k]; omega))
  have hpow : 2^k < (2:ℕ)^(k+1) := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  have hq : b/m ≤ 2^k := Nat.div_le_of_le_mul (by simpa only [mul_comm m] using hbn)
  have hr : b%m < m := Nat.mod_lt _ hm0
  obtain ⟨A,hA,hsA⟩ := binary_sum (k+1) (b%m) ((hr.trans_le hmb).trans hpow)
  obtain ⟨B,hB,hsB⟩ := binary_sum (k+1) (b/m) (hq.trans_lt hpow)
  let f (i : ℕ) := (2:ℕ)^i
  let g (i : ℕ) := m*(2:ℕ)^i
  have hg : Function.Injective g := fun i j he =>
    powers_inj ((Nat.mul_left_cancel_iff hm0).mp he)
  have hdA : ∀ i ∈ A, f i ∣ 2^k*m := fun i hi => dvd_mul_of_dvd_left (pow_dvd_pow _ (by
    have := hA i hi
    omega)) _
  have hdB : ∀ i ∈ B, g i ∣ 2^k*m := by
    intro i hi
    have hp : (2:ℕ)^i ∣ 2^k := pow_dvd_pow _ (by have := hB i hi; omega)
    simpa [g,mul_comm] using (mul_dvd_mul_left m hp)
  have hAs : ∑ d ∈ A.image f,d = b%m := by
    rw [sum_image (fun _ _ _ _ h => powers_inj h)]
    exact hsA
  have hBs : ∑ d ∈ B.image g,d = m*(b/m) := by
    rw [sum_image (fun _ _ _ _ h => hg h)]
    simp_rw [g,← mul_sum, hsB]
  by_cases hm1 : m=1
  · refine ⟨B.image g,?_,?_⟩
    · intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact hdB i hi
    · simpa [hm1] using hBs
  · have hdisj : Disjoint (A.image f) (B.image g) := by
      apply disjoint_left.mpr
      intro d ha hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,he⟩ := mem_image.mp hb
      have hdiv : m ∣ f i := ⟨2^j,he.symm⟩
      have hcop : m.Coprime (f i) := hm.coprime_two_right.pow_right i
      exact hm1 (Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdiv)
    refine ⟨A.image f ∪ B.image g,?_,?_⟩
    · intro d hd
      rcases mem_union.mp hd with h | h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact hdA i hi
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact hdB i hi
    · rw [sum_union hdisj,hAs,hBs]
      exact Nat.mod_add_div b m
