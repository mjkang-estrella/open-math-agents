import OMAStatements.S_mo_50831

open OMA.S_mo_50831

private def good (n : ℕ) := 2 ∉ Nat.digits 3 n

private lemma split_good (n : ℕ) : good n ↔ n%3 ≤ 1 ∧ good (n/3) := by
  by_cases hz : n=0
  · simp [hz,good]
  · unfold good
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz)]
    simp only [List.mem_cons, not_or]
    apply and_congr_left
    intro _
    omega

private lemma prog (n : ℕ) : ∀ a b, a ≤ n → good a → good b → good n → a+n=2*b → a=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hle ha hb hn he
    by_cases hz : n=0
    · omega
    obtain ⟨ha₀,ha'⟩ := (split_good _).mp ha
    obtain ⟨hb₀,hb'⟩ := (split_good _).mp hb
    obtain ⟨hn₀,hn'⟩ := (split_good _).mp hn
    have hrem : a%3=n%3 ∧ a/3+n/3=2*(b/3) := by omega
    have := ih (n/3) (by omega) (a/3) (b/3) (by omega) ha' hb' hn' hrem.2
    omega

private lemma cover (n : ℕ) : ∃ a b, a≤n ∧ b≤n ∧ good a ∧ good b ∧ a+n=2*b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n; exact ⟨0,0,le_rfl,le_rfl,by simp [good],by simp [good],rfl⟩
    obtain ⟨a,b,ha,hb,ga,gb,he⟩ := ih (n/3) (by omega)
    let i := if n%3=1 then 1 else 0
    let j := if n%3=0 then 0 else 1
    have hij : i≤1 ∧ j≤1 ∧ i+n%3=2*j ∧ i≤n%3 ∧ j≤n%3 := by dsimp [i,j]; split_ifs <;> omega
    refine ⟨3*a+i,3*b+j,by omega,by omega,(split_good _).mpr ⟨by omega,?_⟩,
      (split_good _).mpr ⟨by omega,?_⟩,by omega⟩
    · rwa [show (3*a+i)/3=a by omega]
    · rwa [show (3*b+j)/3=b by omega]

theorem OMA.solution : type_of% @OMA.S_mo_50831.main := by
  classical
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have mem (k : ℕ) : k ∈ greedyList n ↔ 1 ≤ k ∧ k ≤ n ∧ good (k-1) := by
      rw [ih, List.mem_filter]
      simp only [List.mem_range'_1,cantor,decide_eq_true_eq,good]
      constructor
      · rintro ⟨⟨h,h'⟩,hg⟩
        exact ⟨h,by omega,hg⟩
      · rintro ⟨h,h',hg⟩
        exact ⟨⟨h,by omega⟩,hg⟩
    have obs : (∃ a ∈ greedyList n, ∃ b ∈ greedyList n, a+(n+1)=2*b) ↔ ¬ good n := by
      constructor
      · rintro ⟨a,ha,b,hb,he⟩ hn
        obtain ⟨ha1,han,ga⟩ := (mem _).mp ha
        obtain ⟨hb1,hbn,gb⟩ := (mem _).mp hb
        have := prog n (a-1) (b-1) (by omega) ga gb hn (by omega)
        omega
      · intro hn
        obtain ⟨a,b,ha,hb,ga,gb,he⟩ := cover n
        have han : a<n := lt_of_le_of_ne ha (by rintro rfl; contradiction)
        have hbn : b<n := lt_of_le_of_ne hb (by rintro rfl; contradiction)
        exact ⟨a+1,(mem _).mpr ⟨by omega,by omega,by simpa using ga⟩,
          b+1,(mem _).mpr ⟨by omega,by omega,by simpa using gb⟩,by omega⟩
    rw [greedyList,if_congr obs rfl rfl,List.range'_concat,List.filter_append,ih]
    have hcast : cantor (n+1) = decide (good n) := by
      unfold cantor good
      by_cases h : 2 ∈ Nat.digits 3 n <;> simp [h]
    rw [Nat.one_mul,Nat.add_comm 1 n]
    by_cases hg : good n <;> simp [hg,hcast,List.filter_cons]
