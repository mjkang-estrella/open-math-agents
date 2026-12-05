import OMAStatements.S_arxiv_2305_18058

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  let N := 2*g+1
  let C (i : ℕ) : ℤ := N.choose i
  let W (i : ℕ) : ℤ := ((g:ℤ)+1-i) * ((g:ℤ)-i) * C i
  let S : ℕ := ∑ t ∈ range g, (g+1-t).choose 2 * N.choose t
  have hsym (i : ℕ) (hi : i ≤ N) : W (N-i) = W i := by
    simp only [W,C,Nat.choose_symm hi, Nat.cast_sub hi]
    dsimp only [N]
    push_cast
    ring
  have hs : (∑ i ∈ range (g+1), W i) = 2*(S : ℤ) := by
    rw [sum_range_succ, show W g = 0 by simp [W], add_zero]
    unfold S
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i < g := mem_range.mp hi
    have hA : 2*(g+1-i).choose 2 = (g+1-i)*(g-i) := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' ((Nat.even_mul_pred_self (g+1-i)).two_dvd)]
      rw [show g+1-i-1 = g-i by omega]
    have hA' : 2*((g+1-i).choose 2 : ℤ) = ((g:ℤ)+1-i)*((g:ℤ)-i) := by
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hA
      push_cast [Nat.le_of_lt hi', (by omega : i ≤ g+1)] at hcast
      exact hcast
    rw [← mul_assoc, hA']
  have hs' : (∑ i ∈ range (N+1), W i) = 4*(S : ℤ) := by
    have hn : N+1=(g+1)+(g+1) := by dsimp [N]; omega
    rw [hn, sum_range_add]
    have he : (∑ i ∈ range (g+1), W (g+1+i)) = ∑ i ∈ range (g+1), W i := by
      conv_lhs => rw [← sum_flip]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ g := Nat.le_of_lt_succ (mem_range.mp hi)
      have heq : g+1+(g-i) = N - i := by dsimp [N]; omega
      rw [heq]
      exact hsym _ (by dsimp [N]; omega)
    rw [he, hs]
    ring
  have hN : 2 ≤ N := by dsimp [N]; omega
  have h₂ (i : ℕ) : ((i+2 : ℕ) : ℤ) * ((i+1 : ℕ) : ℤ) * C (i+2) =
      ((N:ℤ)*((N:ℤ)-1)) * ((N-2).choose i : ℤ) := by
    have hn₁ : N-1+1=N := by omega
    have hn₂ : N-2+1=N-1 := by omega
    have ha := Nat.add_one_mul_choose_eq (N-1) (i+1)
    have hb := Nat.add_one_mul_choose_eq (N-2) i
    rw [hn₁] at ha
    rw [hn₂] at hb
    have ha' : (N:ℤ)*((N-1).choose (i+1) : ℤ) =
        C (i+2) * ((i+2 : ℕ) : ℤ) := by
      unfold C
      exact_mod_cast ha
    have hb' : ((N:ℤ)-1)*((N-2).choose i : ℤ) =
        ((N-1).choose (i+1) : ℤ) * ((i+1 : ℕ) : ℤ) := by
      have h := congrArg (fun n : ℕ => (n : ℤ)) hb
      push_cast [show 1 ≤ N by omega] at h
      exact h
    linear_combination -((i+1 : ℕ) : ℤ)*ha' - (N:ℤ)*hb'
  have hmoment : (∑ i ∈ range (N+1), (i:ℤ)*((i:ℤ)-1)*C i) =
      ((N:ℤ)*((N:ℤ)-1))*2^(N-2) := by
    have hn : N+1=(N-2+1)+1+1 := by omega
    rw [hn, sum_range_succ', sum_range_succ']
    norm_num only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
    calc
      _ = ∑ i ∈ range (N-2+1), ((N:ℤ)*((N:ℤ)-1))*((N-2).choose i : ℤ) := by
        apply sum_congr rfl
        intro i _
        convert h₂ i using 1 <;> push_cast <;> ring
      _ = _ := by
        rw [← mul_sum]
        congr 1
        exact_mod_cast Nat.sum_range_choose (N-2)
  have hzero : (∑ i ∈ range (N+1), C i) = 2^N := by
    unfold C
    exact_mod_cast Nat.sum_range_choose N
  have hone : (∑ i ∈ range (N+1), (i:ℤ)*C i) = (N:ℤ)*2^(N-1) := by
    unfold C
    exact_mod_cast Nat.sum_range_mul_choose N
  have hexpand (i : ℕ) : W i =
      ((g:ℤ)*((g:ℤ)+1))*C i - (2*(g:ℤ))*((i:ℤ)*C i) + (i:ℤ)*((i:ℤ)-1)*C i := by
    dsimp only [W]
    ring
  simp_rw [hexpand] at hs'
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hzero, hone, hmoment] at hs'
  have e₀ : N = 2*(g-1)+3 := by dsimp [N]; omega
  have e₁ : N-1 = 2*(g-1)+2 := by omega
  have e₂ : N-2 = 2*(g-1)+1 := by omega
  have hp : (2 : ℤ)^(2*(g-1)) = 4^(g-1) := by rw [pow_mul]; norm_num
  rw [e₁,e₂,e₀] at hs'
  simp only [pow_add, hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs'
  have hg' : ((g-1 : ℕ) : ℤ) = (g:ℤ)-1 := Nat.cast_sub hg
  rw [hg'] at hs'
  have hs'' : (S:ℤ) = (g:ℤ)*4^(g-1) := by
    have hh : 4*(S:ℤ) = 4*((g:ℤ)*4^(g-1)) := by linear_combination -hs'
    omega
  exact_mod_cast hs''
