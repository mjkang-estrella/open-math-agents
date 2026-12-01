import OMAStatements.S_mo_496439

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hlo he hdvd
  classical
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hM : (Ideal.span {(p : ℤ)}).IsMaximal := hP.isMaximal hne
  have : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank, hK] at hsum
  have hmem : q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨hq, hlo⟩
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun x : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
        x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, hmem⟩)
  have hf := Ideal.inertiaDeg_pos q ℤ
  have he4 : q.ramificationIdx ℤ ≤ 4 := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  have hp4 : p ≤ 4 := le_trans (Nat.le_of_dvd (by omega) hdvd) he4
  have hp2 := hp.two_le
  interval_cases p
  · left; rfl
  · right; rfl
  · exact absurd hp (by decide)
