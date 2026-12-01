import OMAStatements.S_mo_472150

namespace OMA.X_mo_472150

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

noncomputable def J (k : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else OMA.S_mo_472150.jordan k n, by simp⟩

noncomputable def G (k : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else (n : ℚ) ^ k, by simp⟩

theorem J_apply (k n : ℕ) (hn : n ≠ 0) : J k n = OMA.S_mo_472150.jordan k n := by
  simp [J, hn]

theorem G_apply (k n : ℕ) (hn : n ≠ 0) : G k n = (n : ℚ) ^ k := by
  simp [G, hn]

theorem J_mult (k : ℕ) : (J k).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [J, OMA.S_mo_472150.jordan], fun {m n} hm hn hmn => ?_⟩
  rw [J_apply _ _ (mul_ne_zero hm hn), J_apply _ _ hm, J_apply _ _ hn]
  simp only [OMA.S_mo_472150.jordan]
  rw [Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors]
  push_cast
  ring

theorem G_mult (k : ℕ) : (G k).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [G], fun {m n} hm hn _ => ?_⟩
  rw [G_apply _ _ (mul_ne_zero hm hn), G_apply _ _ hm, G_apply _ _ hn]
  push_cast
  ring

theorem J_pp (k p i : ℕ) (hp : p.Prime) :
    J k (p ^ (i + 1)) = (p : ℚ) ^ (k * (i + 1)) - (p : ℚ) ^ (k * i) := by
  rw [J_apply _ _ (pow_ne_zero _ hp.ne_zero)]
  simp only [OMA.S_mo_472150.jordan]
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp, Finset.prod_singleton]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  field_simp
  ring

theorem sum_pp (k p : ℕ) (hp : p.Prime) (e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), J k (p ^ i) = (p : ℚ) ^ (k * e) := by
  induction e with
  | zero => simp [J, OMA.S_mo_472150.jordan]
  | succ e ih => rw [Finset.sum_range_succ, ih, J_pp k p e hp]; ring

theorem key (k : ℕ) : J k * (ζ : ArithmeticFunction ℚ) = G k := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ ((J_mult k).mul isMultiplicative_zeta.natCast)
    _ (G_mult k)]
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_pp k p hp,
    G_apply _ _ (pow_ne_zero _ hp.ne_zero)]
  push_cast
  ring

end OMA.X_mo_472150

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  have h := congrArg (fun f : ArithmeticFunction ℚ => f n) (OMA.X_mo_472150.key k)
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [OMA.X_mo_472150.G_apply _ _ hn.ne'] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [OMA.X_mo_472150.J_apply _ _ (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
