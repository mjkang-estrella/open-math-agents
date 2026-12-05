import OMAStatements.S_arxiv_2507_15096

open Finset Polynomial

namespace OMA.X_arxiv_2507_15096

lemma range_cast (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (k : ℕ) :
    (∑ i ∈ range p, (i : K)^k) =
      (ZMod.castHom (dvd_refl p) K) (∑ i : ZMod p, i^k) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p) _ _
  intro i
  change (i.val : K)^k = (ZMod.castHom (dvd_refl p) K) ((ZMod.finEquiv p i)^k)
  rw [map_pow]
  have hi : ZMod.finEquiv p i = (i.val : ZMod p) := by
    apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt i.isLt]
    cases p with
    | zero => exact Fin.elim0 i
    | succ q => rfl
  rw [hi, map_natCast]

end OMA.X_arxiv_2507_15096

open OMA.X_arxiv_2507_15096 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15096.main := by
  intro p _ K _ _ x y
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let d := p-1
  have pd : d+1 = p := by dsimp [d]; omega
  let f (j : ℕ) : K[X] := C y * X + C (x+(j:K)*y)
  let P := ∏ j ∈ range d, f j
  have df (j : ℕ) : (f j).natDegree ≤ 1 := by
    dsimp [f]
    rw [natDegree_add_C]
    simpa only [pow_one] using natDegree_C_mul_X_pow_le y 1
  have deg : P.natDegree < d+1 := by
    have h := (natDegree_prod_le (range d) f).trans
      (sum_le_sum (fun j (_ : j ∈ range d) => df j))
    simpa [P, Nat.lt_succ_iff] using h
  have lead : P.coeff d = y^d := by
    simpa [P, f, coeff_add, coeff_C_mul_X] using
      (coeff_prod_of_natDegree_le (range d) f 1 (fun j _ => df j))
  have topSum : (∑ i ∈ range p, (i:K)^d) = -1 := by
    rw [range_cast]
    have h (i : ZMod p) : i^d = if i=0 then 0 else 1 := by
      split_ifs with hi
      · simp [hi, show d ≠ 0 by dsimp [d]; omega]
      · exact ZMod.pow_card_sub_one_eq_one hi
    simp_rw [h]
    simp only [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, zero_add, nsmul_eq_mul, mul_one]
    rw [show (univ.filter (fun i : ZMod p => ¬i=0)) = univ.erase 0 by ext; simp [ne_comm]]
    simp [ZMod.card, Nat.cast_sub (show 1 ≤ p by omega)]
  calc
    _ = ∑ i ∈ range p, P.eval (i:K) := by
      apply sum_congr rfl
      intro i _
      simp only [P, eval_prod, f, eval_add, eval_mul, eval_C, eval_X]
      apply prod_congr rfl
      intro j _
      ring
    _ = ∑ k ∈ range (d+1), P.coeff k * ∑ i ∈ range p, (i:K)^k := by
      simp_rw [eval_eq_sum_range' deg]
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      rw [sum_range_succ, topSum, lead, sum_eq_zero]
      · ring
      · intro k hk
        rw [range_cast, FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by simpa [ZMod.card] using mem_range.mp hk)]
        simp
