import OMAStatements.S_arxiv_2207_03685

open OMA.S_arxiv_2207_03685 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  classical
  intro r hr μ hμ h
  letI : NeZero r := ⟨by omega⟩
  let i₀ : Fin r := ⟨0,by omega⟩
  choose a ha using fun i => h i i₀
  let c : ℤ := ∑ i, a i
  have he (i : Fin r) : μ i = μ i₀ + (a i : ℚ) := by linarith [ha i]
  have hc : (r : ℚ)*μ i₀ + (c : ℚ) = 0 := by
    calc
      _ = ∑ i : Fin r, (μ i₀ + (a i : ℚ)) := by simp [sum_add_distrib,c,nsmul_eq_mul]
      _ = ∑ i, μ i := sum_congr rfl fun i _ => (he i).symm
      _ = 0 := hμ
  have hrμ (i : Fin r) : (r : ℚ)*μ i = (r : ℚ)*a i - c := by
    rw [he]
    linear_combination hc
  let e : Fin r ≃ ZMod r := (ZMod.finEquiv r).toEquiv
  have he' (i : Fin r) : (i.val : ZMod r) = e i := by
    cases r with
    | zero => omega
    | succ r =>
      apply Fin.ext
      change i.val % (r+1) = i.val
      exact Nat.mod_eq_of_lt i.isLt
  let shift : ZMod r ≃ ZMod r :=
    { toFun := fun x => x + (c : ZMod r)
      invFun := fun x => x - (c : ZMod r)
      left_inv := fun x => add_sub_cancel_right x _
      right_inv := fun x => sub_add_cancel x _ }
  let w := (e.trans shift).trans e.symm
  have hw (i : Fin r) : e (w.symm i) = e i - (c : ZMod r) := by
    simp [w,shift]
  have hd (i : Fin r) : (r : ℤ) ∣ (r : ℤ)*a i - c + (i.val : ℤ) - ((w.symm i).val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
    push_cast
    simp [he',hw]
    ring
  choose v hv using hd
  have hv' (i : Fin r) :
      (r : ℚ)*μ i - weylVector r i + weylVector r (w.symm i) = r*v i := by
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hv i)
    push_cast at h
    rw [hrμ]
    unfold weylVector
    linarith
  refine ⟨w,v,?_,hv'⟩
  have hsum := congrArg (fun f : Fin r → ℚ => ∑ i, f i) (funext hv')
  have hperm : (∑ i : Fin r, weylVector r (w.symm i)) = ∑ i, weylVector r i :=
    Equiv.sum_comp w.symm _
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hμ,mul_zero,zero_sub,hperm,
    neg_add_cancel,← Int.cast_sum] at hsum
  exact_mod_cast (mul_eq_zero.mp hsum.symm).resolve_left (by exact_mod_cast (show r ≠ 0 by omega))
