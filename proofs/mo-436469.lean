import OMAStatements.S_mo_436469

/-! ## A dense set defeats the proposed lower bound at arbitrarily large heights -/

namespace OMA.S_mo_436469

open Set

private def height (b c : ℤ) : ℕ := max b.natAbs c.natAbs

private def linearApprox (bound : ℕ → ℝ) (H : ℕ) : Set ℝ :=
  ⋃ b : ℤ, ⋃ c : ℤ, ⋃ _ : c ≠ 0, ⋃ _ : H < height b c,
    {x : ℝ | 0 < |(b : ℝ) + (c : ℝ) * x| ∧ |(b : ℝ) + (c : ℝ) * x| < bound (height b c)}

private theorem linearApprox_open (bound : ℕ → ℝ) (H : ℕ) :
    IsOpen (linearApprox bound H) := by
  unfold linearApprox
  refine isOpen_iUnion fun b => isOpen_iUnion fun c => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => ?_
  change IsOpen ({x : ℝ | 0 < |(b : ℝ) + (c : ℝ) * x|} ∩
    {x : ℝ | |(b : ℝ) + (c : ℝ) * x| < bound (height b c)})
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt (by fun_prop) continuous_const)

private theorem linearApprox_dense (bound : ℕ → ℝ) (hbound : ∀ h, 0 < bound h) (H : ℕ) :
    Dense (linearApprox bound H) := by
  rw [dense_iff_inter_open]
  intro U hU hU'
  have hdense : Dense (range fun r : ℚ => (r : ℝ)) := Rat.denseRange_cast
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hdense.exists_mem_open hU hU' 
  let d : ℕ := H + 1
  let b : ℤ := -(d : ℤ) * r.num
  let c : ℤ := (d : ℤ) * (r.den : ℤ)
  have hd : 0 < d := Nat.succ_pos _
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hheight : H < height b c := by
    apply lt_of_lt_of_le (show H < d by omega)
    apply le_trans ?_ (le_max_right _ _)
    change d ≤ ((d : ℤ) * (r.den : ℤ)).natAbs
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ r.den_pos
  have hroot : (b : ℝ) + (c : ℝ) * (r : ℝ) = 0 := by
    simp only [b, c, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Rat.cast_def]
    have hn : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    field_simp
    ring
  let V : Set ℝ := {x | |(b : ℝ) + (c : ℝ) * x| < bound (height b c)}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hrV : (r : ℝ) ∈ V := by simpa [V, hroot] using hbound (height b c)
  obtain ⟨x, ⟨hxU, hxV⟩, hx⟩ := (dense_compl_singleton (r : ℝ)).inter_open_nonempty
    (U ∩ V) (hU.inter hV) ⟨r, hr, hrV⟩
  have hne : (b : ℝ) + (c : ℝ) * x ≠ 0 := by
    intro h
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have heq : (c : ℝ) * (x - (r : ℝ)) = 0 := by linarith [mul_sub (c : ℝ) x (r : ℝ)]
    exact hx (mem_singleton_iff.mpr (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hc')))
  refine ⟨x, hxU, ?_⟩
  simpa only [linearApprox, mem_iUnion, exists_prop, mem_ofPred_eq] using
    (show ∃ b c : ℤ, c ≠ 0 ∧ H < height b c ∧
      0 < |(b : ℝ) + (c : ℝ) * x| ∧ |(b : ℝ) + (c : ℝ) * x| < bound (height b c) from
      ⟨b, c, hc, hheight, abs_pos.mpr hne, hxV⟩)

private theorem choose_real (bound : ℕ → ℝ) (hbound : ∀ h, 0 < bound h) :
    ∃ x : ℝ, x ∈ Ioo (1 : ℝ) 2 ∧ Transcendental ℤ x ∧
      ∀ H : ℕ, ∃ b c : ℤ, c ≠ 0 ∧ H < height b c ∧
        0 < |(b : ℝ) + (c : ℝ) * x| ∧ |(b : ℝ) + (c : ℝ) * x| < bound (height b c) := by
  let A : Set ℝ := {x | IsAlgebraic ℤ x}
  have hA : A.Countable := Algebraic.countable ℤ ℝ
  have hd := Dense.inter_of_Gδ hA.isGδ_compl
    (IsGδ.iInter fun H => (linearApprox_open bound H).isGδ)
    (hA.dense_compl ℝ) (dense_iInter_of_isOpen (linearApprox_open bound)
      (linearApprox_dense bound hbound))
  obtain ⟨x, hx, htr, hm⟩ := hd.inter_open_nonempty (Ioo (1 : ℝ) 2) isOpen_Ioo
    (nonempty_Ioo.mpr (by norm_num))
  refine ⟨x, hx, htr, fun H => ?_⟩
  simpa only [linearApprox, mem_iUnion, exists_prop, mem_ofPred_eq] using (mem_iInter.1 hm H)

end OMA.S_mo_436469

/-! ## Applying the pigeonhole principle to the fractional parts of power sums -/

namespace OMA.S_mo_436469

open scoped BigOperators
open Polynomial Finset

private noncomputable def powerSum (x : ℝ) {k Q : ℕ} (v : Fin k → Fin (Q + 1)) : ℝ :=
  ∑ i, (v i).val * x ^ (i.val + 1)

private theorem powerSum_nonneg {x : ℝ} (hx : 0 ≤ x) {k Q : ℕ} (v : Fin k → Fin (Q + 1)) :
    0 ≤ powerSum x v :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

private theorem powerSum_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) {k Q : ℕ}
    (v : Fin k → Fin (Q + 1)) : powerSum x v ≤ (k : ℝ) * 2 ^ k * Q := by
  calc
    powerSum x v ≤ ∑ _i : Fin k, (Q : ℝ) * 2 ^ k := by
      apply sum_le_sum
      intro i _
      gcongr
      · exact_mod_cast Nat.le_of_lt_succ (v i).isLt
      · exact (pow_le_pow_left₀ hx hx' _).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt i.isLt))
    _ = _ := by simp [sum_const, nsmul_eq_mul]; ring

private noncomputable def bin (T : ℕ) (hT : 0 < T) (x : ℝ) : Fin T :=
  ⟨⌊(T : ℝ) * Int.fract x⌋₊,
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).2
      (by
        have ht : (0 : ℝ) < T := by exact_mod_cast hT
        simpa using (mul_lt_mul_of_pos_left (Int.fract_lt_one x) ht))⟩

private theorem same_bin {T : ℕ} (hT : 0 < T) {x y : ℝ}
    (he : bin T hT x = bin T hT y) :
    |Int.fract x - Int.fract y| < 1 / (T : ℝ) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have h := congrArg Fin.val he
  change ⌊(T : ℝ) * Int.fract x⌋₊ = ⌊(T : ℝ) * Int.fract y⌋₊ at h
  have hlx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg T) (Int.fract_nonneg x))
  have hly := Nat.floor_le (mul_nonneg (Nat.cast_nonneg T) (Int.fract_nonneg y))
  have hux := Nat.lt_floor_add_one ((T : ℝ) * Int.fract x)
  have huy := Nat.lt_floor_add_one ((T : ℝ) * Int.fract y)
  rw [h] at hlx hux
  rw [lt_div_iff₀ ht, mul_comm, ← abs_of_pos ht, ← abs_mul, mul_sub, abs_lt]
  constructor <;> linarith

private theorem floor_nonneg_le {s M : ℝ} (hs : 0 ≤ s) (hM : s ≤ M) :
    0 ≤ (⌊s⌋ : ℝ) ∧ (⌊s⌋ : ℝ) ≤ M := by
  exact ⟨(by exact_mod_cast (Int.floor_nonneg.mpr hs)), (Int.floor_le s).trans hM⟩

private theorem natAbs_sub_le {z w : ℤ} {M : ℕ}
    (hz₀ : 0 ≤ (z : ℝ)) (hw₀ : 0 ≤ (w : ℝ)) (hz₁ : (z : ℝ) ≤ M) (hw₁ : (w : ℝ) ≤ M) :
    (z - w).natAbs ≤ M := by
  have h : ((z - w).natAbs : ℝ) ≤ M := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_le]
    constructor <;> linarith
  exact_mod_cast h

private theorem approximate_polynomial {x : ℝ} (hx₀ : 0 ≤ x) (hx₂ : x ≤ 2)
    {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧
      |p.eval₂ (Int.castRingHom ℝ) x| < 1 / ((Q ^ k : ℕ) : ℝ) ∧
      ∀ l, (p.coeff l).natAbs ≤ k * 2 ^ k * Q := by
  classical
  have hT : 0 < Q ^ k := pow_pos hQ _
  let f (v : Fin k → Fin (Q + 1)) := bin (Q ^ k) hT (powerSum x v)
  have hc : Fintype.card (Fin (Q ^ k)) < Fintype.card (Fin k → Fin (Q + 1)) := by
    simp only [Fintype.card_fin, Fintype.card_fun]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self Q) (Nat.ne_of_gt hk)
  obtain ⟨v, w, hd, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let zv := ⌊powerSum x v⌋
  let zw := ⌊powerSum x w⌋
  let coeffs : Fin (k + 1) → ℤ :=
    Fin.cases (zw - zv) (fun i => ((v i).val : ℤ) - ((w i).val : ℤ))
  let p := ofFn (k + 1) coeffs
  have hp : p ≠ 0 := by
    intro h
    have hcoef := (injective_ofFn (R := ℤ) (k + 1)) (h.trans (ofFn_zero _).symm)
    apply hd
    funext i
    apply Fin.ext
    have hdiff := congrFun hcoef i.succ
    change ((v i).val : ℤ) - ((w i).val : ℤ) = 0 at hdiff
    exact_mod_cast sub_eq_zero.mp hdiff
  have hpdeg : p.natDegree ≤ k := Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)
  have heval : p.eval₂ (Int.castRingHom ℝ) x =
      Int.fract (powerSum x v) - Int.fract (powerSum x w) := by
    dsimp [p]
    rw [ofFn_eq_sum_monomial, eval₂_finsetSum, Fin.sum_univ_succ]
    simp only [eval₂_monomial, Int.coe_castRingHom, coeffs, Fin.cases_zero, Fin.cases_succ,
      Int.cast_sub, Int.cast_natCast, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    simp only [sub_mul, sum_sub_distrib, Int.fract, powerSum, zv, zw]
    ring
  refine ⟨p, hp, hpdeg, ?_, ?_⟩
  · rw [heval]
    exact same_bin hT he
  · intro l
    by_cases hl : l < k + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hl]
      let i : Fin (k + 1) := ⟨l, hl⟩
      change (coeffs i).natAbs ≤ _
      refine Fin.cases ?_ (fun j => ?_) i
      · change (zw - zv).natAbs ≤ _
        have hw := floor_nonneg_le (powerSum_nonneg hx₀ w) (powerSum_le hx₀ hx₂ w)
        have hv := floor_nonneg_le (powerSum_nonneg hx₀ v) (powerSum_le hx₀ hx₂ v)
        exact natAbs_sub_le hw.1 hv.1 (by simpa using hw.2) (by simpa using hv.2)
      · change (((v j).val : ℤ) - ((w j).val : ℤ)).natAbs ≤ _
        have h1 : (v j).val ≤ Q := Nat.le_of_lt_succ (v j).isLt
        have h2 : (w j).val ≤ Q := Nat.le_of_lt_succ (w j).isLt
        exact (natAbs_sub_le (by positivity) (by positivity) (by exact_mod_cast h1)
          (by exact_mod_cast h2)).trans (Nat.le_mul_of_pos_left _ (mul_pos hk (by positivity)))
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
      exact Nat.zero_le _

end OMA.S_mo_436469

/-! ## Obtaining the exact degree and the uniform constants -/

namespace OMA.S_mo_436469

open scoped BigOperators
open Polynomial Set

private theorem exact_degree_polynomial {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2)
    (htr : Transcendental ℤ x) {k n : ℕ} (hk : 1 < k) (hn : 0 < n) :
    ∃ P : Polynomial ℤ, P.natDegree = k ∧
      0 < ‖P.eval₂ (Int.castRingHom ℂ) (x : ℂ)‖ ∧
      ‖P.eval₂ (Int.castRingHom ℂ) (x : ℂ)‖ ≤
        (2 * ‖(x : ℂ)‖) ^ (n * k) / (n : ℝ) ^ (k * n) ∧
      ∀ l ≤ k, (P.coeff l).natAbs ≤ 4 ^ (n * k) * n ^ n := by
  have hx₀ : 0 ≤ x := by have := hx.1; linarith
  have hQ : 0 < n ^ n := pow_pos hn _
  obtain ⟨p, hp, hd, hv, hcoeff⟩ :=
    approximate_polynomial hx₀ hx.2.le (lt_trans Nat.zero_lt_one hk) hQ
  let d := k - p.natDegree
  let P := p * X ^ d
  have hP : P ≠ 0 := mul_ne_zero hp (pow_ne_zero _ X_ne_zero)
  have hdeg : P.natDegree = k := by
    rw [show P = p * X ^ d from rfl, natDegree_mul_X_pow _ hp]
    dsimp [d]
    omega
  have hcast :
      ((P.eval₂ (Int.castRingHom ℝ) x : ℝ) : ℂ) = P.eval₂ (Int.castRingHom ℂ) (x : ℂ) := by
    simpa only [RingHom.eq_intCast' (Complex.ofRealHom.comp (Int.castRingHom ℝ)),
      Complex.ofRealHom_eq_coe] using
      hom_eval₂ P (Int.castRingHom ℝ) Complex.ofRealHom x
  have hnorm : ‖P.eval₂ (Int.castRingHom ℂ) (x : ℂ)‖ =
      |P.eval₂ (Int.castRingHom ℝ) x| := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨P, hdeg, ?_, ?_, ?_⟩
  · rw [hnorm, abs_pos]
    intro he
    have ha : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.eq_intCast' _
    exact hP ((transcendental_iff.mp htr) P (by rwa [Polynomial.aeval_def, ha]))
  · have hle : k ≤ n * k := by
      simpa using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hn)
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) ^ (k * n) := pow_pos hnreal _
    have hxk : x ^ d ≤ (2 : ℝ) ^ k :=
      (pow_le_pow_left₀ hx₀ hx.2.le d).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
    have hpower : (2 : ℝ) ^ k ≤ (2 * x) ^ (n * k) :=
      (pow_le_pow_right₀ (by norm_num) hle).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [hx.1]) _)
    rw [hnorm, show P = p * X ^ d from rfl, eval₂_mul, eval₂_pow, eval₂_X,
      abs_mul, abs_of_nonneg (pow_nonneg hx₀ _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx₀]
    have hv' : |p.eval₂ (Int.castRingHom ℝ) x| ≤ 1 / (n : ℝ) ^ (k * n) := by
      simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm n k] using hv.le
    calc
      |p.eval₂ (Int.castRingHom ℝ) x| * x ^ d ≤
          (1 / (n : ℝ) ^ (k * n)) * (2 : ℝ) ^ k :=
        mul_le_mul hv' hxk (pow_nonneg hx₀ _) (by positivity)
      _ = (2 : ℝ) ^ k / (n : ℝ) ^ (k * n) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hpower hpos.le
  · have hle : k ≤ n * k := by
      simpa using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hn)
    have hk2 : k * 2 ^ k ≤ 4 ^ (n * k) := by
      calc
        k * 2 ^ k ≤ (2 ^ k) * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := k)).le
        _ = 4 ^ k := by rw [← mul_pow]; rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hle
    intro l _
    rw [show P = p * X ^ d from rfl, coeff_mul_X_pow']
    split
    · exact (hcoeff _).trans (Nat.mul_le_mul_right _ hk2)
    · simp

end OMA.S_mo_436469

open OMA.S_mo_436469

theorem OMA.solution : type_of% @OMA.S_mo_436469.main := by
  intro bound hbound
  obtain ⟨x, hx, htr, hsmall⟩ := choose_real bound hbound
  refine ⟨(x : ℂ), fun k hk n hn => exact_degree_polynomial hx htr hk hn, ?_⟩
  intro H
  obtain ⟨b, c, hc, hH, hpos, hlt⟩ := hsmall H
  have hcast : (((b : ℝ) + (c : ℝ) * x : ℝ) : ℂ) = (b : ℂ) + (c : ℂ) * (x : ℂ) := by
    push_cast
    rfl
  refine ⟨b, c, hc, hH, ?_, ?_⟩ <;>
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs] <;> assumption
