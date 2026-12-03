import OMAStatements.S_mo_513303

namespace OMA.S_mo_513303.Inversion
noncomputable section
open Finset
open scoped Classical
variable {G P : Type} [Group G] [Fintype G]
local instance (h : G) : NeZero (orderOf h) := ⟨(orderOf_pos h).ne'⟩

private lemma project (h t : G) :
    (∑ ψ : AddChar (ZMod (orderOf h)) ℂ, ψ (-1) *
      (∑ k : ZMod (orderOf h), if h ^ k.val = t then ψ k else 0)) =
      (if h = t then (orderOf h : ℂ) else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have onepow : h ^ (1 : ZMod (orderOf h)).val = h := by
    rw [ZMod.val_one_eq_one_mod,pow_mod_orderOf,pow_one]
  calc
    _ = ∑ k : ZMod (orderOf h), if h ^ k.val = t then
        (if k = 1 then (orderOf h : ℂ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : h ^ k.val = t
      · simp only [hk,if_true,← AddChar.map_add_eq_mul]
        rw [AddChar.sum_apply_eq_ite]
        simp only [neg_add_eq_zero,ZMod.card]
        by_cases he : k = 1
        · subst k; rfl
        · simp only [he,Ne.symm he,if_false]
      · simp [hk]
    _ = _ := by rw [Finset.sum_eq_single (1 : ZMod (orderOf h))]; simp [onepow]; all_goals aesop

private lemma projectSum (f : G → ℂ) (n : ℕ) (h g : G) :
    (∑ ψ : AddChar (ZMod (orderOf h)) ℂ, coeff f n ⟨h,ψ⟩ * induced ⟨h,ψ⟩ g) =
    ∑ x : G, if h = x⁻¹ * g * x then f (h^n) / Fintype.card G else 0 := by
  classical
  let v (ψ : AddChar (ZMod (orderOf h)) ℂ) (x : G) :=
    ∑ k : ZMod (orderOf h), if h ^ k.val = x⁻¹ * g * x then ψ k else 0
  calc
    _ = ∑ ψ : AddChar (ZMod (orderOf h)) ℂ, ∑ x : G,
        (f (h^n) / Fintype.card G / orderOf h) * (ψ (-1) * v ψ x) := by
      apply Finset.sum_congr rfl
      intro ψ _
      unfold coeff induced
      simp only [← Finset.mul_sum,v]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      dsimp only [v]
      rw [project]
      split_ifs <;> simp [ne_of_gt (orderOf_pos h)]

private lemma expansion (f : G → ℂ) (hc : ∀ x g : G, f (x⁻¹ * g * x) = f g)
    (n : ℕ) (g : G) : ∑ i : Index G, coeff f n i * induced i g = f (g^n) := by
  classical
  rw [Fintype.sum_sigma]
  simp_rw [projectSum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have e (x : G) : (x⁻¹ * g * x)^n = x⁻¹ * g^n * x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,pow_succ]; group
  simp_rw [e,hc]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

private lemma tsum_bound {f : P → ℂ} {b : P → ℝ} (hb : Summable b) (h : ∀ p, ‖f p‖ ≤ b p) :
    ‖∑' p, f p‖ ≤ ∑' p, b p := by
  have hs := Summable.of_norm_bounded hb h
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum h hb)

private lemma point_bound (fr : P → G) (z : P → ℂ) (hs : ∀ p, ‖z p‖ ≤ 1/2)
    (g : G) (k : ℕ) (p : P) :
    ‖if fr p = g then z p ^ (k+1) else 0‖ ≤ ‖z p‖ * (1/2 : ℝ)^k := by
  split_ifs
  · rw [norm_pow,pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hs p) _) (norm_nonneg _)
  · simp

private lemma mass_bound (fr : P → G) (z : P → ℂ) (hz : Summable (fun p => ‖z p‖))
    (hs : ∀ p, ‖z p‖ ≤ 1/2) (g : G) (k : ℕ) :
    ‖mass fr z g k‖ ≤ (∑' p, ‖z p‖) * (1/2 : ℝ)^k := by
  rw [← tsum_mul_right]
  exact tsum_bound (hz.mul_right _) (point_bound fr z hs g k)

private lemma layer_summable (fr : P → G) (z : P → ℂ) (hz : Summable (fun p => ‖z p‖))
    (hs : ∀ p, ‖z p‖ ≤ 1/2) (b : G → ℂ) (n : ℕ) (g : G) :
    Summable (layer fr z b n g) := by
  let C := ∑ h : G, ‖b h‖
  apply Summable.of_norm_bounded (hasSum_geometric_two.summable.mul_left (C * ∑' p, ‖z p‖))
  intro k
  unfold layer
  by_cases hn : n ∣ k+1
  · simp only [hn,if_true,norm_div,norm_mul]
    have hc : ‖b (g ^ ((k+1)/n))‖ ≤ C := Finset.single_le_sum (fun i _ => norm_nonneg (b i)) (mem_univ _)
    have hd : 1 ≤ ‖((k+1 : ℕ) : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos k
    calc
      _ ≤ ‖b (g ^ ((k+1)/n))‖ * ‖mass fr z g k‖ := div_le_self (by positivity) hd
      _ ≤ C * ((∑' p, ‖z p‖) * (1/2 : ℝ)^k) := mul_le_mul hc (mass_bound fr z hz hs g k) (norm_nonneg _) (by dsimp [C]; positivity)
      _ = _ := by ring
  · simp only [hn,if_false,norm_zero]; dsimp [C]; positivity

private def muTotal (N m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors.filter (· ≤ N), (ArithmeticFunction.moebius d : ℂ)

private lemma mu_bound (N m : ℕ) : ‖muTotal N m‖ ≤ m := by
  unfold muTotal
  calc
    _ ≤ ∑ d ∈ m.divisors.filter (· ≤ N), ‖(ArithmeticFunction.moebius d : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (· ≤ N), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      simpa using (show ((|ArithmeticFunction.moebius d| : ℤ) : ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
      exact_mod_cast (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self m)

private lemma mu_short {N m : ℕ} (hm : m ≤ N) :
    muTotal N m = if m = 1 then 1 else 0 := by
  unfold muTotal
  rw [Finset.filter_true_of_mem (fun x hx => (Nat.divisor_le hx).trans hm)]
  have e := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)) m
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at e
  exact e

private def grouped (fr : P → G) (z : P → ℂ) (f : G → ℂ) (N : ℕ) (g : G) (k : ℕ) : ℂ :=
  muTotal N (k+1) * f (g^(k+1)) * mass fr z g k / (k+1 : ℕ)

private lemma regroup_layer (fr : P → G) (z : P → ℂ) (f : G → ℂ)
    (hc : ∀ x g : G, f (x⁻¹ * g * x) = f g) (N : ℕ) (g : G) (k : ℕ) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℂ) *
      ∑ i : Index G, coeff f n i * layer fr z (induced i) n g k) = grouped fr z f N g k := by
  classical
  have he (n : ℕ) : (∑ i : Index G, coeff f n i * layer fr z (induced i) n g k) =
      if n ∣ k+1 then f (g^(k+1)) * mass fr z g k / (k+1 : ℕ) else 0 := by
    by_cases hn : n ∣ k+1
    · simp only [layer,hn,if_true,mul_div_assoc',← mul_assoc,← Finset.sum_div,← Finset.sum_mul]
      rw [expansion f hc,← pow_mul,Nat.div_mul_cancel hn]
    · simp [layer,hn]
  simp_rw [he,mul_ite,mul_zero,← Finset.sum_filter]
  have heq : (Icc 1 N).filter (· ∣ k+1) = (k+1).divisors.filter (· ≤ N) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (Nat.succ_pos k),h.2⟩,h.1.1⟩⟩
  rw [heq,← Finset.sum_mul]
  unfold grouped muTotal
  ring

private lemma regroup (fr : P → G) (z : P → ℂ) (f : G → ℂ) (hz : Summable (fun p => ‖z p‖))
    (hs : ∀ p, ‖z p‖ ≤ 1/2) (hc : ∀ x g : G, f (x⁻¹ * g * x) = f g) (N : ℕ) :
    approx fr z f N = ∑ g : G, ∑' k, grouped fr z f N g k := by
  classical
  let a (n : ℕ) (g : G) (k : ℕ) := ∑ i : Index G, coeff f n i * layer fr z (induced i) n g k
  have hi (n : ℕ) (g : G) (i : Index G) : Summable (fun k => coeff f n i * layer fr z (induced i) n g k) :=
    (layer_summable fr z hz hs _ n g).mul_left _
  have ha (n : ℕ) (g : G) : Summable (a n g) := summable_sum (fun i _ => hi n g i)
  have he (n : ℕ) : (∑ i : Index G, coeff f n i * logValue fr z (induced i) n) =
      ∑ g : G, ∑' k, a n g k := by
    simp only [logValue,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    dsimp only [a]
    rw [Summable.tsum_finsetSum (fun i _ => hi n g i)]
    simp only [tsum_mul_left]
  unfold approx
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp_rw [← regroup_layer fr z f hc]
  change _ = ∑' k : ℕ, ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * a n g k
  rw [Summable.tsum_finsetSum (fun n _ => (ha n g).mul_left (ArithmeticFunction.moebius n : ℂ))]
  simp only [tsum_mul_left]

private lemma group_bound (fr : P → G) (z : P → ℂ) (f : G → ℂ)
    (hz : Summable (fun p => ‖z p‖)) (hs : ∀ p, ‖z p‖ ≤ 1/2) (hf : ∀ g, ‖f g‖ ≤ 1) (N : ℕ)
    (g : G) (k : ℕ) :
    ‖grouped fr z f N g k‖ ≤ (∑' p, ‖z p‖) * (1/2 : ℝ)^k := by
  unfold grouped
  rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  have e := mul_le_mul (mu_bound N (k+1)) (hf (g^(k+1))) (norm_nonneg _) (by positivity)
  rw [mul_one] at e
  exact (mul_le_mul e (mass_bound fr z hz hs g k) (norm_nonneg _) (by positivity)).trans_eq (mul_comm ..)

private lemma primeGroup (fr : P → G) (z : P → ℂ) (f : G → ℂ) (hz : Summable (fun p => ‖z p‖))
    (hs : ∀ p, ‖z p‖ ≤ 1/2) : (∑ g : G, f g * mass fr z g 0) = ∑' p, f (fr p) * z p := by
  classical
  have h (g : G) : Summable (fun p => f g * (if fr p = g then z p ^ (0+1 : ℕ) else 0)) :=
    (Summable.of_norm_bounded (hz.mul_right ((1/2 : ℝ)^0)) (point_bound fr z hs g 0)).mul_left _
  unfold mass
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun g _ => h g)]
  congr 1
  funext p
  simp [mul_ite]

private lemma error_one (fr : P → G) (z : P → ℂ) (f : G → ℂ)
    (hz : Summable (fun p => ‖z p‖)) (hs : ∀ p, ‖z p‖ ≤ 1/2) (hf : ∀ g, ‖f g‖ ≤ 1)
    (N : ℕ) (hN : 0 < N) (g : G) :
    ‖(∑' k, grouped fr z f N g k) - f g * mass fr z g 0‖ ≤
      (∑' p, ‖z p‖) * (2 * (1/2 : ℝ)^N) := by
  let C := ∑' p, ‖z p‖
  have hb := group_bound fr z f hz hs hf N g
  have hsum := Summable.of_norm_bounded (hasSum_geometric_two.summable.mul_left C) hb
  have he : (∑ k ∈ Finset.range N, grouped fr z f N g k) = f g * mass fr z g 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [grouped,mu_short hN]
    · intro k hk hne
      have hm : k+1 ≤ N := Finset.mem_range.mp hk
      simp [grouped,mu_short hm,hne]
    · simp [hN]
  rw [← hsum.sum_add_tsum_nat_add N,he,add_sub_cancel_left]
  calc
    _ ≤ ∑' k : ℕ, (C * (1/2 : ℝ)^N) * (1/2 : ℝ)^k := by
      apply tsum_bound (hasSum_geometric_two.summable.mul_left _)
      intro k
      exact (hb (k+N)).trans_eq (by simp [C,pow_add]; ring)
    _ = _ := by rw [tsum_mul_left,hasSum_geometric_two.tsum_eq]; dsimp [C]; ring

end
end OMA.S_mo_513303.Inversion

open OMA.S_mo_513303 OMA.S_mo_513303.Inversion in
theorem OMA.solution : type_of% @OMA.S_mo_513303.main := by
  constructor
  · intro s h
    have hn (p : Nat.Primes) : ‖primeWeight s p‖ = (p.val : ℝ)^(-s.re) := by
      rw [primeWeight,Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
    constructor
    · simp_rw [hn]
      exact (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).subtype _
    · intro p
      rw [hn]
      have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      calc
        _ ≤ (p.val : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ _ := by rw [Real.rpow_neg_one]; simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp
  intro P G _ _ fr z f hc hf hz hs N hN
  refine ⟨expansion f hc,?_⟩
  rw [regroup fr z f hz hs hc,← primeGroup fr z f hz hs,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _g : G, (∑' p, ‖z p‖) * (2 * (1/2 : ℝ)^N) :=
      Finset.sum_le_sum (fun g _ => error_one fr z f hz hs hf N hN g)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

