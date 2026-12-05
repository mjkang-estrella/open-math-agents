import OMAStatements.S_mo_386491
import Mathlib

namespace OMA.X_mo_386491

open OMA.S_mo_386491

private theorem re_shift (a : ℝ) (u : ℂ) (n : ℕ) :
    (u + (n : ℂ) * (a : ℂ)).re = u.re + (n : ℝ) * a := by
  simp [Complex.add_re, Complex.mul_re]

private theorem shift_succ (a u : ℂ) (n : ℕ) :
    u + ((n + 1 : ℕ) : ℂ) * a = (u + a) + (n : ℂ) * a := by
  push_cast
  ring

private theorem term_zero (K : ℂ → ℂ) (a u : ℂ) : term K a u 0 = 1 / u := by
  simp [term]

private theorem term_succ (K : ℂ → ℂ) (a u : ℂ) (n : ℕ) :
    term K a u (n + 1) =
      term K a u n * (K (u + (n : ℂ) * a) / (u + ((n + 1 : ℕ) : ℂ) * a)) := by
  unfold term
  rw [Finset.prod_range_succ (fun j => K (u + (j : ℂ) * a)) n,
    Finset.prod_range_succ (fun j : ℕ => u + (j : ℂ) * a) (n + 1), div_mul_div_comm]

private theorem term_head (K : ℂ → ℂ) (a : ℝ) (ha : 0 < a) (u : ℂ)
    (hu : 0 < u.re) (n : ℕ) :
    u * term K (a : ℂ) u (n + 1) = K u * term K (a : ℂ) (u + a) n := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hD : (∏ j ∈ Finset.range (n + 1), ((u + (a : ℂ)) + (j : ℂ) * (a : ℂ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hz
    have h := congrArg Complex.re hz
    simp [Complex.add_re, Complex.mul_re] at h
    nlinarith [show 0 ≤ (j : ℝ) by positivity]
  unfold term
  rw [Finset.prod_range_succ' (fun j : ℕ => K (u + (j : ℂ) * (a : ℂ))) n,
    Finset.prod_range_succ' (fun j : ℕ => u + (j : ℂ) * (a : ℂ)) (n + 1)]
  simp only [shift_succ, Nat.cast_zero, zero_mul, add_zero]
  field_simp [hu0, hD]
  <;> ring

end OMA.X_mo_386491

open Filter OMA.S_mo_386491 OMA.X_mo_386491
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_386491.main := by
  intro a ha K M U hM hU hK
  let b (n : ℕ) : ℝ := (1 / U) * ((M / a) ^ n / n.factorial)
  have hb0 (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have hb : Summable b := (Real.summable_pow_div_factorial (M / a)).mul_left _
  have hb_succ (n : ℕ) : b (n + 1) = b n * (M / (a * ((n : ℝ) + 1))) := by
    dsimp [b]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp
    <;> ring
  have hnorm (u : ℂ) (hu : U ≤ u.re) (n : ℕ) : ‖term K (a : ℂ) u n‖ ≤ b n := by
    induction n with
    | zero =>
      rw [term_zero, norm_div, norm_one]
      simpa [b] using one_div_le_one_div_of_le hU (hu.trans (Complex.re_le_norm u))
    | succ n ih =>
      rw [term_succ, norm_mul, norm_div, hb_succ]
      have hu' : U ≤ (u + (n : ℂ) * (a : ℂ)).re := by
        rw [re_shift]
        exact le_add_of_le_of_nonneg hu (by positivity)
      have hl : a * ((n : ℝ) + 1) ≤ ‖u + ((n + 1 : ℕ) : ℂ) * (a : ℂ)‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [re_shift]
        push_cast
        linarith
      have hp : 0 < a * ((n : ℝ) + 1) := by positivity
      have hquot :
          ‖K (u + (n : ℂ) * (a : ℂ))‖ / ‖u + ((n + 1 : ℕ) : ℂ) * (a : ℂ)‖ ≤
          M / (a * ((n : ℝ) + 1)) :=
        (div_le_div_of_nonneg_right (hK _ hu') (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left hM hp hl)
      exact mul_le_mul ih hquot (by positivity) (hb0 n)
  have hsumNorm (u : ℂ) (hu : U ≤ u.re) : Summable (fun n => ‖term K (a : ℂ) u n‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (hnorm u hu)
  have hsum (u : ℂ) (hu : U ≤ u.re) : Summable (term K (a : ℂ) u) :=
    (hsumNorm u hu).of_norm
  let F (u : ℂ) := ∑' n, term K (a : ℂ) u n
  have hFu (u : ℂ) (hu : U ≤ u.re) : ‖F u‖ ≤ ∑' n, b n :=
    (norm_tsum_le_tsum_norm (hsumNorm u hu)).trans
      ((hsumNorm u hu).tsum_le_tsum (hnorm u hu) hb)
  have hRec (u : ℂ) (hu : U ≤ u.re) : u * F u - 1 = K u * F (u + a) := by
    have hu0 : 0 < u.re := hU.trans_le hu
    have hnu : u ≠ 0 := fun h => by simp [h] at hu0
    have hdecomp : F u = term K (a : ℂ) u 0 + ∑' n : ℕ, term K (a : ℂ) u (n + 1) := by
      simpa [F] using ((hsum u hu).sum_add_tsum_nat_add 1).symm
    calc
      u * F u - 1 = u * (∑' n : ℕ, term K (a : ℂ) u (n + 1)) := by
        rw [hdecomp, mul_add, term_zero, mul_one_div, div_self hnu, add_sub_cancel_left]
      _ = ∑' n : ℕ, u * term K (a : ℂ) u (n + 1) := tsum_mul_left.symm
      _ = K u * F (u + a) := by simp_rw [term_head K a ha u hu0, tsum_mul_left, F]
  refine ⟨F, fun u hu => (hsum u hu).hasSum, hRec, ⟨_, hFu⟩, ?_⟩
  rintro G hG ⟨C, hC⟩ u hu
  let D (v : ℂ) := G v - F v
  have hD (v : ℂ) (hv : U ≤ v.re) : v * D v = K v * D (v + a) := by
    dsimp [D]
    linear_combination hG v hv - hRec v hv
  have hnext (v : ℂ) : v.re ≤ (v + (a : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  let U' := max U (2 * M)
  let C' := C + ∑' n, b n
  have hcontr (v : ℂ) (hv : U' ≤ v.re) : ‖D v‖ ≤ (1 / 2 : ℝ) * ‖D (v + a)‖ := by
    have hvU := (le_max_left U (2 * M)).trans hv
    have hvM := (le_max_right U (2 * M)).trans hv
    have hpos : 0 < ‖v‖ := hU.trans_le (hvU.trans (Complex.re_le_norm v))
    have hKv : ‖K v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      linarith [hK v hvU, Complex.re_le_norm v]
    have hd := congrArg norm (hD v hvU)
    simp only [norm_mul] at hd
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      ‖v‖ * ‖D v‖ = ‖K v‖ * ‖D (v + a)‖ := hd
      _ ≤ (1 / 2 : ℝ) * ‖v‖ * ‖D (v + a)‖ := mul_le_mul_of_nonneg_right hKv (norm_nonneg _)
      _ = ‖v‖ * ((1 / 2 : ℝ) * ‖D (v + a)‖) := by ring
  have hiter (n : ℕ) (v : ℂ) (hv : U' ≤ v.re) : ‖D v‖ ≤ (1 / 2 : ℝ) ^ n * C' := by
    induction n generalizing v with
    | zero =>
      simpa [C', D] using (norm_sub_le (G v) (F v)).trans
        (add_le_add (hC v ((le_max_left U (2 * M)).trans hv)) (hFu v ((le_max_left U (2 * M)).trans hv)))
    | succ n ih =>
      refine (hcontr v hv).trans ((mul_le_mul_of_nonneg_left (ih _ (hv.trans (hnext v))) (by norm_num)).trans_eq ?_)
      rw [pow_succ]
      ring
  have hfar (v : ℂ) (hv : U' ≤ v.re) : D v = 0 := by
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const C'
    have hbnd : ‖D v‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using hlim) (fun n => hiter n v hv)
    exact norm_le_zero_iff.mp hbnd
  have hback (n : ℕ) (v : ℂ) (hv : U ≤ v.re) (hz : D (v + (n : ℂ) * (a : ℂ)) = 0) : D v = 0 := by
    induction n generalizing v with
    | zero => simpa using hz
    | succ n ih =>
      have hz' : D (v + a) = 0 := ih _ (hv.trans (hnext v)) (by rw [shift_succ] at hz; exact hz)
      have hd := hD v hv
      rw [hz', mul_zero] at hd
      have hv0 : v ≠ 0 := fun h => by simp [h] at hv; linarith
      exact (mul_eq_zero.mp hd).resolve_left hv0
  obtain ⟨n, hn⟩ := exists_nat_gt ((U' - u.re) / a)
  have hshift : U' ≤ (u + (n : ℂ) * (a : ℂ)).re := by
    rw [re_shift]
    have hn' := (div_lt_iff₀ ha).mp hn
    linarith
  exact sub_eq_zero.mp (hback n u hu (hfar _ hshift))
