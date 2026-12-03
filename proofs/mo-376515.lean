import OMAStatements.S_mo_376515

namespace DoubleZetaShift
open OMA.S_mo_376515 Complex

private lemma index_pos (n : ℕ) : 0 < indexVal n := by unfold indexVal; positivity

private def base (p : ℂ) (i : ℕ × ℕ) : ℂ :=
  (indexVal i.2 : ℂ) + p * (indexVal i.1 : ℂ)

private lemma real_base (p : ℂ) (i : ℕ × ℕ) :
    (base p i).re = indexVal i.2 + p.re * indexVal i.1 := by simp [base]

private lemma base_pos {p : ℂ} (hp : 0 < p.re) (i : ℕ × ℕ) : 0 < (base p i).re := by
  rw [real_base]
  exact add_pos (index_pos _) (mul_pos hp (index_pos _))

private lemma base_ne {p : ℂ} (hp : 0 < p.re) (i : ℕ × ℕ) : base p i ≠ 0 :=
  fun h => by simpa [h] using base_pos hp i

private noncomputable def major (s t : ℂ) (i : ℕ × ℕ) : ℝ :=
  indexVal i.1 ^ (-s.re) * indexVal i.2 ^ (-t.re) * Real.exp (Real.pi * |t.im|)

private lemma major_sum {s t : ℂ} (hs : 1 < s.re) (ht : 1 < t.re) : Summable (major s t) := by
  have ps (x : ℝ) (hx : 1 < x) : Summable (fun i : ℕ => indexVal i ^ (-x)) := by
    convert (Real.summable_one_div_nat_add_rpow 1 x).mpr hx using 2 with i
    rw [abs_of_nonneg (show 0 ≤ (i : ℝ) + 1 by positivity), one_div, Real.rpow_neg (index_pos i).le]; rfl
  exact ((ps _ hs).mul_of_nonneg (ps _ ht)
    (fun i => Real.rpow_nonneg (index_pos i).le _)
    (fun i => Real.rpow_nonneg (index_pos i).le _)).mul_right _

private lemma term_bound {s t p : ℂ} (ht : 0 ≤ t.re) (hp : 0 < p.re) (i : ℕ × ℕ) :
    ‖term s t p i‖ ≤ major s t i := by
  have hb : indexVal i.2 ≤ ‖base p i‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [real_base]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (index_pos _).le)
  have ha : (base p i).arg * t.im ≤ Real.pi * |t.im| := by
    calc
      _ ≤ |(base p i).arg * t.im| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  have hz := Complex.norm_cpow_le (base p i) (-t)
  simp only [neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul] at hz
  change ‖(indexVal i.1 : ℂ) ^ (-s) * (base p i) ^ (-t)‖ ≤ _
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (index_pos _), neg_re]
  unfold major
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (index_pos _).le _)
  exact hz.trans (mul_le_mul (Real.rpow_le_rpow_of_nonpos (index_pos _) hb (neg_nonpos.mpr ht))
    (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (Real.rpow_nonneg (index_pos _).le _))

private lemma shift (s t p : ℂ) (hp : 0 < p.re) (i : ℕ × ℕ) :
    term (s-1) (t+1) p i = term s t p i * (indexVal i.1 : ℂ) / base p i := by
  have hm : (indexVal i.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (index_pos _).ne'
  change (indexVal i.1 : ℂ) ^ (-(s-1)) * (base p i) ^ (-(t+1)) = _
  rw [show -(s-1) = -s+1 by ring, show -(t+1) = -t-1 by ring, cpow_add _ _ hm,
    cpow_sub _ _ (base_ne hp _), cpow_one, cpow_one]
  unfold term base
  ring

private lemma derivative (s t p : ℂ) (hp : 0 < p.re) (i : ℕ × ℕ) :
    HasDerivAt (fun z => term s t z i) (-t * term (s-1) (t+1) p i) p := by
  have hb : HasDerivAt (fun z => base z i) (indexVal i.1 : ℂ) p := by
    simpa [base] using (((hasDerivAt_id p).mul_const (indexVal i.1 : ℂ)).const_add (indexVal i.2 : ℂ))
  have h := (hb.cpow_const (c := -t) (Or.inl (base_pos hp i))).const_mul ((indexVal i.1 : ℂ) ^ (-s))
  apply h.congr_deriv
  symm
  rw [shift _ _ _ hp, cpow_sub _ _ (base_ne hp i), cpow_one]
  change -t * (((indexVal i.1 : ℂ) ^ (-s) * base p i ^ (-t)) * _ / _) = _
  ring

private lemma bound_shift {s t p : ℂ} {r : ℝ} (ht : 0 ≤ t.re) (hr : 0 < r)
    (hp : r < p.re) (i : ℕ × ℕ) :
    ‖term (s-1) (t+1) p i‖ ≤ major s t i / r := by
  have hpn := hr.trans hp
  have hi := index_pos i.1
  have hj := index_pos i.2
  have hb : r * indexVal i.1 ≤ ‖base p i‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [real_base]
    nlinarith
  rw [shift s t p hpn i, norm_div, norm_mul, Complex.norm_of_nonneg hi.le]
  apply (div_le_div_iff₀ (norm_pos_iff.mpr (base_ne hpn i)) hr).mpr
  calc
    _ = ‖term s t p i‖ * (r * indexVal i.1) := by ring
    _ ≤ _ := mul_le_mul (term_bound ht hpn i) hb (mul_nonneg hr.le hi.le)
      ((norm_nonneg _).trans (term_bound ht hpn i))

end DoubleZetaShift

open OMA.S_mo_376515 DoubleZetaShift Complex in
theorem OMA.solution : type_of% @OMA.S_mo_376515.main := by
  intro s t p hs ht hp
  let r := p.re / 2
  have hr : 0 < r := half_pos hp
  have hpr : r < p.re := half_lt_self hp
  have ht₀ : 0 ≤ t.re := by linarith
  have ha := major_sum hs ht
  have ho : Summable (fun i => ‖term s t p i‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound ht₀ hp) ha
  have hb : Summable (fun i => major s t i / r) := ha.div_const r
  have hsh : Summable (fun i => ‖term (s-1) (t+1) p i‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (bound_shift ht₀ hr hpr) hb
  refine ⟨ho, hsh, ?_⟩
  have H := hasDerivAt_tsum_of_isPreconnected (g := fun i z => term s t z i)
    (g' := fun i z => -t * term (s-1) (t+1) z i) (t := {z : ℂ | r < z.re})
    (hb.mul_left ‖-t‖) (isOpen_lt continuous_const continuous_re)
    (convex_halfSpace_re_gt r).isPreconnected
    (fun i z hz => derivative s t z (hr.trans hz) i)
    (fun i z hz => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound_shift ht₀ hr hz i) (norm_nonneg _))
    (y₀ := p) hpr ho.of_norm hpr
  rw [tsum_mul_left] at H
  exact H
