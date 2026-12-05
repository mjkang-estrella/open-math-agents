import OMAStatements.S_oeis_a338043

namespace OMA.X_oeis_a338043

open OMA.S_oeis_a338043 Finset
open Real (sin cos)

noncomputable section

private def cotAt (n s : ℕ) : ℝ := cos (angle n s) / sin (angle n s)

private theorem angle_bounds {n s : ℕ} (hs : s ∈ indices n) :
    0 < angle n s ∧ angle n s < Real.pi := by
  have h := mem_Icc.1 hs
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h2 : (2 : ℝ) * s < n := by exact_mod_cast (show 2 * s < n by omega)
  unfold angle
  refine ⟨by positivity, (div_lt_iff₀ hn).2 ?_⟩
  nlinarith [mul_lt_mul_of_pos_left h2 Real.pi_pos]

private theorem sin_angle_pos {n s : ℕ} (hs : s ∈ indices n) :
    0 < sin (angle n s) := Real.sin_pos_of_pos_of_lt_pi (angle_bounds hs).1 (angle_bounds hs).2

private theorem cot_inj {n s t : ℕ} (hs : s ∈ indices n) (ht : t ∈ indices n)
    (h : cotAt n s = cotAt n t) : s = t := by
  have h1 := (div_eq_div_iff (sin_angle_pos hs).ne' (sin_angle_pos ht).ne').1 h
  have h2 : sin (angle n s - angle n t) = 0 := by
    rw [Real.sin_sub]
    linear_combination -h1
  obtain ⟨hs0, hsPi⟩ := angle_bounds hs
  obtain ⟨ht0, htPi⟩ := angle_bounds ht
  have he := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith : -Real.pi < angle n s - angle n t)
    (by linarith : angle n s - angle n t < Real.pi)).1 h2
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := mem_Icc.1 hs; omega)
  have he' : (2 * Real.pi) * (s : ℝ) = (2 * Real.pi) * (t : ℝ) := by
    have hst := sub_eq_zero.1 he
    unfold angle at hst
    exact (div_left_inj' hn).1 hst
  exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) he'

private theorem ray_iff (x0 α : ℝ) (p : Point) (ha : 0 < sin α) (hy : 0 ≤ p.2) :
    OnRay x0 α p ↔ p.1 = x0 + p.2 * (cos α / sin α) := by
  constructor
  · rintro ⟨r, _, hx, hy'⟩
    rw [hx, hy']
    field_simp
  · intro hx
    refine ⟨p.2 / sin α, div_nonneg hy ha.le, ?_, (div_mul_cancel₀ _ ha.ne').symm⟩
    rw [hx]
    ring

private theorem right_iff {n s : ℕ} (hs : s ∈ indices n) (p : Point) (hp : 0 ≤ p.2) :
    OnRay 1 (angle n s) p ↔ p.1 = 1 + p.2 * cotAt n s :=
  ray_iff _ _ _ (sin_angle_pos hs) hp

private theorem left_iff {n s : ℕ} (hs : s ∈ indices n) (p : Point) (hp : 0 ≤ p.2) :
    OnRay (-1) (Real.pi - angle n s) p ↔ p.1 = -1 - p.2 * cotAt n s := by
  rw [ray_iff _ _ _ (by rw [Real.sin_pi_sub]; exact sin_angle_pos hs) hp,
    Real.sin_pi_sub, Real.cos_pi_sub, neg_div, mul_neg, ← sub_eq_add_neg, cotAt]

private theorem cot_sum_neg {n s t : ℕ} (hs : s ∈ indices n) (ht : t ∈ indices n) :
    cotAt n s + cotAt n t < 0 ↔ n < 2 * (s + t) := by
  have hss := sin_angle_pos hs
  have hst := sin_angle_pos ht
  have hid : (cotAt n s + cotAt n t) * (sin (angle n s) * sin (angle n t)) =
      sin (angle n s + angle n t) := by
    rw [cotAt, cotAt, Real.sin_add]
    field_simp
    ring
  rw [← mul_lt_mul_iff_left₀ (mul_pos hss hst), zero_mul, hid]
  obtain ⟨hs0, hsPi⟩ := angle_bounds hs
  obtain ⟨ht0, htPi⟩ := angle_bounds ht
  have hsin : sin (angle n s + angle n t) < 0 ↔ Real.pi < angle n s + angle n t := by
    refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
    · by_contra! h
      exact hn.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h)
    · rw [show angle n s + angle n t = (angle n s + angle n t - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      exact neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [hsin]
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := mem_Icc.1 hs; omega)
  unfold angle
  rw [← add_div, lt_div_iff₀ hn, show 2 * Real.pi * (s : ℝ) + 2 * Real.pi * (t : ℝ) =
    Real.pi * (2 * ((s : ℝ) + (t : ℝ))) by ring, mul_lt_mul_iff_right₀ Real.pi_pos]
  exact_mod_cast Iff.rfl

private def inter (n s t : ℕ) : Point :=
  let y := -2 / (cotAt n s + cotAt n t)
  (-1 - y * cotAt n s, y)

private theorem inter_spec {n s t : ℕ} (hs : s ∈ indices n) (ht : t ∈ indices n)
    (h : n < 2 * (s + t)) :
    0 < (inter n s t).2 ∧ OnRay (-1) (Real.pi - angle n s) (inter n s t) ∧
      OnRay 1 (angle n t) (inter n s t) := by
  have hc := (cot_sum_neg hs ht).2 h
  have hy : 0 < (inter n s t).2 := div_pos_of_neg_of_neg (by norm_num) hc
  refine ⟨hy, (left_iff hs _ hy.le).2 rfl, (right_iff ht _ hy.le).2 ?_⟩
  have he : (inter n s t).2 * (cotAt n s + cotAt n t) = -2 :=
    div_mul_cancel₀ _ hc.ne
  change -1 - (inter n s t).2 * cotAt n s = _
  linarith [mul_add (inter n s t).2 (cotAt n s) (cotAt n t)]

private def hits (n s : ℕ) : Finset ℕ := (indices n).filter (fun t ↦ n < 2 * (s + t))

private theorem left_card {n s : ℕ} (hs : s ∈ indices n) :
    (geometricCuts n true s).ncard = (hits n s).card := by
  have he : geometricCuts n true s = inter n s '' (hits n s : Set ℕ) := by
    ext p
    change (UpperCrossing n p ∧ OnRay (-1) (Real.pi - angle n s) p) ↔ _
    constructor
    · rintro ⟨⟨hp, _, t, ht, hright⟩, hleft⟩
      have hl := (left_iff hs p hp.le).1 hleft
      have hr := (right_iff ht p hp.le).1 hright
      have heq : p.2 * (cotAt n s + cotAt n t) = -2 := by linarith [mul_add p.2 (cotAt n s) (cotAt n t)]
      have hc : cotAt n s + cotAt n t < 0 :=
        (mul_lt_mul_iff_right₀ hp).1 (by rw [heq, mul_zero]; norm_num)
      have hy : p.2 = (inter n s t).2 := (eq_div_iff hc.ne).2 heq
      refine ⟨t, mem_filter.2 ⟨ht, (cot_sum_neg hs ht).1 hc⟩, Prod.ext ?_ hy.symm⟩
      change -1 - (inter n s t).2 * cotAt n s = p.1
      rw [← hy, ← hl]
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hidx, hlt⟩ := mem_filter.1 ht
      obtain ⟨hy, hl, hr⟩ := inter_spec hs hidx hlt
      exact ⟨⟨hy, ⟨s, hs, hl⟩, t, hidx, hr⟩, hl⟩
  have hinj : Set.InjOn (inter n s) (hits n s : Set ℕ) := by
    intro t ht u hu heq
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    obtain ⟨hy, _, hrt⟩ := inter_spec hs ht1 ht2
    have hru := (inter_spec hs hu1 hu2).2.2
    rw [← heq] at hru
    have h1 := (right_iff ht1 _ hy.le).1 hrt
    have h2 := (right_iff hu1 _ hy.le).1 hru
    apply cot_inj ht1 hu1
    apply mul_left_cancel₀ hy.ne'
    linarith
  rw [he, hinj.ncard_image, Set.ncard_coe_finset]

private def reflect (p : Point) : Point := (-p.1, p.2)

private theorem reflect_invol : Function.Involutive reflect := by
  intro p
  exact Prod.ext (neg_neg _) rfl

private theorem reflect_ray {n s : ℕ} (hs : s ∈ indices n) {p : Point} (hp : 0 ≤ p.2) :
    OnRay (-1) (Real.pi - angle n s) p ↔ OnRay 1 (angle n s) (reflect p) := by
  rw [left_iff hs p hp, right_iff hs (reflect p) hp]
  change (p.1 = -1 - p.2 * cotAt n s) ↔ (-p.1 = 1 + p.2 * cotAt n s)
  constructor <;> intro h <;> linarith

private theorem reflect_upper {n : ℕ} {p : Point} (h : UpperCrossing n p) :
    UpperCrossing n (reflect p) := by
  obtain ⟨hp, ⟨s, hs, hl⟩, t, ht, hr⟩ := h
  have hr' : OnRay 1 (angle n t) (reflect (reflect p)) := by rwa [reflect_invol p]
  have hleft := (reflect_ray ht (p := reflect p) hp.le).2 hr'
  exact ⟨hp, ⟨t, ht, hleft⟩, s, hs, (reflect_ray hs hp.le).1 hl⟩

private theorem right_card {n s : ℕ} (hs : s ∈ indices n) :
    (geometricCuts n false s).ncard = (hits n s).card := by
  have he : geometricCuts n false s = reflect '' geometricCuts n true s := by
    ext p
    constructor
    · rintro ⟨hp, hr⟩
      have hpr := reflect_upper hp
      have hr' : OnRay 1 (angle n s) (reflect (reflect p)) := by rwa [reflect_invol p]
      have hl := (reflect_ray hs (p := reflect p) hp.1.le).2 hr'
      exact ⟨reflect p, ⟨hpr, hl⟩, reflect_invol p⟩
    · rintro ⟨q, ⟨hq, hl⟩, rfl⟩
      exact ⟨reflect_upper hq, (reflect_ray hs hq.1.le).1 hl⟩
  rw [he, Set.ncard_image_of_injective _ reflect_invol.injective, left_card hs]

private theorem hit_card {n s : ℕ} (hs : s ∈ indices n) :
    (hits n s).card = s - (1 - n % 2) := by
  have hidx := mem_Icc.1 hs
  have heq : hits n s = Icc (n / 2 + 1 - s) ((n - 1) / 2) := by
    ext t
    simp only [hits, indices, mem_filter, mem_Icc]
    omega
  rw [heq, Nat.card_Icc]
  omega

private theorem sum_edges (n : ℕ) (hn : 0 < n) :
    2 * (graphE n : ℤ) =
      if n % 2 = 1 then (n : ℤ)^2 + 4*n - 1 else (n : ℤ)^2 - 2*n + 6 := by
  unfold graphE
  rw [if_neg hn.ne']
  have hsum : (∑ s ∈ indices n,
      (((geometricCuts n true s).ncard + 1) + ((geometricCuts n false s).ncard + 1))) =
      ∑ s ∈ indices n, ((s - (1 - n % 2) + 1) + (s - (1 - n % 2) + 1)) := by
    refine sum_congr rfl fun s hs ↦ ?_
    rw [left_card hs, right_card hs, hit_card hs]
  rw [hsum]
  let k := (n - 1) / 2
  have hI : indices n = Ico 1 (k + 1) := by
    ext s
    simp [indices, k]
  rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hg := sum_range_id_mul_two k
  have hk : ((k - 1 : ℕ) : ℤ) = if k = 0 then 0 else (k : ℤ) - 1 := by
    split_ifs with h
    · simp [h]
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hg' : 2 * ((∑ i ∈ range k, i : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    have he : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = (k : ℤ) * ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast hg
    rw [hk] at he
    split_ifs at he with h
    · simp [h]
    · linarith
  push_cast at hg'
  by_cases h : n % 2 = 1
  · have hn' : n = 2 * k + 1 := by dsimp [k]; omega
    have hnot : n % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg hnot, h]
    simp only [Nat.sub_self, Nat.sub_zero, sum_add_distrib, sum_const, card_range,
      Nat.nsmul_eq_mul, mul_one]
    push_cast
    rw [hn']
    push_cast
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    nlinarith [hg']
  · have hmod : n % 2 = 0 := by omega
    have hn' : n = 2 * k + 2 := by dsimp [k]; omega
    rw [if_neg h, if_pos hmod, hmod]
    simp only [Nat.sub_zero, Nat.add_sub_cancel_left, sum_add_distrib, sum_const,
      card_range, Nat.nsmul_eq_mul, mul_one]
    push_cast
    rw [hn']
    push_cast
    nlinarith [hg']

private theorem rec_edges (n : ℕ) (hn : 5 < n) :
    (graphE n : ℤ) = graphE (n-1) + 2*(graphE (n-2):ℤ) - 2*(graphE (n-3):ℤ) -
      graphE (n-4) + graphE (n-5) := by
  have hf (k : ℕ) (hk : k ≤ 5) :
      2 * (graphE (n-k) : ℤ) =
        if n % 2 ≠ k % 2 then ((n : ℤ) - k)^2 + 4*((n : ℤ) - k) - 1
        else ((n : ℤ) - k)^2 - 2*((n : ℤ) - k) + 6 := by
    have hp : (n-k) % 2 = 1 ↔ n % 2 ≠ k % 2 := by omega
    have he := sum_edges (n-k) (by omega)
    simpa only [Nat.cast_sub (by omega : k ≤ n), hp] using he
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  have h5 := hf 5 (by decide)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
  all_goals
    norm_num [h] at h0 h1 h2 h3 h4 h5
    nlinarith only [h0, h1, h2, h3, h4, h5]

open PowerSeries

private theorem series_edges :
    series graphE * commonDen = X * (2 + X + 3*X^2 - 5*X^3 + 3*X^4) := by
  let p := series graphE
  have hl : p * commonDen = p - p * X ^ 1 - 2 • (p * X ^ 2) +
      2 • (p * X ^ 3) + p * X ^ 4 - p * X ^ 5 := by
    unfold commonDen
    simp only [nsmul_eq_mul]
    ring
  have hr : (X * (2 + X + 3*X^2 - 5*X^3 + 3*X^4) : S) =
      2 • X ^ 1 + X ^ 2 + 3 • X ^ 3 - 5 • X ^ 4 + 3 • X ^ 5 := by
    simp only [nsmul_eq_mul]
    ring
  change p * commonDen = _
  rw [hl, hr]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, p, series, coeff_mk]
  by_cases hn : 5 < n
  · have hle (i : ℕ) (hi : i ≤ 5) : i ≤ n := by omega
    have hne (i : ℕ) (hi : i ≤ 5) : n ≠ i := by omega
    rw [if_pos (hle 1 (by decide)), if_pos (hle 2 (by decide)),
      if_pos (hle 3 (by decide)), if_pos (hle 4 (by decide)), if_pos (hle 5 (by decide)),
      if_neg (hne 1 (by decide)), if_neg (hne 2 (by decide)), if_neg (hne 3 (by decide)),
      if_neg (hne 4 (by decide)), if_neg (hne 5 (by decide))]
    norm_num [nsmul_eq_mul]
    linarith [rec_edges n hn]
  · have h0 : (graphE 0 : ℤ) = 0 := by simp [graphE]
    have h1 : (graphE 1 : ℤ) = 2 := by have h := sum_edges 1 (by decide); norm_num at h; omega
    have h2 : (graphE 2 : ℤ) = 3 := by have h := sum_edges 2 (by decide); norm_num at h; omega
    have h3 : (graphE 3 : ℤ) = 10 := by have h := sum_edges 3 (by decide); norm_num at h; omega
    have h4 : (graphE 4 : ℤ) = 7 := by have h := sum_edges 4 (by decide); norm_num at h; omega
    have h5 : (graphE 5 : ℤ) = 22 := by have h := sum_edges 5 (by decide); norm_num at h; omega
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5]

end

end OMA.X_oeis_a338043

theorem OMA.solution : type_of% @OMA.S_oeis_a338043.main :=
  ⟨OMA.X_oeis_a338043.sum_edges, OMA.X_oeis_a338043.rec_edges, OMA.X_oeis_a338043.series_edges⟩
