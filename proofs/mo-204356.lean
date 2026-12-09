import OMAStatements.S_mo_204356

namespace OMA.S_mo_204356

private theorem mem_truncatedBohr {α ε : ℝ} {N n : ℤ} :
    n ∈ truncatedBohr α ε N ↔
      (-N ≤ n ∧ n ≤ N) ∧ ∃ z : ℤ, |(n : ℝ) * α - z| ≤ ε := by
  classical
  simp [truncatedBohr]

private theorem progression_card (p q : ℤ) : (progression p q).card ≤ 9 := by
  calc
    (progression p q).card ≤
        ((Finset.Icc (-1 : ℤ) 1).product (Finset.Icc (-1 : ℤ) 1)).card :=
      Finset.card_image_le
    _ = 9 := by
      norm_num [Finset.card_product, Int.card_Icc]
      decide

private theorem mem_step_left (p q : ℤ) : p ∈ progression p q := by
  apply Finset.mem_image.mpr
  exact ⟨(1, 0), by simp, by simp⟩

private theorem mem_step_right (p q : ℤ) : q ∈ progression p q := by
  apply Finset.mem_image.mpr
  exact ⟨(0, 1), by simp, by simp⟩

private theorem large_width (m : ℕ) (hm : 0 < m) (α ε : ℝ) (N : ℤ)
    (hN : 4 * (m : ℤ) * m ≤ N) (hε : 1 / (4 * (m : ℝ)) ≤ ε) :
    m < (truncatedBohr α ε N).card := by
  let r := 4 * m
  have hr : (0 : ℝ) < r := by
    dsimp [r]
    positivity
  let domain := Finset.range (r * m + 1)
  let buckets := Finset.Ico (0 : ℤ) (r : ℤ)
  let bucket (j : ℕ) : ℤ := ⌊(r : ℝ) * Int.fract ((j : ℝ) * α)⌋
  have hbuck (j : ℕ) (_ : j ∈ domain) : bucket j ∈ buckets := by
    refine Finset.mem_Ico.mpr ⟨Int.floor_nonneg.mpr ?_, Int.floor_lt.mpr ?_⟩
    · exact mul_nonneg hr.le (Int.fract_nonneg _)
    · simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((j : ℝ) * α)) hr
  have hcount : buckets.card * m < domain.card := by
    simp [buckets, domain, Int.card_Ico]
  obtain ⟨c, _, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hbuck hcount
  let fiber := domain.filter fun j => bucket j = c
  have hfiber' : m < fiber.card := hfiber
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < fiber.card)
  let differences := fiber.image fun j : ℕ => (j : ℤ) - (b : ℤ)
  have hdiff : differences.card = fiber.card := by
    apply Finset.card_image_of_injOn
    intro a _ d _ he
    change (a : ℤ) - (b : ℤ) = (d : ℤ) - (b : ℤ) at he
    omega
  have hsub : differences ⊆ truncatedBohr α ε N := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hb' : b ∈ domain ∧ bucket b = c := Finset.mem_filter.mp hb
    have hj' : j ∈ domain ∧ bucket j = c := Finset.mem_filter.mp hj
    have hble : b ≤ r * m := by simpa [domain] using hb'.1
    have hjle : j ≤ r * m := by simpa [domain] using hj'.1
    have hlimit : ((r * m : ℕ) : ℤ) ≤ N := by simpa [r] using hN
    have hble' : (b : ℤ) ≤ N := (by exact_mod_cast hble : (b : ℤ) ≤ (r * m : ℕ)).trans hlimit
    have hjle' : (j : ℤ) ≤ N := (by exact_mod_cast hjle : (j : ℤ) ≤ (r * m : ℕ)).trans hlimit
    refine mem_truncatedBohr.mpr ⟨⟨by omega, by omega⟩,
      ⌊(j : ℝ) * α⌋ - ⌊(b : ℝ) * α⌋, ?_⟩
    have hd : |(r : ℝ) * Int.fract ((j : ℝ) * α) -
        (r : ℝ) * Int.fract ((b : ℝ) * α)| < 1 :=
      Int.abs_sub_lt_one_of_floor_eq_floor (hj'.2.trans hb'.2.symm)
    have he : |Int.fract ((j : ℝ) * α) - Int.fract ((b : ℝ) * α)| <
        1 / (r : ℝ) := by
      apply (lt_div_iff₀ hr).mpr
      rw [mul_comm, ← abs_of_nonneg hr.le, ← abs_mul, mul_sub]
      exact hd
    have hval : (((j : ℤ) - (b : ℤ) : ℤ) : ℝ) * α -
        (↑(⌊(j : ℝ) * α⌋ - ⌊(b : ℝ) * α⌋) : ℝ) =
        Int.fract ((j : ℝ) * α) - Int.fract ((b : ℝ) * α) := by
      unfold Int.fract
      push_cast
      ring
    rw [hval]
    exact he.le.trans (by simpa [r] using hε)
  exact (hdiff ▸ hfiber').trans_le (Finset.card_le_card hsub)

private theorem small_width (m : ℕ) (hm : 0 < m) (g : ℤ) (hg : 0 < g)
    (α ε : ℝ) (N : ℤ) (hε_pos : 0 < ε) (hε : ε < 1 / (4 * (m : ℝ)))
    (hN : (m : ℤ) * g ≤ N) (u v : ℤ)
    (hu : |(((m : ℤ) * g : ℤ) : ℝ) * α - u| ≤ ε)
    (hv : |((((m : ℤ) + 1) * g : ℤ) : ℝ) * α - v| ≤ ε) :
    m < (truncatedBohr α ε N).card := by
  let β := (g : ℝ) * α
  let w : ℤ := v - u
  have hu' : |(m : ℝ) * β - u| ≤ ε := by simpa [β, mul_assoc] using hu
  have hv' : |((m : ℝ) + 1) * β - v| ≤ ε := by simpa [β, mul_assoc] using hv
  have hβ : |β - (w : ℝ)| ≤ 2 * ε := by
    have hval : β - (w : ℝ) = (((m : ℝ) + 1) * β - v) - ((m : ℝ) * β - u) := by
      simp [w]
      ring
    rw [hval]
    have hu'' := abs_le.mp hu'
    have hv'' := abs_le.mp hv'
    apply abs_le.mpr
    constructor <;> linarith only [hu''.1, hu''.2, hv''.1, hv''.2]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε' : ε * (4 * (m : ℝ)) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < 4 * (m : ℝ))).mp hε
  have hbound : ε + (m : ℝ) * (2 * ε) < 1 := by
    nlinarith only [hε', mul_nonneg hε_pos.le (sub_nonneg.mpr hm'), hε_pos]
  have hI : |((u - (m : ℤ) * w : ℤ) : ℝ)| < 1 := by
    calc
      |((u - (m : ℤ) * w : ℤ) : ℝ)| =
          |((m : ℝ) * (β - w)) - ((m : ℝ) * β - u)| := by
        push_cast
        ring_nf
      _ ≤ |(m : ℝ) * (β - w)| + |(m : ℝ) * β - u| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le ((m : ℝ) * (β - w)) 0 ((m : ℝ) * β - u)
      _ ≤ (m : ℝ) * (2 * ε) + ε := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        exact add_le_add (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg m)) hu'
      _ < 1 := by linarith only [hbound]
  have hIlow : (-1 : ℤ) < u - (m : ℤ) * w := by exact_mod_cast (abs_lt.mp hI).1
  have hIhigh : u - (m : ℤ) * w < 1 := by exact_mod_cast (abs_lt.mp hI).2
  have huz : u = (m : ℤ) * w := by omega
  have hlin : (m : ℝ) * |β - w| ≤ ε := by
    have huz' : (u : ℝ) = (m : ℝ) * (w : ℝ) := by exact_mod_cast huz
    have heq : (m : ℝ) * (β - (w : ℝ)) = (m : ℝ) * β - (u : ℝ) := by
      rw [huz']
      ring
    rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), ← abs_mul, heq]
    exact hu'
  let multiples := (Finset.range (m + 1)).image fun t : ℕ => (t : ℤ) * g
  have hcard : multiples.card = m + 1 := by
    dsimp only [multiples]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ he
    exact_mod_cast mul_right_cancel₀ (ne_of_gt hg) he
  have hsub : multiples ⊆ truncatedBohr α ε N := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have ht' : t ≤ m := by simpa using ht
    have ht'' : (t : ℤ) * g ≤ N :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht') hg.le).trans hN
    have ht0 : 0 ≤ (t : ℤ) * g := by positivity
    refine mem_truncatedBohr.mpr ⟨⟨by omega, ht''⟩, (t : ℤ) * w, ?_⟩
    have hval : (((t : ℤ) * g : ℤ) : ℝ) * α - ↑((t : ℤ) * w) =
        (t : ℝ) * (β - w) := by
      simp [β]
      ring
    rw [hval, abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht') (abs_nonneg _)).trans hlin
  have hle := Finset.card_le_card hsub
  omega

end OMA.S_mo_204356

open OMA.S_mo_204356

private lemma counterexample_card (m : ℕ) (hm : 2 < m) (g : ℤ) (hg : 0 < g) :
    (progression ((m : ℤ) * g) (((m : ℤ) + 1) * g)).card = 9 := by
  calc
    _ = ((Finset.Icc (-1 : ℤ) 1).product (Finset.Icc (-1 : ℤ) 1)).card := by
      apply Finset.card_image_of_injOn
      rintro ⟨i, j⟩ hu ⟨a, b⟩ hv he
      have hu' : (-1 ≤ i ∧ i ≤ 1) ∧ (-1 ≤ j ∧ j ≤ 1) := by
        simpa [and_assoc, and_comm, and_left_comm] using hu
      have hv' : (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) := by
        simpa [and_assoc, and_comm, and_left_comm] using hv
      have hred : i * (m : ℤ) + j * ((m : ℤ) + 1) =
          a * (m : ℤ) + b * ((m : ℤ) + 1) := by
        apply mul_right_cancel₀ hg.ne'
        change i * ((m : ℤ) * g) + j * (((m : ℤ) + 1) * g) =
          a * ((m : ℤ) * g) + b * (((m : ℤ) + 1) * g) at he
        linear_combination he
      have hlin : (m : ℤ) * (i - a + (j - b)) = b - j := by linear_combination hred
      have hm' : (2 : ℤ) < m := by exact_mod_cast hm
      have habs : |b - j| ≤ 2 := abs_le.mpr ⟨by omega, by omega⟩
      have hzero : i - a + (j - b) = 0 := by
        by_contra hne
        have hi : (1 : ℤ) ≤ |i - a + (j - b)| := by
          have hh := abs_pos.mpr hne
          omega
        have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ (m : ℤ) by positivity)
        have hm_nonneg : 0 ≤ (m : ℤ) := by positivity
        rw [mul_one, ← abs_of_nonneg hm_nonneg, ← abs_mul, hlin, abs_of_nonneg hm_nonneg] at hh
        omega
      have hj : j = b := by rw [hzero, mul_zero] at hlin; omega
      exact Prod.ext (by omega) hj
    _ = 9 := by decide

private lemma unrestricted_counterexamples :
    ∀ C : ℝ, 0 < C → ∃ p q : ℤ, (progression p q).card = 9 ∧
      ∀ (α ε : ℝ) (N : ℤ), 0 < ε →
      progression p q ⊆ truncatedBohr α ε N →
        C * ((progression p q).card : ℝ) < ((truncatedBohr α ε N).card : ℝ) := by
  intro C hC
  obtain ⟨m, hmC⟩ := exists_nat_gt (max (9 * C) 2)
  have hm₂ : 2 < m := by exact_mod_cast (le_max_right (9 * C) 2).trans_lt hmC
  have hm : 0 < m := by omega
  let g : ℤ := 8 * (m : ℤ)
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨(m : ℤ) * g, ((m : ℤ) + 1) * g, counterexample_card m hm₂ g hg, ?_⟩
  intro α ε N hε hP
  obtain ⟨⟨_, hN⟩, u, hu⟩ := mem_truncatedBohr.mp (hP (mem_step_left _ _))
  obtain ⟨_, v, hv⟩ := mem_truncatedBohr.mp (hP (mem_step_right _ _))
  have hcount : m < (truncatedBohr α ε N).card := by
    by_cases hsmall : ε < 1 / (4 * (m : ℝ))
    · exact small_width m hm g hg α ε N hε hsmall hN u v hu hv
    · apply large_width m hm α ε N ?_ (le_of_not_gt hsmall)
      dsimp [g] at hN
      have hprod : 0 ≤ (m : ℤ) * m := by positivity
      nlinarith only [hN, hprod]
  have hp : ((progression ((m : ℤ) * g) (((m : ℤ) + 1) * g)).card : ℝ) ≤ 9 := by
    exact_mod_cast progression_card ((m : ℤ) * g) (((m : ℤ) + 1) * g)
  calc
    _ ≤ C * 9 := mul_le_mul_of_nonneg_left hp hC.le
    _ < (m : ℝ) := by linarith only [(le_max_left (9 * C) 2).trans_lt hmC]
    _ < _ := by exact_mod_cast hcount

open Finset

private lemma mem_progression_iff {p q n : ℤ} {L R : ℕ} :
    n ∈ boundedProgression p q L R ↔
      ∃ i j : ℤ, |i| ≤ (L : ℤ) ∧ |j| ≤ (R : ℤ) ∧ i * p + j * q = n := by
  simp [boundedProgression, mem_image, Prod.exists, mem_product, mem_Icc, abs_le, and_assoc]

private lemma bounded_progression_swap (p q : ℤ) (L R : ℕ) :
    boundedProgression p q L R = boundedProgression q p R L := by
  ext n
  simp only [mem_progression_iff]
  constructor <;> rintro ⟨i, j, hi, hj, he⟩ <;>
    exact ⟨j, i, hj, hi, (add_comm _ _).trans he⟩

private lemma primitive_ordered (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q)
    (L R : ℕ) (hdom : (R : ℤ) * q ≤ (L : ℤ) * p) :
    ∃ (α ε : ℝ) (N : ℤ), 0 < ε ∧ boundedProgression p q L R ⊆ truncatedBohr α ε N ∧
      (truncatedBohr α ε N).card ≤ 3 * (boundedProgression p q L R).card := by
  obtain ⟨a, b, hab⟩ := hc
  let N : ℤ := (L : ℤ) * p + (R : ℤ) * q
  let α : ℝ := (b : ℝ) / (p : ℝ)
  let ε : ℝ := ((R : ℝ) + 1 / 2) / (p : ℝ)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hbez : (a : ℝ) * p + (b : ℝ) * q = 1 := by exact_mod_cast hab
  let P := boundedProgression p q L R
  refine ⟨α, ε, N, by dsimp [ε]; positivity, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_progression_iff.mp hn
    have hI : |i * p + j * q| ≤ N := by
      calc
        _ ≤ |i * p| + |j * q| := abs_add_le _ _
        _ = |i| * p + |j| * q := by rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hq]
        _ ≤ N := add_le_add (mul_le_mul_of_nonneg_right hi hp.le)
          (mul_le_mul_of_nonneg_right hj hq.le)
    refine mem_truncatedBohr.mpr ⟨abs_le.mp hI, i * b - j * a, ?_⟩
    have he :
        ((i * p + j * q : ℤ) : ℝ) * α - ((i * b - j * a : ℤ) : ℝ) = (j : ℝ) / p := by
      dsimp [α]
      push_cast
      field_simp
      linear_combination (j : ℝ) * hbez
    rw [he, abs_div, abs_of_pos hpR]
    have hjR : |(j : ℝ)| ≤ (R : ℝ) := by exact_mod_cast hj
    exact (div_le_div_iff_of_pos_right hpR).mpr (by linarith)
  · let cover := ((Icc (-1 : ℤ) 1).product P).image
      (fun x ↦ x.2 + x.1 * (2 * (L : ℤ) * p))
    have hsub : truncatedBohr α ε N ⊆ cover := by
      intro n hn
      obtain ⟨hN, z, hz⟩ := mem_truncatedBohr.mp hn
      have hnabs : |n| ≤ N := abs_le.mpr hN
      let j : ℤ := n * b - p * z
      let i : ℤ := a * n + q * z
      have hrepr : i * p + j * q = n := by
        dsimp [i, j]
        linear_combination n * hab
      have hje : |(j : ℝ)| = (p : ℝ) * |(n : ℝ) * α - z| := by
        rw [← abs_of_pos hpR, ← abs_mul]
        congr 1
        dsimp [j, α]
        push_cast
        field_simp
      have hbound : |(j : ℝ)| ≤ (R : ℝ) + 1 / 2 := by
        rw [hje]
        calc
          _ ≤ (p : ℝ) * ε := mul_le_mul_of_nonneg_left hz hpR.le
          _ = _ := by dsimp [ε]; field_simp
      have hj : |j| ≤ (R : ℤ) := by
        by_contra! h'
        have hlarge : (R : ℤ) + 1 ≤ |j| := by omega
        have hlargeR : (R : ℝ) + 1 ≤ |(j : ℝ)| := by exact_mod_cast hlarge
        linarith
      have hi : |i| ≤ 3 * (L : ℤ) := by
        apply (mul_le_mul_iff_of_pos_right hp).mp
        calc
          |i| * p = |n - j * q| := by
            rw [← abs_of_pos hp, ← abs_mul]
            congr 1
            linarith only [hrepr]
          _ ≤ |n| + |j * q| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le n (-(j * q))
          _ ≤ N + (R : ℤ) * q := by
            rw [abs_mul, abs_of_pos hq]
            exact add_le_add hnabs (mul_le_mul_of_nonneg_right hj hq.le)
          _ ≤ (3 * (L : ℤ)) * p := by
            dsimp [N]
            linarith only [hdom]
      have hi' := abs_le.mp hi
      change n ∈ ((Icc (-1 : ℤ) 1).product P).image _
      apply mem_image.mpr
      by_cases hl : i < -(L : ℤ)
      · let i' := i + 2 * (L : ℤ)
        have hi'bound : |i'| ≤ (L : ℤ) := abs_le.mpr ⟨by dsimp [i']; omega, by dsimp [i']; omega⟩
        refine ⟨(-1, i' * p + j * q), mem_product.mpr ⟨show (-1 : ℤ) ∈ Icc (-1) 1 by decide,
          mem_progression_iff.mpr ⟨i', j, hi'bound, hj, rfl⟩⟩, ?_⟩
        dsimp [i']
        linear_combination hrepr
      · by_cases hh : (L : ℤ) < i
        · let i' := i - 2 * (L : ℤ)
          have hi'bound : |i'| ≤ (L : ℤ) := abs_le.mpr ⟨by dsimp [i']; omega, by dsimp [i']; omega⟩
          refine ⟨(1, i' * p + j * q), mem_product.mpr ⟨show (1 : ℤ) ∈ Icc (-1) 1 by decide,
            mem_progression_iff.mpr ⟨i', j, hi'bound, hj, rfl⟩⟩, ?_⟩
          dsimp [i']
          linear_combination hrepr
        · have hi'bound : |i| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          refine ⟨(0, i * p + j * q), mem_product.mpr ⟨show (0 : ℤ) ∈ Icc (-1) 1 by decide,
            mem_progression_iff.mpr ⟨i, j, hi'bound, hj, rfl⟩⟩, ?_⟩
          simpa only [zero_mul, add_zero] using hrepr
    refine (card_le_card hsub).trans ?_
    calc
      cover.card ≤ ((Icc (-1 : ℤ) 1).product P).card := card_image_le
      _ = (Icc (-1 : ℤ) 1).card * P.card := Finset.card_product _ _
      _ = 3 * P.card := by congr 1

theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  refine ⟨unrestricted_counterexamples, ?_⟩
  intro p q hp hq hc L R
  rcases le_total ((R : ℤ) * q) ((L : ℤ) * p) with h | h
  · exact primitive_ordered p q hp hq hc L R h
  · rw [bounded_progression_swap p q L R]
    exact primitive_ordered q p hq hp hc.symm R L h
