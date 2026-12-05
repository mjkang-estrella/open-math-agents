import OMAStatements.S_mo_89176

open OMA.S_mo_89176

namespace OMA.X_mo_89176

abbrev V := ℝ × ℝ × ℝ

def mass (x : V) : ℝ := |x.1| + |x.2.1| + |x.2.2|

lemma mass_nonneg (x : V) : 0 ≤ mass x := by
  unfold mass
  positivity

def plane : Submodule ℝ V where
  carrier := {x | x.1 + x.2.1 + x.2.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.1 + x.2.1 + x.2.2 = 0 at hx
    change y.1 + y.2.1 + y.2.2 = 0 at hy
    change x.1 + y.1 + (x.2.1 + y.2.1) + (x.2.2 + y.2.2) = 0
    linarith
  smul_mem' := by
    intro c x hx
    change x.1 + x.2.1 + x.2.2 = 0 at hx
    change c * x.1 + c * x.2.1 + c * x.2.2 = 0
    linear_combination c * hx

def form : plane →ₗ[ℝ] plane →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => 4 * (x.val.1 * y.val.1 - x.val.2.1 * y.val.2.1))
    (by intros; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by intros; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

lemma mass_ge (x : plane) :
    2 * |x.val.1| ≤ mass x.val ∧ 2 * |x.val.2.1| ≤ mass x.val := by
  have hx : x.val.1 + x.val.2.1 + x.val.2.2 = 0 := x.property
  have h1 : |x.val.1| ≤ |x.val.2.1| + |x.val.2.2| := by
    conv_lhs => rw [show x.val.1 = -(x.val.2.1 + x.val.2.2) by linarith, abs_neg]
    exact abs_add_le _ _
  have h2 : |x.val.2.1| ≤ |x.val.1| + |x.val.2.2| := by
    conv_lhs => rw [show x.val.2.1 = -(x.val.1 + x.val.2.2) by linarith, abs_neg]
    exact abs_add_le _ _
  unfold mass
  exact ⟨by linarith, by linarith⟩

lemma mass_ge_sum (x : plane) (h : 0 ≤ x.val.1 * x.val.2.1) :
    2 * (|x.val.1| + |x.val.2.1|) ≤ mass x.val := by
  have hx : x.val.1 + x.val.2.1 + x.val.2.2 = 0 := x.property
  have hs : |x.val.2.2| = |x.val.1 + x.val.2.1| := by
    conv_lhs => rw [show x.val.2.2 = -(x.val.1 + x.val.2.1) by linarith, abs_neg]
  unfold mass
  rw [hs]
  rcases mul_nonneg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    ring_nf
    exact le_rfl
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]
    ring_nf
    exact le_rfl

lemma dom (x y : plane) : form x y ≤ mass x.val * mass y.val := by
  obtain ⟨hx1, hx2⟩ := mass_ge x
  obtain ⟨hy1, hy2⟩ := mass_ge y
  have hx0 := mass_nonneg x.val
  have hy0 := mass_nonneg y.val
  have habs (a b : ℝ) (ha : 2 * |a| ≤ mass x.val) (hb : 2 * |b| ≤ mass y.val) :
      4 * |a * b| ≤ mass x.val * mass y.val := by
    rw [abs_mul]
    nlinarith only [mul_le_mul ha hb (by positivity) hx0]
  change 4 * (x.val.1 * y.val.1 - x.val.2.1 * y.val.2.1) ≤ _
  by_cases h1 : 0 ≤ x.val.1 * y.val.1
  · by_cases h2 : 0 ≤ x.val.2.1 * y.val.2.1
    · linarith [le_abs_self (x.val.1 * y.val.1), habs _ _ hx1 hy1]
    · have hs : 0 ≤ x.val.1 * x.val.2.1 ∨ 0 ≤ y.val.1 * y.val.2.1 ∨ x.val.1 * y.val.1 = 0 := by
        by_contra! hn
        have hprod : 0 < (x.val.1 * x.val.2.1) * (y.val.1 * y.val.2.1) :=
          mul_pos_of_neg_of_neg hn.1 hn.2.1
        have hneg := mul_neg_of_pos_of_neg (lt_of_le_of_ne h1 (Ne.symm hn.2.2)) (lt_of_not_ge h2)
        linarith [show (x.val.1 * x.val.2.1) * (y.val.1 * y.val.2.1) =
          (x.val.1 * y.val.1) * (x.val.2.1 * y.val.2.1) by ring]
      have hhx (h : 0 ≤ x.val.1 * x.val.2.1) :
          4 * (|x.val.1 * y.val.1| + |x.val.2.1 * y.val.2.1|) ≤ mass x.val * mass y.val := by
        rw [abs_mul, abs_mul]
        nlinarith only [mul_le_mul_of_nonneg_left hy1 (abs_nonneg x.val.1),
          mul_le_mul_of_nonneg_left hy2 (abs_nonneg x.val.2.1),
          mul_le_mul_of_nonneg_right (mass_ge_sum x h) hy0]
      have hhy (h : 0 ≤ y.val.1 * y.val.2.1) :
          4 * (|x.val.1 * y.val.1| + |x.val.2.1 * y.val.2.1|) ≤ mass x.val * mass y.val := by
        rw [abs_mul, abs_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hx1 (abs_nonneg y.val.1),
          mul_le_mul_of_nonneg_right hx2 (abs_nonneg y.val.2.1),
          mul_le_mul_of_nonneg_left (mass_ge_sum y h) hx0]
      rcases hs with h | h | h
      · linarith [hhx h, le_abs_self (x.val.1 * y.val.1), neg_le_abs (x.val.2.1 * y.val.2.1)]
      · linarith [hhy h, le_abs_self (x.val.1 * y.val.1), neg_le_abs (x.val.2.1 * y.val.2.1)]
      · linarith [habs _ _ hx2 hy2, neg_le_abs (x.val.2.1 * y.val.2.1)]
  · linarith [habs _ _ hx2 hy2, neg_le_abs (x.val.2.1 * y.val.2.1)]

end OMA.X_mo_89176

open OMA.X_mo_89176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_89176.main) := by
  intro h
  let S : V → V → ℝ := fun x y => mass x * mass y
  have hb : IsSymmetricBisublinear S := by
    constructor
    · intro x y
      exact mul_comm _ _
    · intro x y
      exact mul_nonneg (mass_nonneg x) (mass_nonneg y)
    · intro x y
      simp [S, mass]
    · intro c hc x y
      simp [S, mass, abs_mul, abs_of_nonneg hc]
      ring
    · intro x y z
      have hxy : mass (x + y) ≤ mass x + mass y := by
        unfold mass
        simp only [Prod.fst_add, Prod.snd_add]
        linarith [abs_add_le x.1 y.1, abs_add_le x.2.1 y.2.1, abs_add_le x.2.2 y.2.2]
      exact (mul_le_mul_of_nonneg_right hxy (mass_nonneg z)).trans_eq (add_mul ..)
  have hc : Continuous (fun p : V × V => S p.1 p.2) := by
    unfold S mass
    fun_prop
  have hs : ∀ u v : plane, form u v = form v u := by
    intro u v
    change 4 * (u.val.1 * v.val.1 - u.val.2.1 * v.val.2.1) =
      4 * (v.val.1 * u.val.1 - v.val.2.1 * u.val.2.1)
    ring
  have ht : Continuous (fun p : plane × plane => form p.1 p.2) := by
    change Continuous (fun p : plane × plane =>
      4 * (p.1.val.1 * p.2.val.1 - p.1.val.2.1 * p.2.val.2.1))
    fun_prop
  obtain ⟨B, hB, hdom⟩ := h V plane S hb hc form hs ht dom
  let e : V := (1, 0, 0)
  let f : V := (0, 1, 0)
  let g : V := (0, 0, 1)
  let u : plane := ⟨e - g, by change (1 : ℝ) - 0 + (0 - 0) + (0 - 1) = 0; norm_num⟩
  let v : plane := ⟨f - g, by change (0 : ℝ) - 0 + (1 - 0) + (0 - 1) = 0; norm_num⟩
  have hu : B (e - g) (e - g) = 4 := by
    rw [hB u u]
    change 4 * ((1 - 0 : ℝ) * (1 - 0) - (0 - 0) * (0 - 0)) = 4
    norm_num
  have hv : B (f - g) (f - g) = -4 := by
    rw [hB v v]
    change 4 * ((0 - 0 : ℝ) * (0 - 0) - (1 - 0) * (1 - 0)) = -4
    norm_num
  have hm (x y : V) (hx : mass x = 1) (hy : mass y = 1) :
      B x y ≤ 1 ∧ -1 ≤ B x y := by
    have hpos := hdom x y
    have hneg := hdom (-x) y
    have he : mass (-x) = mass x := by simp [mass]
    simp only [S, hx, hy, one_mul] at hpos
    simp only [S, he, hx, hy, one_mul, map_neg, LinearMap.neg_apply] at hneg
    exact ⟨hpos, by linarith⟩
  have hme : mass e = 1 := by norm_num [mass, e]
  have hmf : mass f = 1 := by norm_num [mass, f]
  have hmg : mass g = 1 := by norm_num [mass, g]
  simp only [map_sub, LinearMap.sub_apply] at hu hv
  linarith [(hm e e hme hme).1, (hm e g hme hmg).2, (hm g e hmg hme).2,
    (hm f f hmf hmf).2, (hm f g hmf hmg).1, (hm g f hmg hmf).1]
