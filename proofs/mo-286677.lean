import OMAStatements.S_mo_286677

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_286677.main := by
  intro L _ _ br b hmet ht
  have hanti (hd : ∀ x, b x x = 0) (x y : L) : b y x = -b x y := by
    have h := hd (x+y)
    simp only [map_add, LinearMap.add_apply, hd, zero_add, add_zero] at h
    exact (eq_neg_of_add_eq_zero_left h)
  have hcrit :
      (∀ x, b x x = 0) ↔ ∀ x y z, ⟪br x y, z⟫_ℝ + ⟪y, br x z⟫_ℝ = 0 := by
    constructor
    · intro hd x y z
      rw [← ht, ← ht, hanti hd x y, hanti hd x z]
      simp only [sub_neg_eq_add, inner_add_left, inner_add_right]
      linarith [hmet x y z]
    · intro hb x
      have h0 : br x x = 0 := by rw [← ht, sub_self]
      have hz (z : L) : ⟪b x x, z⟫_ℝ = 0 := by
        have hh := hb x x z
        rw [h0, inner_zero_left, zero_add, ← ht, inner_sub_right] at hh
        have hr := hmet z x x
        rw [real_inner_comm x (b z x)] at hr
        linarith [hmet x x z]
      exact inner_self_eq_zero.mp (hz (b x x))
  refine ⟨hcrit, ?_⟩
  constructor
  · intro h x y
    rw [← ht, h, h, sub_self]
  · intro hb x y
    have hd : ∀ x, b x x = 0 := hcrit.mpr (by simp [hb])
    have hs := ht x y
    rw [hb, hanti hd x y, sub_neg_eq_add, ← two_smul ℝ] at hs
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
