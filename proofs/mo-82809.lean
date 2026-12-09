import OMAStatements.S_mo_82809

open Complex OMA.S_mo_82809
open scoped ComplexConjugate

private theorem conj_lattice_sum (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, conj (f z) = f (conj z)) :
    conj (∑' z : L.lattice, f z) = ∑' z : L.lattice, f z := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun z => ⟨conj z, hL z z.property⟩
      invFun := fun z => ⟨conj z, hL z z.property⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
  rw [Complex.conj_tsum]
  calc
    _ = ∑' z : L.lattice, f (e z) := tsum_congr fun z => hf z
    _ = _ := e.tsum_eq (fun z : L.lattice => f z)

private theorem mem_real {z : ℂ} (hz : conj z = z) : z ∈ Complex.ofRealHom.fieldRange := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
  exact RingHom.mem_fieldRange.mpr ⟨r, hr.symm⟩

private theorem g_real (L : PeriodPair) (hL : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (n : ℕ) :
    conj (L.G n) = L.G n := by
  exact conj_lattice_sum L hL (fun z => (z ^ n)⁻¹) (by simp)

private theorem x_real (L : PeriodPair) (hL : ∀ z ∈ L.lattice, conj z ∈ L.lattice) :
    conj (L.weierstrassP 1) = L.weierstrassP 1 := by
  exact conj_lattice_sum L hL (fun z => 1 / (1 - z) ^ 2 - 1 / z ^ 2) (by simp)

private theorem y_real (L : PeriodPair) (hL : ∀ z ∈ L.lattice, conj z ∈ L.lattice) :
    conj (L.derivWeierstrassP 1 / 2) = L.derivWeierstrassP 1 / 2 := by
  unfold PeriodPair.derivWeierstrassP
  have h := conj_lattice_sum L hL (fun z => 2 / (1 - z) ^ 3) (by simp [map_ofNat])
  simp only [map_div₀, map_neg, map_ofNat, h]

private theorem new_scale_mem (F : Subfield ℂ) {u c a : ℂ} (hu : u ≠ 0) (hc : c ≠ 0)
    (hs : u * c ∈ F) (n : ℕ) (ha : u ^ n * a ∈ F) : c⁻¹ ^ n * a ∈ F := by
  have hm := F.div_mem ha (F.pow_mem hs n)
  have hEq : u ^ n * a / (u * c) ^ n = c⁻¹ ^ n * a := by
    rw [mul_pow, inv_pow]
    field_simp [pow_ne_zero n hu, pow_ne_zero n hc]
  rwa [hEq] at hm

private theorem elliptic_scale (L : PeriodPair) {u v : ℂ} (hv : v ≠ 0)
    (he : (curve L u).IsElliptic) : (curve L v).IsElliptic := by
  have hdisc : (curve L v).Δ * u ^ 12 = (curve L u).Δ * v ^ 12 := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  intro h
  rw [h, zero_mul] at hdisc
  exact (mul_ne_zero (isUnit_iff_ne_zero.mp he.isUnit) (pow_ne_zero 12 hv)) hdisc.symm

private theorem mark_on_curve (L : PeriodPair) (h1 : (1 : ℂ) ∉ L.lattice) (v : ℂ) :
    (curve L v).toAffine.Equation (markX L v) (markY L v) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve, markX, markY]
  calc
    _ = v ^ 6 * (L.derivWeierstrassP 1 ^ 2 / 4) := by ring
    _ = _ := by rw [L.derivWeierstrassP_sq 1 h1]; ring

theorem OMA.solution : type_of% @OMA.S_mo_82809.main := by
  intro L F h1 hL hAut hF
  obtain ⟨u, hu, hEll, _, haF, hbF, hxF, hyF⟩ := hF
  let a := -L.g₂ / 4
  let b := -L.g₃ / 4
  let x := L.weierstrassP 1
  let y := L.derivWeierstrassP 1 / 2
  have hay : conj a = a := by simp [a, PeriodPair.g₂, g_real L hL, map_ofNat]
  have hby : conj b = b := by simp [b, PeriodPair.g₃, g_real L hL, map_ofNat]
  have hxy : conj x = x := x_real L hL
  have hyy : conj y = y := y_real L hL
  have hy : y ≠ 0 := by
    intro h
    have hfixed : markY L (-1) = markY L 1 := by
      change (-1 : ℂ) ^ 3 * y = 1 ^ 3 * y
      simp [h]
    have hneg := hAut (-1) (by norm_num) (by norm_num [curve]) (by norm_num [markX]) hfixed
    norm_num at hneg
  have hxa : x ≠ 0 ∨ a ≠ 0 := by
    by_contra! h
    let ω : ℂ := Complex.exp (2 * Real.pi * I / 3)
    have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hω6 : ω ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hω.pow_eq_one, one_pow]
    have heq := hAut ω (Complex.exp_ne_zero _) (by
      have ha : -L.g₂ / 4 = 0 := h.2
      simp [curve, ha, hω6]) (by
      have hx : L.weierstrassP 1 = 0 := h.1
      simp [markX, hx]) (by simp [markY, hω.pow_eq_one])
    have hdvd := hω.dvd_of_pow_eq_one (l := 1) (by simpa using heq)
    norm_num at hdvd
  change u ^ 4 * a ∈ F at haF
  change u ^ 6 * b ∈ F at hbF
  change u ^ 2 * x ∈ F at hxF
  change u ^ 3 * y ∈ F at hyF
  obtain ⟨c, hc, hcR, hs⟩ : ∃ c : ℂ, c ≠ 0 ∧ conj c = c ∧ u * c ∈ F := by
    rcases hxa with hx | ha
    · refine ⟨y / x, div_ne_zero hy hx, by simp [hyy, hxy], ?_⟩
      convert F.div_mem hyF hxF using 1
      field_simp [hu, hx]
    · refine ⟨a / y, div_ne_zero ha hy, by simp [hay, hyy], ?_⟩
      convert F.div_mem haF hyF using 1
      field_simp [hu, hy]
  let v := c⁻¹
  have hv : v ≠ 0 := inv_ne_zero hc
  have hvR : conj v = v := by simp [v, hcR]
  refine ⟨v, hv, elliptic_scale L hv hEll, mark_on_curve L h1 v, ?_, ?_, ?_, ?_⟩
  · refine ⟨new_scale_mem F hu hc hs 4 haF, mem_real ?_⟩
    change conj (v ^ 4 * a) = v ^ 4 * a
    simp [hvR, hay]
  · refine ⟨new_scale_mem F hu hc hs 6 hbF, mem_real ?_⟩
    change conj (v ^ 6 * b) = v ^ 6 * b
    simp [hvR, hby]
  · refine ⟨new_scale_mem F hu hc hs 2 hxF, mem_real ?_⟩
    change conj (v ^ 2 * x) = v ^ 2 * x
    simp [hvR, hxy]
  · refine ⟨new_scale_mem F hu hc hs 3 hyF, mem_real ?_⟩
    change conj (v ^ 3 * y) = v ^ 3 * y
    simp [hvR, hyy]
