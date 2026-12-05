import OMAStatements.S_mo_79378

namespace OMA.X_mo_79378

open Set Metric MeasureTheory
open scoped Pointwise ENNReal

private theorem expand_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hconv : Convex ℝ K) {r t q : ℝ} (hball : ball 0 r ⊆ K)
    (ht : 0 < t) (hq : 0 ≤ q) {x y : E} (hx : x ∈ K) (hy : dist y (q • x) < t * r) :
    y ∈ (q + t) • K := by
  let z := t⁻¹ • (y - q • x)
  have hz : z ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul,
      div_lt_iff₀ ht]
    simpa only [dist_eq_norm, mul_comm t r] using hy
  rw [hconv.add_smul hq ht.le]
  refine ⟨q • x, ⟨x, hx, rfl⟩, t • z, ⟨z, hball hz, rfl⟩, ?_⟩
  dsimp only [z]
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]

end OMA.X_mo_79378

open Set Metric MeasureTheory OMA.X_mo_79378 in
open scoped Pointwise ENNReal in
set_option maxHeartbeats 2200000 in
theorem OMA.solution : type_of% @OMA.S_mo_79378.main := by
  intro E ι _ _ _ _ _ μ _ K C P I r δ v hK hconv hr hball hv hmeas hvol hdisj hcover hdiam hP hI n
  classical
  let U (J : Finset ι) := ⋃ i ∈ J, C i
  have hvol' (i : ι) : μ (C i) = ENNReal.ofReal v := by
    rw [← (hvol i).2, measureReal_def, ENNReal.ofReal_toReal (hvol i).1]
  have hU (J : Finset ι) : μ (U J) = (J.card : ℝ≥0∞) * ENNReal.ofReal v := by
    unfold U
    rw [measure_biUnion_finset₀ (fun i _ j _ hij => hdisj hij)
      (fun i _ => (hmeas i).nullMeasurableSet)]
    simp [hvol', nsmul_eq_mul]
  have hUf (J : Finset ι) : μ (U J) ≠ ∞ := by
    rw [hU]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hUr (J : Finset ι) : μ.real (U J) = (J.card : ℝ) * v := by
    rw [measureReal_def, hU, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hv.le]
  have hKp : 0 < μ.real K :=
    ENNReal.toReal_pos ((measure_ball_pos μ (0 : E) hr).trans_le (measure_mono hball)).ne'
      hK.measure_lt_top.ne
  have hscale (q : ℝ) (hq : 0 ≤ q) : μ.real (q • K) = q ^ n * μ.real K := by
    rw [measureReal_def, μ.addHaar_smul_of_nonneg hq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hq _)]
    rfl
  have hcompact (q : ℝ) : IsCompact (q • K) := hK.image (continuous_const_smul q)
  have hshell (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hδ : δ < t * r) :
      0 < I.card ∧ (P.card : ℝ) * (1 - t) ^ n ≤
        (I.card : ℝ) * ((1 + t) ^ n - (1 - t) ^ n) := by
    let L := (1 - t) • K
    let H := (1 + t) • K
    have hD : 0 < t * r := mul_pos ht hr
    have hLball {x : E} (hx : x ∈ L) : ball x (t * r) ⊆ K := by
      obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hx
      intro y hy
      have he := expand_near hconv hball ht (sub_nonneg.mpr ht₁.le) hz hy
      rwa [sub_add_cancel, one_smul] at he
    have hLK : L ⊆ K := fun _ hx => hLball hx (mem_ball_self hD)
    have hKH : K ⊆ H := fun x hx => hconv.mem_smul_of_zero_mem
      (hball (mem_ball_self hr)) hx (le_add_of_nonneg_right ht.le)
    have hLI : L ⊆ U I := by
      intro x hx
      obtain ⟨i, hi⟩ := hcover x (hLK hx)
      have him : i ∈ I := (hI i).mpr fun y hy =>
        hLball hx ((hdiam i y hy x hi).trans_lt hδ)
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨him, hi⟩⟩
    have hPH : U P ⊆ H \ L := by
      intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨hiP, hyC⟩ := mem_iUnion.mp hi
      obtain ⟨x, hxC, hxF⟩ := (hP i).mp hiP
      constructor
      · have hxK : x ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hxF
        apply expand_near hconv hball ht zero_le_one hxK
        rw [one_smul]
        exact (hdiam i y hyC x hxC).trans_lt hδ
      · intro hyL
        have hxint : x ∈ interior K :=
          interior_maximal (hLball hyL) isOpen_ball ((hdiam i x hxC y hyC).trans_lt hδ)
        exact hxF.2 hxint
    have hLr : μ.real L = (1 - t) ^ n * μ.real K := hscale _ (sub_nonneg.mpr ht₁.le)
    have hHr : μ.real H = (1 + t) ^ n * μ.real K := hscale _ (by positivity)
    have hIv : (1 - t) ^ n * μ.real K ≤ (I.card : ℝ) * v := by
      rw [← hLr, ← hUr I]
      exact measureReal_mono hLI (hUf I)
    have hPv : (P.card : ℝ) * v ≤ ((1 + t) ^ n - (1 - t) ^ n) * μ.real K := by
      rw [← hUr P, sub_mul, ← hHr, ← hLr,
        ← measureReal_sdiff (hLK.trans hKH) (hcompact _).isClosed.measurableSet (hcompact _).measure_lt_top.ne]
      exact measureReal_mono hPH (measure_ne_top_of_subset sdiff_subset (hcompact _).measure_lt_top.ne)
    have hA : 0 < (1 - t) ^ n := pow_pos (sub_pos.mpr ht₁) _
    have hB : 0 ≤ (1 + t) ^ n - (1 - t) ^ n :=
      sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ht₁.le) (by linarith) _)
    constructor
    · by_contra! hn
      have h0 : I.card = 0 := Nat.eq_zero_of_le_zero hn
      rw [h0, Nat.cast_zero, zero_mul] at hIv
      exact (mul_pos hA hKp).not_ge hIv
    · apply le_of_mul_le_mul_right ?_ hv
      calc
        _ = ((P.card : ℝ) * v) * (1 - t) ^ n := by ring
        _ ≤ (((1 + t) ^ n - (1 - t) ^ n) * μ.real K) * (1 - t) ^ n :=
          mul_le_mul_of_nonneg_right hPv hA.le
        _ = ((1 + t) ^ n - (1 - t) ^ n) * ((1 - t) ^ n * μ.real K) := by ring
        _ ≤ ((1 + t) ^ n - (1 - t) ^ n) * ((I.card : ℝ) * v) :=
          mul_le_mul_of_nonneg_left hIv hB
        _ = _ := by ring
  refine ⟨hshell, fun hn hδ => ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let t := 1 / (4 * (n : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := (div_lt_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mpr (by linarith)
  have hδt : δ < t * r := by
    apply hδ.trans_lt
    change r / (8 * (n : ℝ)) < (1 / (4 * (n : ℝ))) * r
    rw [div_mul_eq_mul_div, one_mul]
    exact div_lt_div_of_pos_left hr (by positivity) (by linarith)
  have htN : (n : ℝ) * t = 1 / 4 := by dsimp [t]; field_simp
  have hbase : 3 / 4 ≤ (1 - t) ^ n := by
    have h := one_add_mul_le_pow (show -2 ≤ -t by linarith) n
    rw [mul_neg, htN] at h
    linarith [show (1 + -t) ^ n = (1 - t) ^ n by rw [sub_eq_add_neg]]
  have hpow : (1 + t) ^ n ≤ ((1 - t) ^ n)⁻¹ := by
    rw [← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (sub_pos.mpr ht₁)).mpr (by nlinarith [sq_nonneg t])) _
  have h₄ : (1 + t) ^ n ≤ 4 / 3 :=
    hpow.trans (by
      have he := (inv_le_inv₀ (pow_pos (sub_pos.mpr ht₁) n)
        (by norm_num : (0 : ℝ) < 3 / 4)).mpr hbase
      convert he using 1 <;> norm_num)
  have hB : (1 + t) ^ n - (1 - t) ^ n ≤ (1 - t) ^ n := by linarith
  have h := (hshell t ht ht₁ hδt).2.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  exact_mod_cast (le_of_mul_le_mul_right h (pow_pos (sub_pos.mpr ht₁) _) : (P.card : ℝ) ≤ I.card)
