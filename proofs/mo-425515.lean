import OMAStatements.S_mo_425515

open Finset OMA.S_mo_425515
open scoped ENNReal

private noncomputable def weight (p : ℝ) : ℝ := (1 / 2 : ℝ) ^ (1 / p)

private lemma weight_pos (p : ℝ) : 0 < weight p :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma weight_rpow {p : ℝ} (hp : 0 < p) : weight p ^ p = 1 / 2 := by
  rw [weight, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    div_mul_cancel₀ _ hp.ne', Real.rpow_one]

private lemma half_le_weight {p : ℝ} (hp : 1 < p) : (1 / 2 : ℝ) ≤ weight p := by
  have h : 1 / p ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  simpa only [weight, Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h)

private def head (D : ℕ) : Fin D ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

private def tail (D : ℕ) : Fin D ↪ ℕ :=
  ⟨fun i ↦ D + i.val, fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)⟩

private noncomputable def paired (p : ℝ) {D : ℕ} (i : Fin D) : SequenceSpace p :=
  lp.single (ENNReal.ofReal p) (head D i) (weight p) +
    lp.single (ENNReal.ofReal p) (tail D i) (weight p)

private lemma paired_head (p : ℝ) {D : ℕ} (i j : Fin D) :
    paired p j (head D i) = if i = j then weight p else 0 := by
  have hcross : head D i ≠ tail D j := by
    change i.val ≠ D + j.val
    omega
  simp only [paired, lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hcross, add_zero]
  by_cases hij : i = j
  · subst j
    rw [lp.single_apply_self, if_pos rfl]
  · rw [lp.single_apply_ne _ _ _ (fun h ↦ hij ((head D).injective h)), if_neg hij]

private lemma paired_tail (p : ℝ) {D : ℕ} (i j : Fin D) :
    paired p j (tail D i) = if i = j then weight p else 0 := by
  have hcross : tail D i ≠ head D j := by
    change D + i.val ≠ j.val
    omega
  simp only [paired, lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hcross, zero_add]
  by_cases hij : i = j
  · subst j
    rw [lp.single_apply_self, if_pos rfl]
  · rw [lp.single_apply_ne _ _ _ (fun h ↦ hij ((tail D).injective h)), if_neg hij]

private lemma paired_sum_apply {p : ℝ} {D : ℕ} (e : Fin D ↪ ℕ)
    (he : ∀ i j : Fin D, paired p j (e i) = if i = j then weight p else 0)
    (a : Fin D → ℝ) (I : Finset (Fin D)) (i : Fin D) (hi : i ∈ I) :
    (∑ j ∈ I, a j • paired p j) (e i) = a i * weight p := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [lp.coeFn_smul, he, smul_eq_mul]
  · intro j _ hj
    simp [lp.coeFn_smul, he, Ne.symm hj]

private lemma abs_mul_weight_rpow {p a : ℝ} (hp : 0 < p) :
    |a * weight p| ^ p = |a| ^ p * (1 / 2) := by
  rw [abs_mul, abs_of_pos (weight_pos p), Real.mul_rpow (abs_nonneg _) (weight_pos p).le,
    weight_rpow hp]

private lemma paired_isometry {p : ℝ} (hp : 0 < p) {D : ℕ} (a : Fin D → ℝ) :
    ‖∑ i : Fin D, a i • paired p i‖ ^ p = ∑ i : Fin D, |a i| ^ p := by
  have hp' : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  let H : Finset ℕ := univ.map (head D)
  let T : Finset ℕ := univ.map (tail D)
  have hDisjoint : Disjoint H T := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hm
    rcases Finset.mem_map.mp hn with ⟨i, _, hi⟩
    rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
    change i.val = n at hi
    change D + j.val = n at hj
    omega
  have hNorm := lp.norm_rpow_eq_tsum (show 0 < (ENNReal.ofReal p).toReal by rwa [hp'])
    (∑ i : Fin D, a i • paired p i)
  rw [hp'] at hNorm
  rw [hNorm]
  rw [tsum_eq_sum (s := H ∪ T)]
  · rw [sum_union hDisjoint]
    change (∑ i ∈ univ.map (head D), _) + (∑ i ∈ univ.map (tail D), _) = _
    simp only [sum_map, paired_sum_apply (head D) (paired_head p) a univ _ (mem_univ _),
      paired_sum_apply (tail D) (paired_tail p) a univ _ (mem_univ _), Real.norm_eq_abs,
      abs_mul_weight_rpow hp, ← Finset.sum_mul]
    ring
  · intro n hn
    have hZero (i : Fin D) : paired p i n = 0 := by
      have hh : n ≠ head D i := fun h ↦ hn (mem_union.mpr (Or.inl
        (mem_map.mpr ⟨i, mem_univ _, h.symm⟩)))
      have ht : n ≠ tail D i := fun h ↦ hn (mem_union.mpr (Or.inr
        (mem_map.mpr ⟨i, mem_univ _, h.symm⟩)))
      simp only [paired, lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hh,
        lp.single_apply_ne _ _ _ ht, add_zero]
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp [lp.coeFn_smul, hZero, Real.zero_rpow hp.ne']

private lemma error_on_half {p : ℝ} (hp : 0 < p) {D : ℕ}
    (e : Fin D ↪ ℕ) (a : Fin D → ℝ) (I : Finset (Fin D)) (y z : SequenceSpace p)
    (hCoeff : (∑ i ∈ I, |a i| ^ p) = 1)
    (hY : ∀ i ∈ I, y (e i) = a i * weight p) (hZ : ∀ i ∈ I, z (e i) = 0) :
    weight p ≤ ‖y - z‖ := by
  have hp' : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hSum := lp.sum_rpow_le_norm_rpow
    (show 0 < (ENNReal.ofReal p).toReal by rwa [hp']) (y - z) (I.map e)
  rw [hp', sum_map] at hSum
  have hCalc : (∑ i ∈ I, ‖(y - z) (e i)‖ ^ p) = 1 / 2 := by
    calc
      _ = ∑ i ∈ I, |a i| ^ p * (1 / 2) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, hY i hi, hZ i hi, sub_zero, Real.norm_eq_abs,
          abs_mul_weight_rpow hp]
      _ = _ := by rw [← sum_mul, hCoeff, one_mul]
  rw [hCalc, ← weight_rpow hp] at hSum
  exact (Real.rpow_le_rpow_iff (weight_pos p).le (lp.norm_nonneg' _) hp).mp hSum

theorem OMA.solution : type_of% @OMA.S_mo_425515.main := by
  intro p hp D
  have hp₀ : 0 < p := by linarith
  refine ⟨paired p, paired_isometry hp₀, ?_⟩
  rintro ⟨r, t, a, z₀, z₁, _, _, _, hA, hB, _, _, _, _, hOrder, hError⟩
  have hHalf := half_le_weight hp
  by_cases hz₀ : ∀ i ∈ blockIndices D 0 r, z₀ (tail D i) = 0
  · have hDist := error_on_half hp₀ (tail D) a (blockIndices D 0 r) _ z₀ hA
      (paired_sum_apply (tail D) (paired_tail p) a (blockIndices D 0 r)) hz₀
    have hOther := lp.norm_nonneg' ((∑ i ∈ blockIndices D r t, a i • paired p i) - z₁)
    linarith
  · push Not at hz₀
    obtain ⟨i, _, hi⟩ := hz₀
    have hz₁ (j : Fin D) (_ : j ∈ blockIndices D r t) : z₁ (head D j) = 0 := by
      by_contra h
      have hOrd := hOrder (tail D i) (head D j) hi h
      change D + i.val < j.val at hOrd
      omega
    have hDist := error_on_half hp₀ (head D) a (blockIndices D r t) _ z₁ hB
      (paired_sum_apply (head D) (paired_head p) a (blockIndices D r t)) hz₁
    have hOther := lp.norm_nonneg' ((∑ i ∈ blockIndices D 0 r, a i • paired p i) - z₀)
    linarith
