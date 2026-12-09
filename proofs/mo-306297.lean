import OMAStatements.S_mo_306297

open OMA.S_mo_306297 NumberField NumberField.hermiteTheorem Ideal UniqueFactorizationMonoid
open scoped nonZeroDivisors
open scoped BigOperators

variable (L : Type*) [Field L] [NumberField L]

private theorem two_pow_factor_count_le_norm (J : Ideal (𝓞 L)) (hJ : J ≠ 0) :
    2 ^ (normalizedFactors J).card ≤ J.absNorm := by
  have htwo (P : Ideal (𝓞 L)) (hP : P ∈ normalizedFactors J) : 2 ≤ P.absNorm := by
    have hp := prime_of_normalized_factor P hP
    have h₀ : P.absNorm ≠ 0 := by
      exact fun h => hp.ne_zero (absNorm_eq_zero_iff.mp h)
    have h₁ : P.absNorm ≠ 1 := by
      intro h
      exact hp.not_isUnit (by simp [absNorm_eq_one_iff.mp h])
    omega
  calc
    _ = ((normalizedFactors J).map (fun _ => (2 : ℕ))).prod := by
      simp [Multiset.map_const', Multiset.prod_replicate]
    _ ≤ ((normalizedFactors J).map (fun I => I.absNorm)).prod :=
      Multiset.prod_map_le_prod_map _ _ htwo
    _ = _ := by
      rw [← map_multiset_prod absNorm, Ideal.prod_normalizedFactors_eq_self hJ]

private theorem divisor_card_le (J : Ideal (𝓞 L)) (hJ : J ≠ 0) :
    Nat.card {I : Ideal (𝓞 L) // I ∣ J} ≤ J.absNorm := by
  classical
  let f : {I : Ideal (𝓞 L) // I ∣ J} → ↑(normalizedFactors J).powerset.toFinset :=
    fun I => ⟨normalizedFactors I.1, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
      ((dvd_iff_normalizedFactors_le_normalizedFactors
        (by intro h; exact hJ (zero_dvd_iff.mp (h ▸ I.2))) hJ).mp I.2))⟩
  have hf : Function.Injective f := by
    intro I J' h
    have hI : I.1 ≠ 0 := by intro hz; exact hJ (zero_dvd_iff.mp (hz ▸ I.2))
    have hJ' : J'.1 ≠ 0 := by intro hz; exact hJ (zero_dvd_iff.mp (hz ▸ J'.2))
    have h' : normalizedFactors I.1 = normalizedFactors J'.1 := congrArg Subtype.val h
    apply Subtype.ext
    rw [← Ideal.prod_normalizedFactors_eq_self hI, h', Ideal.prod_normalizedFactors_eq_self hJ']
  calc
    _ ≤ Nat.card ↑(normalizedFactors J).powerset.toFinset := Nat.card_le_card_of_injective _ hf
    _ ≤ (normalizedFactors J).powerset.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (normalizedFactors J).powerset.toFinset_card_le
    _ = _ := (normalizedFactors J).card_powerset
    _ ≤ _ := two_pow_factor_count_le_norm L J hJ

private noncomputable abbrev width (D : ℕ) : ℕ := max 1 ⌈(boundOfDiscBdd D : ℝ)⌉₊

private theorem minkowski_le_width {D : ℕ} (hdisc : |discr L| ≤ D) :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces L *
        ((Module.finrank ℚ L).factorial / (Module.finrank ℚ L : ℝ) ^ Module.finrank ℚ L *
          Real.sqrt |(discr L : ℝ)|) ≤ width D := by
  have hdegree := rank_le_rankOfDiscrBdd hdisc
  have hplace : InfinitePlace.nrComplexPlaces L ≤ Module.finrank ℚ L := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  have hfact : ((Module.finrank ℚ L).factorial : ℝ) /
      (Module.finrank ℚ L : ℝ) ^ Module.finrank ℚ L ≤ 1 := by
    have hpos : 0 < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    apply (div_le_iff₀ (pow_pos hpos _)).mpr
    simpa using (show ((Module.finrank ℚ L).factorial : ℝ) ≤
      ((Module.finrank ℚ L ^ Module.finrank ℚ L : ℕ) : ℝ) by exact_mod_cast Nat.factorial_le_pow _)
  have hπ : (4 / Real.pi : ℝ) ≤ 2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_three]
  have hD : |(discr L : ℝ)| ≤ D := by exact_mod_cast hdisc
  have hcast : (boundOfDiscBdd D : ℝ) = Real.sqrt D * 2 ^ rankOfDiscrBdd D + 1 := by
    simp [boundOfDiscBdd]
  calc
    _ ≤ 2 ^ rankOfDiscrBdd D * (1 * Real.sqrt D) := by
      gcongr
      calc
        _ ≤ (2 : ℝ) ^ InfinitePlace.nrComplexPlaces L := by gcongr
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hplace.trans hdegree)
    _ ≤ (boundOfDiscBdd D : ℝ) := by rw [hcast, one_mul, mul_comm]; linarith
    _ ≤ ⌈(boundOfDiscBdd D : ℝ)⌉₊ := Nat.le_ceil _
    _ ≤ width D := by exact_mod_cast le_max_right 1 ⌈(boundOfDiscBdd D : ℝ)⌉₊


private theorem class_card_le {D : ℕ} (hdisc : |discr L| ≤ D) :
    Nat.card (ClassGroup (𝓞 L)) ≤ classBound D := by
  classical
  let W := width D
  let R := rankOfDiscrBdd D
  let J (i : Fin W) : Ideal (𝓞 L) := Ideal.span {((i.val + 1 : ℕ) : 𝓞 L)}
  let Divisors (i : Fin W) := {I : Ideal (𝓞 L) // I ∣ J i}
  have J_ne (i : Fin W) : J i ≠ 0 := by
    change Ideal.span {((i.val + 1 : ℕ) : 𝓞 L)} ≠ ⊥
    exact fun h => (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (Ideal.span_singleton_eq_bot.mp h)
  let : ∀ i, Fintype (Divisors i) := fun i => fintypeSubtypeDvd (J i) (J_ne i)
  have divisor_le (i : Fin W) : Nat.card (Divisors i) ≤ W ^ R := by
    calc
      _ ≤ (J i).absNorm := divisor_card_le L (J i) (J_ne i)
      _ = (i.val + 1) ^ Module.finrank ℤ (𝓞 L) := Ideal.absNorm_span_natCast _
      _ ≤ W ^ R := by
        rw [RingOfIntegers.rank]
        exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt i.isLt) _).trans
          (Nat.pow_le_pow_right (le_max_left 1 _) (rank_le_rankOfDiscrBdd hdisc))
  choose rep rep_class rep_norm using
    (fun C : ClassGroup (𝓞 L) => exists_ideal_in_class_of_norm_le C)
  let norm (C : ClassGroup (𝓞 L)) : ℕ := (rep C : Ideal (𝓞 L)).absNorm
  have norm_pos (C : ClassGroup (𝓞 L)) : 0 < norm C := absNorm_pos_of_nonZeroDivisors (rep C)
  have norm_le (C : ClassGroup (𝓞 L)) : norm C ≤ W := by
    exact_mod_cast (rep_norm C).trans (minkowski_le_width L hdisc)
  let idx (C : ClassGroup (𝓞 L)) : Fin W :=
    ⟨norm C - 1, by have := norm_pos C; have := norm_le C; omega⟩
  let f (C : ClassGroup (𝓞 L)) : Sigma Divisors :=
    ⟨idx C, (rep C : Ideal (𝓞 L)), by
      have heq : (idx C).val + 1 = norm C := by
        change norm C - 1 + 1 = _
        have := norm_pos C
        omega
      apply Ideal.dvd_iff_le.mpr
      dsimp [J]
      rw [heq]
      exact Ideal.span_singleton_absNorm_le _⟩
  have hf : Function.Injective f := by
    intro C E h
    have hrep : rep C = rep E :=
      Subtype.ext (congrArg (fun s : Sigma Divisors => s.2.1) h)
    rw [← rep_class C, ← rep_class E, hrep]
  calc
    _ ≤ Nat.card (Sigma Divisors) := Nat.card_le_card_of_injective f hf
    _ = ∑ i : Fin W, Nat.card (Divisors i) := Nat.card_sigma
    _ ≤ ∑ _ : Fin W, W ^ R := Finset.sum_le_sum fun i _ => divisor_le i
    _ = classBound D := by
      change (∑ _ : Fin W, W ^ R) = W ^ (R + 1)
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, pow_succ]
      exact Nat.mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_306297.main := by
  intro L _ _ S _ p n D _ hrank hsize
  by_contra! hD
  have hdisc : |discr L| ≤ D := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hD
  have hq₁ : Nat.card (SClass L S) ≤ Nat.card (ClassGroup (𝓞 L)) :=
    Nat.card_le_card_of_surjective (QuotientGroup.mk' (removedClasses L S)) QuotientGroup.mk_surjective
  have hq₂ : Nat.card (SClass L S ⧸ (powMonoidHom (α := SClass L S) p).range) ≤
      Nat.card (SClass L S) :=
    Nat.card_le_card_of_surjective (QuotientGroup.mk' _) QuotientGroup.mk_surjective
  exact (not_le_of_gt hsize) (hrank.trans (hq₂.trans (hq₁.trans (class_card_le L hdisc))))
