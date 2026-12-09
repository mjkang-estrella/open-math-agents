import OMAStatements.S_mo_337777

open OMA.S_mo_337777 Polynomial UniqueFactorizationMonoid

section Model

variable {Base : Type} [Field Base] {p : ℕ}

private noncomputable abbrev T : K Base := algebraMap (A Base) (K Base) PowerSeries.X

private theorem T_ne_zero : (T : K Base) ≠ 0 :=
  by simpa only [map_zero] using
    (IsFractionRing.injective (A Base) (K Base)).ne (PowerSeries.X_ne_zero (R := Base))

private theorem prime_char_K [Fact p.Prime] [CharP Base p] : CharP (K Base) p :=
  CharP.of_ringHom_of_ne_zero
    ((algebraMap (A Base) (K Base)).comp PowerSeries.C) p (Fact.out : p.Prime).ne_zero

private theorem prime_char_B [Fact p.Prime] [CharP Base p] : CharP (B Base p) p :=
  CharP.of_ringHom_of_ne_zero
    ((algebraMap (A Base) (B Base p)).comp PowerSeries.C) p (Fact.out : p.Prime).ne_zero

private theorem F_derivative [Fact p.Prime] [CharP Base p] :
    (F Base p).derivative = X ^ (p ^ 2) := by
  let _ := prime_char_K (Base := Base) (p := p)
  have hk : ((p ^ 2 : ℕ) : K Base) = 0 :=
    (CharP.cast_eq_zero_iff (K Base) p _).2 (dvd_pow (dvd_refl p) (by decide))
  unfold F
  rw [derivative_sub, derivative_mul, derivative_pow]
  simp [hk]

private theorem F_separable [Fact p.Prime] [CharP Base p] : (F Base p).Separable := by
  rw [Polynomial.separable_def, F_derivative]
  refine ⟨-C (T : K Base)⁻¹, C (T : K Base)⁻¹ * (X - 1), ?_⟩
  calc
    _ = C ((T : K Base)⁻¹ * T) := by unfold F; rw [map_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ T_ne_zero, map_one]

private theorem product_degree {R : Type*} [CommRing R] [Nontrivial R] (q : ℕ) :
    (X ^ q * (X - 1) : R[X]).natDegree = q + 1 := by
  have hx : (X - (1 : R[X])).Monic := by simpa using monic_X_sub_C (1 : R)
  rw [(monic_X.pow q).natDegree_mul hx]
  simp [show (X - (1 : R[X])).natDegree = 1 by simpa using (natDegree_X_sub_C (1 : R))]

private theorem monic_model {R : Type*} [CommRing R] [Nontrivial R] (q : ℕ) (t : R) :
    Monic (X ^ q * (X - 1) - C t) := by
  have hx : (X - (1 : R[X])).Monic := by simpa using monic_X_sub_C (1 : R)
  have hm := (monic_X.pow q).mul hx
  apply hm.sub_of_left
  calc
    (C t).degree ≤ 0 := degree_C_le
    _ < _ := by rw [degree_eq_natDegree hm.ne_zero, product_degree]; positivity

private theorem F_degree : (F Base p).natDegree = p^2+1 := by
  unfold F
  rw [natDegree_sub_eq_left_of_natDegree_lt, product_degree]
  simp [product_degree]

private noncomputable def polynomialA : (A Base)[X] :=
  X ^ (p ^ 2) * (X - 1) - C PowerSeries.X

private noncomputable def polynomialB : (B Base p)[X] :=
  X ^ (p ^ 2) * (X - 1) - C (algebraMap (A Base) (B Base p) PowerSeries.X)

private noncomputable def polynomialL : (L Base p)[X] :=
  (F Base p).map (algebraMap (K Base) (L Base p))

private theorem polynomialL_map_A : (polynomialL (Base := Base) (p := p)) =
    (polynomialA (Base := Base) (p := p)).map (algebraMap (A Base) (L Base p)) := by
  simp [polynomialL, polynomialA, F,
    IsScalarTower.algebraMap_apply (A Base) (K Base) (L Base p)]

private theorem polynomialL_map_B : (polynomialL (Base := Base) (p := p)) =
    (polynomialB (Base := Base) (p := p)).map (algebraMap (B Base p) (L Base p)) := by
  rw [polynomialL_map_A]
  rw [polynomialA, polynomialB]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_C]
  rw [IsScalarTower.algebraMap_apply (A Base) (B Base p) (L Base p)]

private theorem integral_root {r : L Base p} (hr : (polynomialL (Base := Base) (p := p)).eval r = 0) :
    IsIntegral (A Base) r := by
  refine ⟨polynomialA (p := p), monic_model _ _, ?_⟩
  rwa [← eval_map, ← polynomialL_map_A]

private theorem polynomialB_splits : (polynomialB (Base := Base) (p := p)).Splits := by
  have hinj : Function.Injective (algebraMap (B Base p) (L Base p)) := Subtype.val_injective
  apply Splits.of_splits_map_of_injective
    (f := polynomialB (Base := Base) (p := p)) (i := algebraMap (B Base p) (L Base p)) hinj
  · rw [← polynomialL_map_B (Base := Base) (p := p)]
    exact SplittingField.splits (F Base p)
  · rw [← polynomialL_map_B]
    intro r hr
    exact ⟨⟨r, integral_root (isRoot_of_mem_roots hr)⟩, rfl⟩

private theorem polynomialB_nodup [Fact p.Prime] [CharP Base p] :
    (polynomialB (Base := Base) (p := p)).roots.Nodup := by
  have h := polynomialB_splits (Base := Base) (p := p)
  have hinj : Function.Injective (algebraMap (B Base p) (L Base p)) := Subtype.val_injective
  have hn : (polynomialL (Base := Base) (p := p)).roots.Nodup := by
    unfold polynomialL
    exact Polynomial.nodup_roots
      ((separable_map (algebraMap (K Base) (L Base p))).mpr (F_separable (Base := Base) (p := p)))
  rw [polynomialL_map_B, h.roots_map_of_injective hinj] at hn
  exact Multiset.Nodup.of_map _ hn


private theorem q_ge_four [Fact p.Prime] : 4 ≤ p^2 :=
  Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2

private theorem reduced_polynomial {P : Ideal (B Base p)}
    (hT : algebraMap (A Base) (B Base p) PowerSeries.X ∈ P) :
    (polynomialB (Base := Base) (p := p)).map (Ideal.Quotient.mk P) = X^(p^2)*(X-1) := by
  rw [polynomialB]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hT, map_zero, sub_zero]

private theorem pair_small_roots [Fact p.Prime] [CharP Base p]
    {P : Ideal (B Base p)} [P.IsPrime] (hT : algebraMap (A Base) (B Base p) PowerSeries.X ∈ P) :
    ∃ x y : B Base p, x ≠ y ∧ x ∈ P ∧ y ∈ P ∧
      x ^ (p^2) * (x-1) = algebraMap (A Base) (B Base p) PowerSeries.X ∧
      y ^ (p^2) * (y-1) = algebraMap (A Base) (B Base p) PowerSeries.X := by
  classical
  let _ : IsDomain (B Base p ⧸ P) := Ideal.Quotient.isDomain P
  let _ : Nontrivial (B Base p ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr (‹P.IsPrime›.ne_top)
  let f := polynomialB (Base := Base) (p := p)
  let s := f.roots.filter (fun x => 0 = Ideal.Quotient.mk P x)
  have hm : f.Monic := monic_model _ _
  have hs : f.Splits := polynomialB_splits
  have hmap := hs.roots_map_of_ne_zero (φ := Ideal.Quotient.mk P) (hm.map _).ne_zero
  have hq : (f.map (Ideal.Quotient.mk P)).roots =
      p^2 • ({0} : Multiset (B Base p ⧸ P)) + {1} := by
    change ((polynomialB (Base := Base) (p := p)).map (Ideal.Quotient.mk P)).roots = _
    rw [reduced_polynomial hT, show (X - 1 : (B Base p ⧸ P)[X]) = X - C 1 by rw [map_one],
      roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)),
      roots_X_pow, roots_X_sub_C]
  have hcard : s.card = p^2 := by
    calc
      s.card = (f.roots.map (Ideal.Quotient.mk P)).count 0 := (Multiset.count_map (Ideal.Quotient.mk P) f.roots (0 : B Base p ⧸ P)).symm
      _ = p^2 := by rw [← hmap, hq]; simp [Multiset.count_nsmul]
  have hs4 := q_ge_four (p := p)
  obtain ⟨x,u,hxs,hu⟩ := Multiset.card_eq_succ_iff.mp
    (show s.card = s.card-1+1 by omega)
  obtain ⟨y,v,hyu,hv⟩ := Multiset.card_eq_succ_iff.mp
    (show u.card = u.card-1+1 by omega)
  have hND : s.Nodup := (polynomialB_nodup (Base := Base) (p := p)).filter _
  rw [← hxs, ← hyu, Multiset.nodup_cons] at hND
  have hxy : x ≠ y := fun he => hND.1 (by simp [he])
  have root_info (z : B Base p) (hz : z ∈ s) :
      z ∈ P ∧ z ^ (p^2) * (z-1) = algebraMap (A Base) (B Base p) PowerSeries.X := by
    obtain ⟨hr,hred⟩ := Multiset.mem_filter.mp hz
    refine ⟨Ideal.Quotient.eq_zero_iff_mem.mp hred.symm,?_⟩
    have hr' := isRoot_of_mem_roots hr
    change f.eval z = 0 at hr'
    simpa [f,polynomialB, sub_eq_zero] using hr'
  obtain ⟨hxP,hx⟩ := root_info x (by rw [← hxs]; simp)
  obtain ⟨hyP,hy⟩ := root_info y (by rw [← hxs, ← hyu]; simp)
  exact ⟨x,y,hxy,hxP,hyP,hx,hy⟩

end Model


section PrimeOrder

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (P : Ideal R)

private noncomputable def ordP (x : R) : ℕ := by
  classical
  exact (normalizedFactors (Ideal.span {x})).count P

private theorem ordP_mul {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordP P (x*y) = ordP P x + ordP P y := by
  classical
  unfold ordP
  rw [← Ideal.span_singleton_mul_span_singleton, normalizedFactors_mul, Multiset.count_add]
  · exact Ideal.span_singleton_eq_bot.not.mpr hx
  · exact Ideal.span_singleton_eq_bot.not.mpr hy

private theorem ordP_pow (x : R) (k : ℕ) : ordP P (x^k) = k * ordP P x := by
  classical
  unfold ordP
  rw [← Ideal.span_singleton_pow, normalizedFactors_pow, Multiset.count_nsmul]

private theorem ordP_neg (x : R) : ordP P (-x) = ordP P x := by
  unfold ordP
  rw [Ideal.span_singleton_neg]

private theorem ordP_zero_of_notMem {x : R} (hx : x ∉ P) : ordP P x = 0 := by
  classical
  have hx₀ : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
  apply Multiset.count_eq_zero_of_notMem
  intro hm
  exact hx ((Ideal.span_singleton_le_iff_mem P).mp
    ((Ideal.mem_normalizedFactors_iff (Ideal.span_singleton_eq_bot.not.mpr hx₀)).mp hm).2)

private theorem two_divisors {p : ℕ} [Fact p.Prime] [CharP R p] [P.IsPrime]
    {t x y : R} (ht : t ≠ 0) (hxP : x ∈ P) (hyP : y ∈ P) (hxy : x ≠ y)
    (hx : x ^ (p^2) * (x-1) = t) (hy : y ^ (p^2) * (y-1) = t) :
    p^2 ∣ ordP P t ∧ p^2-1 ∣ ordP P t := by
  have hOne : (1 : R) ∉ P := (Ideal.ne_top_iff_one P).mp (‹P.IsPrime›.ne_top)
  have hxm : x-1 ∉ P := fun h => hOne (by simpa using P.sub_mem hxP h)
  have hym : y-1 ∉ P := fun h => hOne (by simpa using P.sub_mem hyP h)
  have hq := q_ge_four (p := p)
  have hx₀ : x ^ (p^2) ≠ 0 := left_ne_zero_of_mul (show x ^ (p^2) * (x-1) ≠ 0 from hx.symm ▸ ht)
  have hxm₀ : x-1 ≠ 0 := fun h => hxm (h ▸ P.zero_mem)
  have hym₀ : y-1 ≠ 0 := fun h => hym (h ▸ P.zero_mem)
  have hdiff : (y-x)^(p^2-1)*(y-1) = -x^(p^2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy.symm)
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ p^2 by omega), sub_pow_char_pow (p := p) y x 2]
    linear_combination hy - hx
  have hx_count := congrArg (ordP P) hx
  rw [ordP_mul P hx₀ hxm₀, ordP_pow, ordP_zero_of_notMem P hxm, add_zero] at hx_count
  have hdiff_count := congrArg (ordP P) hdiff
  rw [ordP_mul P (pow_ne_zero _ (sub_ne_zero.mpr hxy.symm)) hym₀, ordP_pow,
    ordP_zero_of_notMem P hym, add_zero, ordP_neg, ordP_pow, hx_count] at hdiff_count
  exact ⟨⟨_,hx_count.symm⟩,⟨_,hdiff_count.symm⟩⟩

end PrimeOrder

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_337777.main := by
  classical
  intro Base _ _ p _ _
  have hs := F_separable (Base := Base) (p := p)
  refine ⟨hs, ?_⟩
  let : IsGalois (K Base) (L Base p) := IsGalois.of_separable_splitting_field hs
  let : IsDedekindDomain (B Base p) :=
    IsIntegralClosure.isDedekindDomain (A Base) (K Base) (L Base p) (B Base p)
  let : Module.Finite (A Base) (B Base p) :=
    IsIntegralClosure.finite (A Base) (K Base) (L Base p) (B Base p)
  let : IsFractionRing (B Base p) (L Base p) :=
    IsIntegralClosure.isFractionRing_of_finite_extension (A Base) (K Base) (L Base p) (B Base p)
  let : IsGaloisGroup (G Base p) (A Base) (B Base p) :=
    IsGaloisGroup.of_isFractionRing (G Base p) (A Base) (B Base p) (K Base) (L Base p)
  have hinj : Function.Injective (algebraMap (A Base) (B Base p)) := by
    intro x y h
    apply IsFractionRing.injective (A Base) (K Base)
    apply (algebraMap (K Base) (L Base p)).injective
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap (B Base p) (L Base p)) h
  let : FaithfulSMul (A Base) (B Base p) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let Q : Ideal (A Base) := IsLocalRing.maximalIdeal _
  have hQ : Q = parameterIdeal Base := PowerSeries.maximalIdeal_eq_span_X
  obtain ⟨P, hmax, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B Base p) Q
  let : P.IsMaximal := hmax
  let : P.LiesOver Q := hover
  have hcomap : P.comap (algebraMap (A Base) (B Base p)) = parameterIdeal Base :=
    (Ideal.LiesOver.over (P := P) (p := Q)).symm.trans hQ
  refine ⟨P, hmax.isPrime, hcomap, ?_⟩
  let residueEquiv : Q.ResidueField ≃+* Base :=
    (RingEquiv.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField Q)).symm.trans
      PowerSeries.residueFieldOfPowerSeries
  let : PerfectField Q.ResidueField := PerfectField.of_ringEquiv residueEquiv.symm
  let t : B Base p := algebraMap (A Base) (B Base p) PowerSeries.X
  have htP : t ∈ P := by
    change PowerSeries.X ∈ P.comap (algebraMap (A Base) (B Base p))
    rw [hcomap]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ht₀ : t ≠ 0 := by simpa only [map_zero] using hinj.ne PowerSeries.X_ne_zero
  have hmap : Q.map (algebraMap (A Base) (B Base p)) = Ideal.span {t} := by
    rw [hQ,parameterIdeal,Ideal.map_span,Set.image_singleton]
  have hne : Q.map (algebraMap (A Base) (B Base p)) ≠ ⊥ := by
    rw [hmap]
    exact Ideal.span_singleton_eq_bot.not.mpr ht₀
  have hram : Nat.card (P.inertia (G Base p)) = ordP P t := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn Q P,
      Ideal.ramificationIdxIn_eq_ramificationIdx Q P (G Base p)]
    unfold ordP
    rw [← hmap, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count Q P hne]
  obtain ⟨x,y,hxy,hxP,hyP,hx,hy⟩ := pair_small_roots htP
  let _ := prime_char_B (Base := Base) (p := p)
  obtain ⟨hq,hd⟩ := two_divisors P ht₀ hxP hyP hxy hx hy
  rw [hram]
  refine ⟨hq,hd,fun he => ?_⟩
  rw [he] at hd
  have h4 := q_ge_four (p := p)
  have h1 := Nat.dvd_sub hd (dvd_refl (p^2-1))
  rw [show p^2-(p^2-1) = 1 by omega] at h1
  have := Nat.dvd_one.mp h1
  omega
