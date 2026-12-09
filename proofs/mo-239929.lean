import OMAStatements.S_mo_239929

open Polynomial
open scoped IntermediateField

noncomputable section

private theorem exists_large_minpoly (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∃ y : ℂ_[p], N < (minpoly ℚ_[p] y).natDegree := by
  obtain ⟨q, hN, hq⟩ := Nat.exists_infinite_primes (N + 1)
  have hirr : Irreducible ((X : ℚ_[p][X]) ^ q - C (p : ℚ_[p])) := by
    apply X_pow_sub_C_irreducible_of_prime hq
    intro b hb
    have hv : (q : ℤ) * Padic.valuation b = 1 := by
      rw [← Padic.valuation_pow, hb, Padic.valuation_p]
    have hd : (q : ℤ) ∣ 1 := ⟨Padic.valuation b, hv.symm⟩
    have hq2 := hq.two_le
    have hqle : (q : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hd
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hq.pos
  have hroot : aeval y ((X : ℚ_[p][X]) ^ q - C (p : ℚ_[p])) = 0 := by
    simp [hy]
  have hm := minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C (p : ℚ_[p]) hq.ne_zero)
  refine ⟨y, ?_⟩
  rw [← hm, natDegree_X_pow_sub_C]
  omega

private theorem closed_bounded_degrees (p : ℕ) [Fact p.Prime]
    [Algebra.IsAlgebraic ℚ_[p] ℂ_[p]] (n : ℕ) :
    IsClosed {x : ℂ_[p] | Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ ≤ n} := by
  have hEq : {x : ℂ_[p] | Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ ≤ n}
      = (fun (x : ℂ_[p]) (i : Fin (n + 1)) => x ^ (i : ℕ)) ⁻¹'
        {f : Fin (n + 1) → ℂ_[p] | LinearIndependent ℚ_[p] f}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
    have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
    have := IntermediateField.adjoin.finiteDimensional hi
    constructor
    · intro hfin hlin
      let v : Fin (n + 1) → ℚ_[p]⟮x⟯ := fun i => (IntermediateField.AdjoinSimple.gen ℚ_[p] x) ^ (i : ℕ)
      have hv : LinearIndependent ℚ_[p] v :=
        LinearIndependent.of_comp (IntermediateField.val _).toLinearMap (by
          simpa [v, Function.comp_def] using hlin)
      have hh := hv.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hh
      omega
    · intro hlin
      by_contra! hgt
      rw [IntermediateField.adjoin.finrank hi] at hgt
      apply hlin
      let e : Fin (n + 1) ↪ Fin (minpoly ℚ_[p] x).natDegree := Fin.castLEEmb (by omega)
      exact (linearIndependent_pow (K := ℚ_[p]) x).comp e e.injective
  rw [hEq]
  exact (isOpen_setOfPred_linearIndependent (𝕜 := ℚ_[p])).isClosed_compl.preimage
    (continuous_pi fun (i : Fin (n + 1)) => continuous_id.pow (i : ℕ))

private theorem padicComplex_nonalg (p : ℕ) [Fact p.Prime] :
    ¬ Algebra.IsAlgebraic ℚ_[p] ℂ_[p] := by
  intro h
  let _ := h
  let S (n : ℕ) := {x : ℂ_[p] | Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ ≤ n}
  have hc (n : ℕ) : IsClosed (S n) := closed_bounded_degrees p n
  have hU : ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨Module.finrank ℚ_[p] ℚ_[p]⟮x⟯, ?_⟩
    change Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ ≤ Module.finrank ℚ_[p] ℚ_[p]⟮x⟯
    exact le_rfl
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hxS : x ∈ S n := interior_subset hx
  obtain ⟨y, hy⟩ := exists_large_minpoly p (n * n + 1)
  have hy0 : y ≠ 0 := by
    intro he
    subst y
    simp at hy
  obtain ⟨a, ha0, ha⟩ := NormedField.exists_norm_lt ℚ_[p] (div_pos hr (norm_pos_iff.mpr hy0))
  let z := x + a • y
  have hz : z ∈ S n := hball <| Metric.mem_ball.mpr <| by
    simpa [z, dist_eq_norm, norm_smul] using (lt_div_iff₀ (norm_pos_iff.mpr hy0)).mp ha
  let P : IntermediateField ℚ_[p] ℂ_[p] := ℚ_[p]⟮x⟯ ⊔ ℚ_[p]⟮z⟯
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  have : FiniteDimensional ℚ_[p] P := by dsimp [P]; infer_instance
  have hxP : x ∈ P := (show ℚ_[p]⟮x⟯ ≤ P from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ_[p] x)
  have hzP : z ∈ P := (show ℚ_[p]⟮z⟯ ≤ P from le_sup_right) (IntermediateField.mem_adjoin_simple_self ℚ_[p] z)
  have hyP : y ∈ P := by
    have hm : a⁻¹ • (z - x) ∈ P := P.smul_mem (P.sub_mem hzP hxP)
    rwa [show z - x = a • y by dsimp [z]; abel, inv_smul_smul₀ (norm_pos_iff.mp ha0)] at hm
  have hle : ℚ_[p]⟮y⟯ ≤ P :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyP)
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := (IntermediateField.inclusion hle).toLinearMap) (IntermediateField.inclusion hle).injective
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y)] at h1
  have h2 : Module.finrank ℚ_[p] P ≤ n * n :=
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul hxS hz)
  omega

open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

private theorem dual_sections (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
    (h : ¬ Algebra.IsAlgebraic K L) :
    ∃ b : L →ₐ[K] DualNumber L,
      (TrivSqZeroExt.fstHom K L L).comp b = AlgHom.id K L ∧
      b ≠ TrivSqZeroExt.inlAlgHom K L L := by
  classical
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K L
  obtain ⟨i₀⟩ := hv.nonempty_iff_transcendental.mpr (Algebra.transcendental_iff_not_isAlgebraic.mpr h)
  let R := Algebra.adjoin K (Set.range v)
  let F := IntermediateField.adjoin K (Set.range v)
  let e : MvPolynomial ι K ≃ₐ[K] R := hv.1.aevalEquiv
  let πK := TrivSqZeroExt.fstHom K L L
  let w : ι → DualNumber L := fun i => ⟨v i, if i = i₀ then 1 else 0⟩
  let ev : MvPolynomial ι K →ₐ[K] DualNumber L := MvPolynomial.aeval w
  let β : R →ₐ[K] DualNumber L := ev.comp e.symm.toAlgHom
  have hev : πK.comp ev = MvPolynomial.aeval v := by
    ext i
    change (ev (MvPolynomial.X i)).fst = MvPolynomial.aeval v (MvPolynomial.X i)
    dsimp only [ev]
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  have hβ (z : R) : πK (β z) = (z : L) := by
    change (πK.comp ev) (e.symm z) = (z : L)
    rw [hev, ← hv.1.algebraMap_aevalEquiv, show hv.1.aevalEquiv = e from rfl, e.apply_symm_apply]
    rfl
  have hunit (z : R⁰) : IsUnit (β z) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← TrivSqZeroExt.fstHom_apply K, hβ, isUnit_iff_ne_zero]
    exact fun hz => nonZeroDivisors.ne_zero z.property (Subtype.ext hz)
  let a : F →ₐ[K] DualNumber L := IsLocalization.liftAlgHom hunit
  have ha (z : R) : a (algebraMap R F z) = β z := IsLocalization.lift_eq hunit z
  have haπ : πK.comp a = F.val := by
    apply IsLocalization.algHom_ext R⁰
    ext z
    change πK (a (algebraMap R F z)) = (z : L)
    rw [ha, hβ]
  let _ : Algebra F (DualNumber L) := a.toRingHom.toAlgebra
  let πF : DualNumber L →ₐ[F] L :=
    { πK.toRingHom with
      commutes' := fun r => AlgHom.congr_fun haπ r }
  have hsurj : Function.Surjective πF := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  have hsq : RingHom.ker πF.toRingHom ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq L L
  have : Algebra.IsAlgebraic F L := hv.isAlgebraic_field
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let b := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id F L) πF hsurj ⟨2, hsq⟩
  have hb : πF.comp b = AlgHom.id F L := Algebra.FormallySmooth.comp_liftOfSurjective ..
  let bK : L →ₐ[K] DualNumber L :=
    { b.toRingHom with
      commutes' := fun k => by
        change b (algebraMap K L k) = algebraMap K (DualNumber L) k
        rw [IsScalarTower.algebraMap_apply K F L, b.commutes]
        exact a.commutes k }
  refine ⟨bK, ?_, ?_⟩
  · ext x
    exact AlgHom.congr_fun hb x
  · let z : R := e (MvPolynomial.X i₀)
    have hbz : b (z : L) = w i₀ := by
      rw [show (z : L) = algebraMap F L (algebraMap R F z) by rfl, b.commutes]
      change a (algebraMap R F z) = w i₀
      rw [ha]
      simp [β, ev, z]
    intro heq
    have hh := AlgHom.congr_fun heq (z : L)
    change b (z : L) = TrivSqZeroExt.inl (z : L) at hh
    rw [hbz] at hh
    simpa [w] using congrArg TrivSqZeroExt.snd hh

open OMA.S_mo_239929 in
theorem OMA.solution : type_of% @OMA.S_mo_239929.main := by
  intro p hp K hfinite D hD hAlg θ hθ
  have h : ¬ Algebra.IsAlgebraic K ℂ_[p] := by
    intro hK
    have := Algebra.IsAlgebraic.of_finite ℚ_[p] K
    exact padicComplex_nonalg p (Algebra.IsAlgebraic.trans ℚ_[p] K ℂ_[p])
  obtain ⟨b, hb, hne⟩ := dual_sections K ℂ_[p] h
  let R := integers p K
  let L := ℂ_[p]
  let bR : L →ₐ[R] DualNumber L :=
    { b.toRingHom with
      commutes' := fun r => by
        change b (algebraMap K L (r : K)) = algebraMap K (DualNumber L) (r : K)
        exact b.commutes (r : K) }
  let iR := TrivSqZeroExt.inlAlgHom R L L
  refine ⟨fun x => ⟨TrivSqZeroExt.inl x, rfl⟩, TrivSqZeroExt.kerIdeal_sq L L,
    bR.comp θ, iR.comp θ, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    apply AlgHom.ext
    intro x
    obtain ⟨y, hy⟩ := hθ x
    rw [← hy]
    exact AlgHom.congr_fun heq y
  · ext x
    exact AlgHom.congr_fun hb (θ x)
  · ext x
    rfl
