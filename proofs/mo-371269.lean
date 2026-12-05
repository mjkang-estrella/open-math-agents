import OMAStatements.S_mo_371269

namespace OMA.X_mo_371269

open IntermediateField Polynomial

/-- Primitive element for two generators when only the second one is separable
(the argument of Mathlib's `Field.primitive_element_inf_aux`, which uses separability of
the second generator only). -/
theorem prim_two (F : Type) [Field F] [Infinite F] {E : Type} [Field E] [Algebra F E]
    (α β : E) (hα : IsIntegral F α) (hβs : IsSeparable F β) : ∃ γ : E, F⟮α, β⟯ = F⟮γ⟯ := by
  have hβ := hβs.isIntegral
  let f := minpoly F α
  let g := minpoly F β
  let ιFE := algebraMap F E
  let ιEE' := algebraMap E (SplittingField (g.map ιFE))
  obtain ⟨c, hc⟩ := Field.primitive_element_inf_aux_exists_c (ιEE'.comp ιFE) (ιEE' α) (ιEE' β) f g
  let γ := α + c • β
  suffices β_in_Fγ : β ∈ F⟮γ⟯ by
    use γ
    apply le_antisymm
    · rw [adjoin_le_iff]
      have α_in_Fγ : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem β_in_Fγ c)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have α_in_Fαβ : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have β_in_Fαβ : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem α_in_Fαβ (F⟮α, β⟯.smul_mem β_in_Fαβ)
  classical
  let p := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (C (AdjoinSimple.gen F γ) - (C ↑c : F⟮γ⟯[X]) * X)) (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map ιFE).comp (C γ - C (ιFE c) * X)) (g.map ιFE)
  have map_g_ne_zero : g.map ιFE ≠ 0 := map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
  suffices p_linear : p.map (algebraMap F⟮γ⟯ E) = C h.leadingCoeff * (X - C β) by
    have finale : β = algebraMap F⟮γ⟯ E (-p.coeff 0 / p.coeff 1) := by
      simp [map_div₀, map_neg, ← coeff_map, ← coeff_map, p_linear,
        mul_sub, coeff_C, mul_div_cancel_left₀ β (mt leadingCoeff_eq_zero.mp h_ne_zero)]
    rw [finale]
    exact Subtype.mem (-p.coeff 0 / p.coeff 1)
  have h_sep : h.Separable := separable_gcd_right _ (.map hβs)
  have h_root : h.eval β = 0 := by
    apply eval_gcd_eq_zero
    · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map_algebraMap, ←
        Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [eval_map_algebraMap, minpoly.aeval]
  have h_splits : Splits (h.map ιEE') := by
    rw [← Polynomial.gcd_map]
    exact (SplittingField.splits _).of_dvd (map_ne_zero map_g_ne_zero)
      (EuclideanDomain.gcd_dvd_right _ _)
  have h_roots : ∀ x ∈ (h.map ιEE').roots, x = ιEE' β := by
    intro x hx
    rw [mem_roots_map h_ne_zero] at hx
    specialize hc (ιEE' γ - ιEE' (ιFE c) * x) (by
      have f_root := root_left_of_root_gcd hx
      rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at f_root
      exact (mem_roots_map (minpoly.ne_zero hα)).mpr f_root)
    specialize hc x (by
      rw [mem_roots_map (minpoly.ne_zero hβ), ← eval₂_map]
      exact root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, map_add, map_mul, RingHom.comp_apply]
    ring
  rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : E[X]) (?_ : E[X])
  · dsimp only [γ]
    convert! (gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
      map_C, AdjoinSimple.algebraMap_gen, Polynomial.map_mul, map_X]
    congr

end OMA.X_mo_371269

open IntermediateField Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_371269.main := by
  intro M L K _ _ _ _ _ _ _ _ _ hsep ha
  obtain ⟨a, ha⟩ := ha
  have hfd : FiniteDimensional M K := Module.Finite.trans L K
  rcases finite_or_infinite M with hfin | hinf
  · exact Field.exists_primitive_element_of_finite_bot M K
  have halg : Algebra.IsAlgebraic M K := Algebra.IsAlgebraic.of_finite M K
  let Ms := separableClosure M K
  obtain ⟨c, hc⟩ := Field.exists_primitive_element M Ms
  have hcMs : M⟮(c : K)⟯ = Ms := by
    simpa only [lift_adjoin_simple, lift_top] using congr_arg lift hc
  let a' : K := algebraMap L K a
  have hcsep : IsSeparable M (c : K) := mem_separableClosure_iff.1 c.2
  have ha'int : IsIntegral M a' := Algebra.IsIntegral.isIntegral a'
  obtain ⟨γ, hγ⟩ := OMA.X_mo_371269.prim_two M a' (c : K) ha'int hcsep
  refine ⟨γ, ?_⟩
  rw [← hγ]
  set E := M⟮a', (c : K)⟯ with hE
  have hMsE : ∀ y ∈ Ms, y ∈ E := by
    intro y hy
    rw [← hcMs] at hy
    exact (adjoin_simple_le_iff.2 (subset_adjoin M {a', (c : K)} (Set.mem_insert_of_mem a' rfl))) hy
  have hLE : ∀ y : L, algebraMap L K y ∈ E := by
    intro y
    have hy : y ∈ M⟮a⟯ := ha ▸ mem_top
    have hmap : (M⟮a⟯).map (IsScalarTower.toAlgHom M L K) = M⟮a'⟯ := by
      rw [adjoin_map]; simp [a']
    have h1 : algebraMap L K y ∈ M⟮a'⟯ := by
      rw [← hmap]; exact ⟨y, hy, rfl⟩
    exact (adjoin_simple_le_iff.2 (subset_adjoin M {a', (c : K)} (Set.mem_insert a' _))) h1
  let φ : L →+* E :=
    { toFun := fun y => ⟨algebraMap L K y, hLE y⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hφ : (algebraMap E K).comp φ = algebraMap L K := RingHom.ext fun _ => rfl
  obtain ⟨q, hq⟩ := ExpChar.exists M
  have hqMs : ExpChar Ms q := expChar_of_injective_algebraMap (algebraMap M Ms).injective q
  have hqE : ExpChar E q := expChar_of_injective_algebraMap (algebraMap M E).injective q
  rw [eq_top_iff]
  intro x _
  have hsepE : IsSeparable E x := by
    have hp : ((minpoly L x).map φ).Separable :=
      Polynomial.Separable.map (Algebra.IsSeparable.isSeparable L x)
    have hroot : aeval x ((minpoly L x).map φ) = 0 := by
      rw [aeval_def, eval₂_map, hφ, ← aeval_def, minpoly.aeval]
    exact hp.of_dvd (minpoly.dvd E x hroot)
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Ms q x
  have hpow : ∃ n : ℕ, x ^ q ^ n ∈ (algebraMap E K).range :=
    ⟨n, ⟨⟨x ^ q ^ n, hMsE _ (hy ▸ y.2)⟩, rfl⟩⟩
  have hdeg := (minpoly.natSepDegree_eq_one_iff_pow_mem q).2 hpow
  rw [hsepE.natSepDegree_eq_natDegree, minpoly.natDegree_eq_one_iff] at hdeg
  obtain ⟨z, hz⟩ := hdeg
  rw [← hz]
  exact z.2
