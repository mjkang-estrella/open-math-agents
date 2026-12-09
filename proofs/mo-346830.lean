import OMAStatements.S_mo_346830

open Complex UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open Filter Function SlashInvariantFormClass SlashInvariantForm ModularForm
open scoped BigOperators ModularForm MatrixGroups Topology Manifold Pointwise

noncomputable section

-- Choose one representative for each cusp translate modulo the level subgroup.
private abbrev Level (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
private abbrev Cosets (N : ℕ) := 𝒮ℒ ⧸ (Level N).subgroupOf 𝒮ℒ

private theorem level_le (N : ℕ) : Level N ≤ 𝒮ℒ := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, rfl⟩

private def rep {N : ℕ} (q : Cosets N) : 𝒮ℒ := q.out
private abbrev translatedLevel {N : ℕ} (q : Cosets N) :=
  ConjAct.toConjAct (rep q).val • Level N

private theorem translated_le {N : ℕ} (q : Cosets N) : translatedLevel q ≤ 𝒮ℒ :=
  Subgroup.conj_smul_le_of_le (level_le N) (rep q)

private instance {N : ℕ} [NeZero N] (q : Cosets N) : (translatedLevel q).IsArithmetic := by
  constructor
  have h := (Subgroup.IsArithmetic.is_commensurable (𝒢 := Level N)).conj
    (ConjAct.toConjAct (rep q).val)
  change (translatedLevel q).Commensurable
    (MulAut.conj (rep q).val • 𝒮ℒ) at h
  rwa [Subgroup.conj_smul_eq_self_of_mem (rep q).property] at h

private def width {N : ℕ} (q : Cosets N) : ℝ := (translatedLevel q).strictWidthInfty

private theorem width_pos {N : ℕ} [NeZero N] (q : Cosets N) : 0 < width q :=
  (translatedLevel q).strictWidthInfty_pos

private theorem width_period {N : ℕ} (q : Cosets N) : width q ∈ (translatedLevel q).strictPeriods :=
  (translatedLevel q).strictWidthInfty_mem_strictPeriods

private theorem width_period_sl {N : ℕ} (q : Cosets N) : width q ∈ (𝒮ℒ).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  exact translated_le q ((translatedLevel q).mem_strictPeriods_iff.mp (width_period q))

private def ΔF : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
private def EF : ModularForm 𝒮ℒ 12 := (ModularForm.E₄.pow 3).mcast (by norm_num)

private theorem EF_val (z : ℍ) : EF z = ModularForm.E₄ z ^ 3 := by
  change (⇑(ModularForm.E₄.pow 3)) z = _
  rw [ModularForm.coe_pow]
  rfl

private def germΔ {N : ℕ} (q : Cosets N) : ℂ → ℂ := cuspFunction (width q) ΔF
private def germE {N : ℕ} (q : Cosets N) : ℂ → ℂ := cuspFunction (width q) EF

private theorem germΔ_analytic {N : ℕ} [NeZero N] (q : Cosets N) :
    AnalyticAt ℂ (germΔ q) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero ΔF (width_pos q) (width_period_sl q)

private theorem germE_analytic {N : ℕ} [NeZero N] (q : Cosets N) :
    AnalyticAt ℂ (germE q) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero EF (width_pos q) (width_period_sl q)

private theorem germE_zero {N : ℕ} [NeZero N] (q : Cosets N) : germE q 0 = 1 := by
  rw [germE, cuspFunction_apply_zero (width_pos q) (germE_analytic q)
    (periodic_comp_ofComplex EF (width_period_sl q))]
  have h1 := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL
  have hper := periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL
  have hE0 : cuspFunction 1 ModularForm.E₄ 0 = 1 := by
    simpa only [qExpansion_coeff_zero one_pos h1 hper,
      cuspFunction_apply_zero one_pos h1 hper] using
      (EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by decide) (by decide))
  have hlim : Tendsto (fun z : ℍ => ModularForm.E₄ z) atImInfty (𝓝 (1 : ℂ)) := by
    rw [← hE0]
    convert h1.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos) using 1
    ext z
    exact (eq_cuspFunction z one_ne_zero hper).symm
  exact (show Tendsto (fun z => EF z) atImInfty (𝓝 (1 : ℂ)) by
    simp only [EF_val]
    simpa using hlim.pow 3).limUnder_eq

private def localTranslate {N : ℕ} {w : ℤ} (q : Cosets N) (F : ModularForm (Level N) w) :
    ModularForm (translatedLevel q) w :=
  (ModularForm.translate F (rep q).val⁻¹).mcast rfl (by simp [translatedLevel])

private def germAt {N : ℕ} {w : ℤ} (q : Cosets N) (F : ModularForm (Level N) w) : ℂ → ℂ :=
  cuspFunction (width q) (localTranslate q F)

private theorem germAt_analytic {N : ℕ} [NeZero N] {w : ℤ} (q : Cosets N)
    (F : ModularForm (Level N) w) : AnalyticAt ℂ (germAt q F) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero (localTranslate q F) (width_pos q) (width_period q)

private theorem deltaOrder_ne_top {N : ℕ} [NeZero N] (q : Cosets N) :
    analyticOrderAt (germΔ q) 0 ≠ ⊤ := by
  intro h
  have hz : ∀ᶠ z : ℍ in atImInfty, germΔ q (Periodic.qParam (width q) z) = 0 :=
    (qParam_tendsto_atImInfty (width_pos q)).eventually (analyticOrderAt_eq_top.mp h)
  have hz' : ∀ᶠ z in atImInfty, ModularForm.discriminant z = 0 := by
    filter_upwards [hz] with z hz
    rwa [germΔ, eq_cuspFunction z (width_pos q).ne'
      (periodic_comp_ofComplex ΔF (width_period_sl q))] at hz
  obtain ⟨z, hz⟩ := hz'.exists
  exact ModularForm.discriminant_ne_zero z hz

private def deltaOrder {N : ℕ} (q : Cosets N) : ℕ := (analyticOrderAt (germΔ q) 0).toNat

private theorem deltaOrder_eq {N : ℕ} [NeZero N] (q : Cosets N) :
    analyticOrderAt (germΔ q) 0 = (deltaOrder q : ℕ∞) := by
  exact (ENat.natCast_toNat (deltaOrder_ne_top q)).symm

private def atLevel {w : ℤ} (N : ℕ) (A : ModularForm 𝒮ℒ w) : ModularForm (Level N) w where
  toFun := A
  slash_action_eq' g hg := A.slash_action_eq' g (level_le N hg)
  holo' := A.holo'
  bdd_at_cusps' hc := A.bdd_at_cusps' (hc.mono (level_le N))

private def liftWeight {N : ℕ} {w w' : ℤ} (h : w + 12 = w')
    (A : ModularForm 𝒮ℒ 12) : ModularForm (Level N) w →ₗ[ℂ] ModularForm (Level N) w' where
  toFun F := (F.mul (atLevel N A)).mcast h
  map_add' F G := by ext z; change (F z + G z) * A z = F z * A z + G z * A z; ring
  map_smul' a F := by ext z; change (a * F z) * A z = a * (F z * A z); ring

private theorem liftWeight_apply {N : ℕ} {w w' : ℤ} (h : w + 12 = w')
    (A : ModularForm 𝒮ℒ 12) (F : ModularForm (Level N) w) (z : ℍ) :
    liftWeight h A F z = F z * A z := rfl

private theorem cusp_rep_eq {N : ℕ} {w : ℤ} (g : 𝒮ℒ)
    (F : ModularForm (Level N) w) :
    ⇑(localTranslate (⟦g⟧ : Cosets N) F) = ⇑F ∣[w] g.val⁻¹ := by
  change ⇑F ∣[w] (rep (⟦g⟧ : Cosets N)).val⁻¹ = _
  rw [← SlashInvariantForm.quotientFunc_mk F (rep (⟦g⟧ : Cosets N)),
    rep, Quotient.out_eq, SlashInvariantForm.quotientFunc_mk]

-- Vanishing to the discriminant order allows division at the cusp.
private theorem bounded_div_delta_at_rep {N : ℕ} [NeZero N] {w : ℤ}
    (F : ModularForm (Level N) w) (q : Cosets N)
    (ho : (deltaOrder q : ℕ∞) ≤ analyticOrderAt (germAt q F) 0) :
    IsBoundedAtImInfty (fun z => localTranslate q F z / ModularForm.discriminant z) := by
  obtain ⟨g, hg, hFg⟩ := (natCast_le_analyticOrderAt (germAt_analytic q F)).mp ho
  obtain ⟨d, hd, hd0, hΔd⟩ := (germΔ_analytic q).analyticOrderAt_eq_natCast.mp (deltaOrder_eq q)
  have hq := qParam_tendsto_atImInfty (width_pos q)
  have hlim : ContinuousAt (fun z => g z / d z) 0 := hg.continuousAt.div hd.continuousAt hd0
  have hb := (hlim.tendsto.comp hq).isBigO_one ℝ
  change Asymptotics.IsBigO atImInfty _ (fun _ => (1 : ℝ))
  refine hb.congr' ?_ (EventuallyEq.rfl)
  filter_upwards [hq.eventually hFg, hq.eventually hΔd] with z hfz hdz
  dsimp [Function.comp_def] at hfz hdz ⊢
  rw [germAt, eq_cuspFunction z (width_pos q).ne'
    (periodic_comp_ofComplex (localTranslate q F) (width_period q))] at hfz
  rw [germΔ, eq_cuspFunction z (width_pos q).ne'
    (periodic_comp_ofComplex ΔF (width_period_sl q))] at hdz
  change ModularForm.discriminant z = _ at hdz
  simp only [hfz, hdz, sub_zero]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ (Periodic.qParam_ne_zero _))).symm

private def divideDelta {N : ℕ} [NeZero N] {w w' : ℤ} (hw : w = w' + 12)
    (F : ModularForm (Level N) w)
    (ho : ∀ q, (deltaOrder q : ℕ∞) ≤ analyticOrderAt (germAt q F) 0) :
    ModularForm (Level N) w' where
  toFun z := F z / ModularForm.discriminant z
  slash_action_eq' A hA := by
    obtain ⟨γ, rfl⟩ := level_le N hA
    change (⇑F / ⇑ΔF) ∣[w'] γ = ⇑F / ⇑ΔF
    rw [← show w - 12 = w' by omega, div_slash_SL2]
    rw [show ⇑F ∣[w] γ = ⇑F from slash_action_eqn F (mapGL ℝ γ) hA,
      show ⇑ΔF ∣[(12 : ℤ)] γ = ⇑ΔF from slash_action_eqn ΔF (mapGL ℝ γ) ⟨γ, rfl⟩]
  holo' := F.holo'.div ΔF.holo' ModularForm.discriminant_ne_zero
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (level_le N))]
    intro γ _
    rw [← show w - 12 = w' by omega]
    change IsBoundedAtImInfty ((⇑F / ⇑ΔF) ∣[w - 12] γ)
    rw [div_slash_SL2,
      show ⇑ΔF ∣[(12 : ℤ)] γ = ⇑ΔF from slash_action_eqn ΔF (mapGL ℝ γ) ⟨γ, rfl⟩]
    change IsBoundedAtImInfty ((⇑F ∣[w] mapGL ℝ γ) / ⇑ΔF)
    let g : 𝒮ℒ := ⟨(mapGL ℝ γ)⁻¹, (𝒮ℒ).inv_mem ⟨γ, rfl⟩⟩
    have he := cusp_rep_eq g F
    change ⇑(localTranslate (⟦g⟧ : Cosets N) F) = ⇑F ∣[w] (mapGL ℝ γ)⁻¹⁻¹ at he
    rw [inv_inv] at he
    rw [← he]
    exact bounded_div_delta_at_rep F _ (ho _)

private theorem germAt_add {N : ℕ} [NeZero N] {w : ℤ} (q : Cosets N)
    (F G : ModularForm (Level N) w) : germAt q (F + G) = germAt q F + germAt q G := by
  have h : ⇑(localTranslate q (F + G)) = ⇑(localTranslate q F) + ⇑(localTranslate q G) := by
    change ((⇑F + ⇑G) : ℍ → ℂ) ∣[w] (rep q).val⁻¹ =
      ⇑F ∣[w] (rep q).val⁻¹ + ⇑G ∣[w] (rep q).val⁻¹
    exact SlashAction.add_slash _ _ _ _
  unfold germAt
  rw [h, cuspFunction_add (germAt_analytic q F).continuousAt (germAt_analytic q G).continuousAt]

private theorem germAt_smul {N : ℕ} [NeZero N] {w : ℤ} (q : Cosets N) (a : ℂ)
    (F : ModularForm (Level N) w) : germAt q (a • F) = a • germAt q F := by
  have h : ⇑(localTranslate q (a • F)) = a • ⇑(localTranslate q F) := by
    change (⇑(a • F) : ℍ → ℂ) ∣[w] (rep q).val⁻¹ =
      a • (⇑F ∣[w] (rep q).val⁻¹)
    obtain ⟨γ, hγ⟩ := (rep q).property
    rw [← hγ, ← map_inv]
    change ((a • ⇑F) : ℍ → ℂ) ∣[w] γ⁻¹ = a • (⇑F ∣[w] γ⁻¹)
    exact SL_smul_slash _ _ _ _
  unfold germAt
  rw [h, cuspFunction_smul (germAt_analytic q F).continuousAt a]

private theorem germAt_liftWeight {N : ℕ} [NeZero N] {w w' : ℤ} (h : w + 12 = w')
    (q : Cosets N) (F : ModularForm (Level N) w) :
    germAt q (liftWeight h EF F) = germAt q F * germE q := by
  subst w'
  have he : ⇑(localTranslate q (liftWeight rfl EF F)) = ⇑(localTranslate q F) * ⇑EF := by
    change ((⇑F : ℍ → ℂ) * ⇑EF) ∣[w + 12] (rep q).val⁻¹ =
      (⇑F ∣[w] (rep q).val⁻¹) * ⇑EF
    obtain ⟨γ, hγ⟩ := (rep q).property
    rw [← hγ, ← map_inv]
    change ((⇑F : ℍ → ℂ) * ⇑EF) ∣[w + 12] γ⁻¹ = (⇑F ∣[w] γ⁻¹) * ⇑EF
    rw [mul_slash_SL2,
      show ⇑EF ∣[(12 : ℤ)] γ⁻¹ = ⇑EF from slash_action_eqn EF (mapGL ℝ γ⁻¹) ⟨γ⁻¹, rfl⟩]
  unfold germAt germE
  rw [he, cuspFunction_mul (germAt_analytic q F).continuousAt (germE_analytic q).continuousAt]

-- Scaling by the local germ of E₄³ makes the residue maps agree in consecutive weights.
private def scaledGerm {N : ℕ} {w : ℤ} (m : ℕ) (q : Cosets N)
    (F : ModularForm (Level N) w) : ℂ → ℂ := fun z => germAt q F z / (germE q z) ^ m

private theorem scaledGerm_analytic {N : ℕ} [NeZero N] {w : ℤ} (m : ℕ) (q : Cosets N)
    (F : ModularForm (Level N) w) : AnalyticAt ℂ (scaledGerm m q F) 0 :=
  (germAt_analytic q F).div ((germE_analytic q).pow m) (by simp [germE_zero])

private theorem germE_eventually_ne {N : ℕ} [NeZero N] (q : Cosets N) :
    ∀ᶠ z in 𝓝 (0 : ℂ), germE q z ≠ 0 :=
  (germE_analytic q).continuousAt.eventually_ne (by simp [germE_zero])

private abbrev Jets (N : ℕ) := (q : Cosets N) → Fin (deltaOrder q) → ℂ

private def jets {N : ℕ} [NeZero N] {w : ℤ} (m : ℕ) :
    ModularForm (Level N) w →ₗ[ℂ] Jets N where
  toFun F q l := iteratedDeriv l (scaledGerm m q F) 0
  map_add' F G := by
    funext q l
    have h : scaledGerm m q (F + G) = scaledGerm m q F + scaledGerm m q G := by
      ext z
      simp only [scaledGerm, germAt_add, Pi.add_apply, add_div]
    change iteratedDeriv (l : ℕ) (scaledGerm m q (F + G)) 0 = _
    rw [h, iteratedDeriv_add (scaledGerm_analytic m q F).contDiffAt
      (scaledGerm_analytic m q G).contDiffAt]
    rfl
  map_smul' a F := by
    funext q l
    have h : scaledGerm m q (a • F) = a • scaledGerm m q F := by
      ext z
      simp only [scaledGerm, germAt_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    change iteratedDeriv (l : ℕ) (scaledGerm m q (a • F)) 0 = _
    rw [h, iteratedDeriv_const_smul_field]
    rfl

private theorem jets_liftWeight {N : ℕ} [NeZero N] {w w' : ℤ} (h : w + 12 = w')
    (m : ℕ) (F : ModularForm (Level N) w) :
    jets (m + 1) (liftWeight h EF F) = jets m F := by
  funext q l
  have he : scaledGerm (m + 1) q (liftWeight h EF F) =ᶠ[𝓝 0] scaledGerm m q F := by
    filter_upwards [germE_eventually_ne q] with z hz
    simp only [scaledGerm, germAt_liftWeight h, Pi.mul_apply, pow_succ]
    exact mul_div_mul_right _ _ hz
  exact he.iteratedDeriv_eq l

private theorem order_of_jets_zero {N : ℕ} [NeZero N] {w : ℤ}
    (m : ℕ) (F : ModularForm (Level N) w) (h : jets m F = 0) (q : Cosets N) :
    (deltaOrder q : ℕ∞) ≤ analyticOrderAt (germAt q F) 0 := by
  have hle : (deltaOrder q : ℕ∞) ≤ analyticOrderAt (scaledGerm m q F) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (scaledGerm_analytic m q F)]
    intro l hl
    exact congr_fun (congr_fun h q) ⟨l, hl⟩
  obtain ⟨G, hG, he⟩ := (natCast_le_analyticOrderAt (scaledGerm_analytic m q F)).mp hle
  apply (natCast_le_analyticOrderAt (germAt_analytic q F)).mpr
  refine ⟨fun z => G z * (germE q z) ^ m, hG.mul ((germE_analytic q).pow m), ?_⟩
  filter_upwards [he, germE_eventually_ne q] with z hz hE
  change germAt q F z / (germE q z) ^ m = _ at hz
  have hval := (div_eq_iff (pow_ne_zero m hE)).mp hz
  simpa only [smul_eq_mul, mul_assoc] using hval

private theorem ker_jets_le_delta {N : ℕ} [NeZero N] {w w' : ℤ} (h : w' + 12 = w)
    (m : ℕ) : (jets (N := N) (w := w) m).ker ≤ (liftWeight (N := N) h ΔF).range := by
  intro F hf
  have hf' : jets m F = 0 := LinearMap.mem_ker.mp hf
  refine ⟨divideDelta h.symm F (order_of_jets_zero m F hf'), ?_⟩
  ext z
  change (F z / ModularForm.discriminant z) * ModularForm.discriminant z = F z
  exact div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero z)

private theorem forms_finite {N : ℕ} [NeZero N] (w : ℤ) :
    FiniteDimensional ℂ (ModularForm (Level N) w) := by
  classical
  let : Finite (Cosets N) := inferInstance
  have bound : ∀ n : ℕ, ∀ w : ℤ, (w + 1).toNat = n →
      FiniteDimensional ℂ (ModularForm (Level N) w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw
      by_cases hn : w < 0
      · let : Subsingleton (ModularForm (Level N) w) :=
          ⟨fun F G => (F.isZero_of_neg_weight hn).trans (G.isZero_of_neg_weight hn).symm⟩
        infer_instance
      let : FiniteDimensional ℂ (ModularForm (Level N) (w - 12)) :=
        ih (w - 12 + 1).toNat (by omega) (w - 12) rfl
      let A := liftWeight (N := N) (show w - 12 + 12 = w by omega) ΔF
      let J := jets (N := N) (w := w) 0
      have hker : J.ker ≤ A.range := ker_jets_le_delta _ 0
      let : FiniteDimensional ℂ J.ker :=
        FiniteDimensional.of_injective (Submodule.inclusion hker) (Submodule.inclusion_injective hker)
      have : FiniteDimensional ℂ (⊤ : Submodule ℂ (ModularForm (Level N) w)) := by
        have htop : Submodule.comap J ⊤ = ⊤ := Submodule.comap_top J
        exact htop ▸ (inferInstance : FiniteDimensional ℂ (Submodule.comap J ⊤))
      exact FiniteDimensional.of_surjective Submodule.topEquiv.toLinearMap
        Submodule.topEquiv.surjective
  exact bound _ w rfl

private abbrev Layer (N : ℕ) (k : ℤ) (m : ℕ) :=
  ModularForm (Level N) (k + 12 * (m : ℤ))

private def stepForm {N : ℕ} {k : ℤ} {m : ℕ} (A : ModularForm 𝒮ℒ 12) :
    Layer N k m →ₗ[ℂ] Layer N k (m + 1) :=
  liftWeight (by push_cast; ring) A

private def images (N : ℕ) [NeZero N] (k : ℤ) : ℕ →o Submodule ℂ (Jets N) where
  toFun m := (jets (N := N) (w := k + 12 * (m : ℤ)) m).range
  monotone' := monotone_nat_of_le_succ (by
    intro m y hy
    obtain ⟨F, rfl⟩ := LinearMap.mem_range.mp hy
    refine ⟨stepForm EF F, ?_⟩
    exact jets_liftWeight _ _ _)

private theorem layer_split {N : ℕ} [NeZero N] {k : ℤ} {m : ℕ}
    (he : images N k m = images N k (m + 1)) (F : Layer N k (m + 1)) :
    ∃ G H : Layer N k m, F = stepForm EF G + stepForm ΔF H := by
  have hf : jets (m + 1) F ∈ images N k m := by
    rw [he]
    exact LinearMap.mem_range_self _ _
  obtain ⟨G, hG⟩ := LinearMap.mem_range.mp hf
  have hz : jets (m + 1) (F - stepForm EF G) = 0 := by
    rw [map_sub, show jets (m + 1) (stepForm EF G) = jets m G from jets_liftWeight _ _ _, hG,
      sub_self]
  have hmem : F - stepForm EF G ∈ (stepForm ΔF : Layer N k m →ₗ[ℂ] _).range :=
    ker_jets_le_delta _ (m + 1) (LinearMap.mem_ker.mpr hz)
  obtain ⟨H, hH⟩ := LinearMap.mem_range.mp hmem
  exact ⟨G, H, by rw [hH]; abel⟩

private def normalized {N : ℕ} {k : ℤ} {m : ℕ} (F : Layer N k m) (z : ℍ) : ℂ :=
  F z / ModularForm.discriminant z ^ m

private def raiseLayer {N : ℕ} {k : ℤ} {m M : ℕ} (h : m ≤ M) (F : Layer N k m) :
    Layer N k M :=
  (F.mul ((atLevel N ΔF).pow (M - m))).mcast (by
    have hh : (M - m : ℕ) + m = M := Nat.sub_add_cancel h
    exact_mod_cast (by omega :
      k + 12 * (m : ℤ) + ((M - m : ℕ) : ℤ) * 12 = k + 12 * (M : ℤ)))

private theorem raiseLayer_normalized {N : ℕ} {k : ℤ} {m M : ℕ} (h : m ≤ M) (F : Layer N k m)
    (z : ℍ) : normalized (raiseLayer h F) z = normalized F z := by
  have hδ := ModularForm.discriminant_ne_zero z
  have hnum : raiseLayer h F z = F z * ModularForm.discriminant z ^ (M - m) := by
    change F z * (⇑((atLevel N ΔF).pow (M - m))) z = _
    rw [ModularForm.coe_pow]
    rfl
  have hden : ModularForm.discriminant z ^ M =
      ModularForm.discriminant z ^ m * ModularForm.discriminant z ^ (M - m) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  unfold normalized
  rw [hnum, hden]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hδ)

private theorem normalized_split {N : ℕ} {k : ℤ} {m : ℕ} (G H : Layer N k m) (z : ℍ) :
    normalized (stepForm EF G + stepForm ΔF H) z =
      (ModularForm.E₄ z ^ 3 / ModularForm.discriminant z) * normalized G z + normalized H z := by
  unfold normalized
  change (G z * EF z + H z * ModularForm.discriminant z) / ModularForm.discriminant z ^ (m + 1) = _
  rw [EF_val, pow_succ]
  field_simp [ModularForm.discriminant_ne_zero z]
  ring

private def normalizedAt {N : ℕ} {k : ℤ} {m : ℕ} (z : ℍ) : Layer N k m →ₗ[ℂ] ℂ where
  toFun F := normalized F z
  map_add' F G := by
    change (F z + G z) / ModularForm.discriminant z ^ m = _
    exact add_div _ _ _
  map_smul' c F := by
    change (c * F z) / ModularForm.discriminant z ^ m = c * (F z / ModularForm.discriminant z ^ m)
    exact mul_div_assoc _ _ _

-- The residue images stabilize, so all subsequent layers reduce to the cutoff.
private theorem finite_layer_generators {N : ℕ} [NeZero N] (k : ℤ) :
    ∃ (M n : ℕ) (g : Fin n → Layer N k M), ∀ (m : ℕ) (F : Layer N k m),
      ∃ a : Fin n → Polynomial ℂ, ∀ z,
        normalized F z = ∑ i, (a i).eval (ModularForm.E₄ z ^ 3 / ModularForm.discriminant z) *
          normalized (g i) z := by
  classical
  have : Finite (Cosets N) := inferInstance
  obtain ⟨M, hM⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℂ (Jets N)) (images N k)
  have : FiniteDimensional ℂ (Layer N k M) := forms_finite _
  let b := Module.finBasis ℂ (Layer N k M)
  refine ⟨M, _, b, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F
    by_cases hm : m ≤ M
    · refine ⟨fun i => Polynomial.C (b.repr (raiseLayer hm F) i), fun z => ?_⟩
      rw [← raiseLayer_normalized hm F z]
      simp only [Polynomial.eval_C]
      have hb := congrArg (normalizedAt z) (b.sum_repr (raiseLayer hm F))
      simp only [map_sum, map_smul, smul_eq_mul] at hb
      exact hb.symm
    · obtain ⟨m, rfl⟩ : ∃ x : ℕ, m = x + 1 := ⟨m - 1, by omega⟩
      have hm' : M ≤ m := by omega
      obtain ⟨G, H, rfl⟩ := layer_split ((hM m hm').symm.trans (hM (m + 1) (by omega))) F
      obtain ⟨a, ha⟩ := ih m (Nat.lt_succ_self m) G
      obtain ⟨c, hc⟩ := ih m (Nat.lt_succ_self m) H
      refine ⟨fun i => Polynomial.X * a i + c i, fun z => ?_⟩
      rw [normalized_split G H z, ha z, hc z]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, add_mul,
        mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

open OMA.S_mo_346830

theorem OMA.solution : type_of% @OMA.S_mo_346830.main := by
  intro N hN k
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨M, n, g, hg⟩ := finite_layer_generators (N := N) k
  refine ⟨M, n, g, ?_⟩
  intro F hF
  obtain ⟨m, f, hf⟩ := hF
  obtain ⟨a, ha⟩ := hg m f
  refine ⟨a, fun z => ?_⟩
  rw [hf z]
  exact ha z
