import OMAStatements.S_mse_2580732

open MeasureTheory Set Cardinal TopologicalSpace
open scoped ENNReal

namespace OMA.X_mse_2580732

lemma scale_measure (S : Set ℝ) :
    volume ((fun x : ℝ => x / 3) '' S) = ENNReal.ofReal (1 / 3) * volume S := by
  have he : (fun x : ℝ => x / 3) '' S = (fun x : ℝ => 3 * x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      change 3 * x ∈ S
      rwa [show 3 * x = y by linarith]
    · intro hx
      exact ⟨3 * x, hx, by ring⟩
  rw [he, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
  simp [abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹), one_div]

lemma translate_measure (S : Set ℝ) : volume ((fun x : ℝ => 2 + x) '' S) = volume S := by
  have he : (fun x : ℝ => 2 + x) '' S = (fun x : ℝ => -2 + x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      change -2 + x ∈ S
      rwa [show -2 + x = y by linarith]
    · intro hx
      exact ⟨-2 + x, hx, by ring⟩
  rw [he, measure_preimage_add volume (-2 : ℝ)]

lemma cantor_null : volume cantorSet = 0 := by
  have h₁ := scale_measure cantorSet
  have h₂ : volume ((fun x : ℝ => (2 + x) / 3) '' cantorSet) =
      ENNReal.ofReal (1 / 3) * volume cantorSet := by
    rw [← show (fun x : ℝ => x / 3) ∘ (fun x : ℝ => 2 + x) =
        (fun x : ℝ => (2 + x) / 3) from rfl, image_comp, scale_measure, translate_measure]
  have hf : volume cantorSet ≠ ⊤ := by
    have h := measure_mono (μ := volume) cantorSet_subset_unitInterval
    rw [Real.volume_Icc] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h := measure_union_le (μ := volume) ((fun x : ℝ => x / 3) '' cantorSet)
    ((fun x : ℝ => (2 + x) / 3) '' cantorSet)
  rw [← cantorSet_eq_union_halves, h₁, h₂] at h
  have hfinite : ENNReal.ofReal (1 / 3) * volume cantorSet ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinite, hfinite⟩) h
  rw [ENNReal.toReal_add hfinite hfinite, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
  have hz : (volume cantorSet).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := volume cantorSet)]
  exact ((ENNReal.toReal_eq_zero_iff (volume cantorSet)).1 hz).resolve_right hf

lemma measurable_card_le (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    Cardinal.mk {S : Set X // MeasurableSet S} ≤ 𝔠 := by
  obtain ⟨G, hGc, _, hG⟩ := exists_countable_basis X
  have hle : Cardinal.mk G ≤ 𝔠 :=
    (Cardinal.le_aleph0_iff_set_countable.2 hGc).trans Cardinal.aleph0_le_continuum
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum hle
  rw [← hG.borel_eq_generateFrom, ← BorelSpace.measurable_eq] at h
  exact h

end OMA.X_mse_2580732

open OMA.S_mse_2580732 OMA.X_mse_2580732

theorem OMA.solution : type_of% @OMA.S_mse_2580732.main := by
  classical
  intro M _ _ _ hne n hn
  rintro ⟨_, hsc, hcharts⟩
  letI : SecondCountableTopology M := hsc
  obtain ⟨p⟩ := hne
  obtain ⟨U, _, _, φ, hφ, hmeas⟩ := hcharts p
  let j : Fin n := ⟨0, by omega⟩
  let E (x : cantorSet) : Fin n → ℝ := fun _ => x
  have hE : Function.Injective E := fun x y h => Subtype.ext (congrFun h j)
  have hnull (S : Set cantorSet) : NullMeasurableSet (E '' S) volume := by
    apply NullMeasurableSet.of_null
    refine measure_mono_null (t := Set.pi univ (fun _ : Fin n => cantorSet)) ?_ ?_
    · rintro _ ⟨x, _, rfl⟩ i _
      exact x.property
    · rw [volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ j) cantor_null
  let F (S : Set cantorSet) : {T : Set U // MeasurableSet T} :=
    ⟨φ ⁻¹' (E '' S), hmeas _ (hnull S)⟩
  have hF : Function.Injective F := by
    intro S T h
    apply hE.image_injective
    apply hφ.surjective.preimage_injective
    exact congrArg Subtype.val h
  have hC : Cardinal.mk cantorSet = 𝔠 := by
    rw [cantorSetEquivNatToBool.cardinal_eq, Cardinal.mk_arrow, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.continuum]
  have hbig := (Cardinal.mk_le_of_injective hF).trans (measurable_card_le U)
  rw [Cardinal.mk_set, hC] at hbig
  exact (Cardinal.cantor 𝔠).not_ge hbig
