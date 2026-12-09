import OMAStatements.S_mo_466217

open OMA.S_mo_466217 MeasureTheory NumberField
open scoped BigOperators

noncomputable section

local instance (K : Type*) [Field K] : MeasurableSpace (Arch K) := borel _
local instance (K : Type*) [Field K] [NumberField K] : MeasurableSpace (FinitePart K) := borel _
local instance (K : Type*) [Field K] [NumberField K] (v : Prime K) :
    MeasurableSpace (Local K v) := borel _

local instance (K : Type*) [Field K] : MeasurableSpace (Arch K ⧸ zPlus K) :=
  MeasurableSpace.map QuotientGroup.mk inferInstance

local instance (K : Type*) [Field K] [NumberField K] :
    MeasurableSpace ((FinitePart K × Arch K) ⧸ zPlusAdelic K) :=
  MeasurableSpace.map QuotientGroup.mk inferInstance

theorem OMA.solution : type_of% @OMA.S_mo_466217.main := by
  intro K _ _ v μf μArch μ _ _ _ _ _ _ S hCylinder hEval hProduct g gArch G hg
    hgArch hG hFactor
  classical
  have hFinite :
      (∫ a, finiteTest K S g a ∂μf) = ∏ w : S, ∫ x, g w x ∂μ w := by
    have hMeasurableTest :
        Measurable (fun x : (w : S) → Local K w => ∏ w : S, g w (x w)) :=
      Finset.measurable_fun_prod _ fun w _ => (hg w).comp (measurable_pi_apply w)
    calc
      (∫ a, finiteTest K S g a ∂μf) =
          ∫ a, (∏ w : S, g w (evalFinite K w a)) ∂μf.restrict (cylinder K S) := by
        exact integral_indicator hCylinder
      _ = ∫ x : (w : S) → Local K w, (∏ w : S, g w (x w))
          ∂(μf.restrict (cylinder K S)).map (fun a => fun w : S => evalFinite K w a) :=
        (integral_map hEval.aemeasurable hMeasurableTest.aestronglyMeasurable).symm
      _ = ∏ w : S, ∫ x, g w x ∂μ w := by
        rw [hProduct]
        exact integral_fintype_prod_eq_prod (fun w : S => g w)
  have hQuotArch : Measurable (QuotientGroup.mk : Arch K → Arch K ⧸ zPlus K) :=
    fun _ hs => hs
  have hQuotAdelic : Measurable
      (QuotientGroup.mk : FinitePart K × Arch K → (FinitePart K × Arch K) ⧸ zPlusAdelic K) :=
    fun _ hs => hs
  have hArch :
      (∫ y, gArch y ∂archQuotientMeasure K v μArch) =
        ∫ b : Arch K, gArch (QuotientGroup.mk b) ∂μArch.restrict (strip K v) :=
    integral_map hQuotArch.aemeasurable hgArch.aestronglyMeasurable
  calc
    (∫ x, G x ∂adelicQuotientMeasure K v μf μArch) =
        ∫ x : FinitePart K × Arch K, G (QuotientGroup.mk x)
          ∂(μf.prod μArch).restrict (Set.univ ×ˢ strip K v) :=
      integral_map hQuotAdelic.aemeasurable hG.aestronglyMeasurable
    _ = ∫ x : FinitePart K × Arch K,
        finiteTest K S g x.1 * gArch (QuotientGroup.mk x.2)
        ∂μf.prod (μArch.restrict (strip K v)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => hFactor x.1 x.2)
    _ = (∫ a, finiteTest K S g a ∂μf) *
        ∫ b : Arch K, gArch (QuotientGroup.mk b) ∂μArch.restrict (strip K v) :=
      integral_prod_mul (μ := μf) (ν := μArch.restrict (strip K v))
        (finiteTest K S g) (fun b : Arch K => gArch (QuotientGroup.mk b))
    _ = (∏ w : S, ∫ x, g w x ∂μ w) * ∫ y, gArch y ∂archQuotientMeasure K v μArch := by
      rw [hFinite, hArch]

end
