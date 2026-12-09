import OMAStatements.S_mo_450695
import Mathlib

-- Problem: Completeness versus geodesic completeness
-- Statement: statements/mo-450695.lean (declaration OMA.S_mo_450695.main)
-- Credit: @mjkang-estrella

namespace OMA.S_mo_450695

open scoped Matrix.Norms.Elementwise Topology
open Set Filter

private theorem geodesics_complete (z : V × V) :
    ∃ γ : ℝ → V × V, γ 0 = z ∧ IsIntegralCurve γ geodesic := by
  refine ⟨fun t => (z.1 + t • z.2, z.2), by simp, ?_⟩
  intro t
  have h := (hasDerivAt_const t z.1).add ((hasDerivAt_id' t).smul_const z.2)
  simpa [geodesic, christoffel, mul_comm (z.2 1) (z.2 0)] using
    h.prodMk (hasDerivAt_const t z.2)

private theorem cartan_coordinates (t : ℝ) (z : V × Mat) :
    cartan exampleA exampleV t z =
      (![z.2 0 0, z.2 1 0],
        !![z.2 0 1, 3 * z.1 0 * (z.2 1 0 * z.2 0 1 - z.2 0 0 * z.2 1 1);
           z.2 1 1, 0]) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [cartan, exampleV]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartan, christoffel, exampleA, exampleV, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm (z.2 1 0) (z.2 0 0)]
    ring

private theorem cartan_smooth :
    ContDiff ℝ 1 (cartan exampleA exampleV 0) := by
  rw [funext (cartan_coordinates 0)]
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  · change ContDiff ℝ 1 (fun z : V × Mat => fun (i j : Fin 2) =>
      (!![z.2 0 1, 3 * z.1 0 * (z.2 1 0 * z.2 0 1 - z.2 0 0 * z.2 1 1);
          z.2 1 1, 0] : Mat) i j)
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private noncomputable def reciprocal (t : ℝ) : ℝ := (1 - t)⁻¹

private noncomputable def escapeCurve (t : ℝ) : V × Mat :=
  (![reciprocal t, t], !![(reciprocal t)^2, 2 * (reciprocal t)^3; 1, 0])

private theorem escapeCurve_zero : escapeCurve 0 = initialFrame := by
  simp [escapeCurve, reciprocal, initialFrame]

private theorem escapeCurve_invertible {t : ℝ} (ht : t < 1) :
    Matrix.det (escapeCurve t).2 ≠ 0 := by
  have hr : reciprocal t ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ht.ne')
  simpa [escapeCurve, Matrix.det_fin_two] using
    mul_ne_zero (by norm_num : -(2 : ℝ) ≠ 0) (pow_ne_zero 3 hr)

private theorem escapeCurve_derivative {t : ℝ} (ht : t < 1) :
    HasDerivAt escapeCurve (cartan exampleA exampleV t (escapeCurve t)) t := by
  have hr : HasDerivAt reciprocal (reciprocal t ^ 2) t := by
    change HasDerivAt (fun s : ℝ => (1 - s)⁻¹) (((1 - t)⁻¹) ^ 2) t
    simpa [inv_pow, div_eq_mul_inv] using
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).fun_inv (sub_ne_zero.mpr ht.ne')
  have hp : HasDerivAt (fun s => reciprocal s ^ 2) (2 * reciprocal t ^ 3) t := by
    rw [show 2 * reciprocal t ^ 3 = (↑(2 : ℕ) : ℝ) *
      reciprocal t ^ ((2 : ℕ) - 1) * reciprocal t ^ 2 by norm_num; ring]
    exact hr.fun_pow 2
  have hq : HasDerivAt (fun s => 2 * reciprocal s ^ 3) (6 * reciprocal t ^ 4) t := by
    rw [show 6 * reciprocal t ^ 4 = 2 * ((↑(3 : ℕ) : ℝ) *
      reciprocal t ^ ((3 : ℕ) - 1) * reciprocal t ^ 2) by norm_num; ring]
    exact (hr.fun_pow 3).const_mul 2
  have hx : HasDerivAt (fun s => (![reciprocal s, s] : V)) ![reciprocal t ^ 2, 1] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using hr
    · simpa using hasDerivAt_id' t
  have hE : HasDerivAt (fun s => (!![reciprocal s ^ 2, 2 * reciprocal s ^ 3; 1, 0] : Mat))
      !![2 * reciprocal t ^ 3, 6 * reciprocal t ^ 4; 0, 0] t := by
    change HasDerivAt (fun s => fun (i j : Fin 2) =>
      (!![reciprocal s ^ 2, 2 * reciprocal s ^ 3; 1, 0] : Mat) i j)
      (fun (i j : Fin 2) => (!![2 * reciprocal t ^ 3, 6 * reciprocal t ^ 4; 0, 0] : Mat) i j) t
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · simpa using hp
    · simpa using hq
    · simpa using hasDerivAt_const t (1 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
  have hfield : cartan exampleA exampleV t (escapeCurve t) =
      (![reciprocal t ^ 2, 1], !![2 * reciprocal t ^ 3, 6 * reciprocal t ^ 4; 0, 0]) := by
    rw [cartan_coordinates]
    apply Prod.ext
    · simp [escapeCurve]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [escapeCurve]
      ring
  rw [hfield]
  exact hx.prodMk hE

private theorem agrees_before_one {γ : ℝ → V × Mat} (hγ : IsIntegralCurve γ
    (cartan exampleA exampleV)) (hstart : γ 0 = initialFrame) :
    EqOn γ escapeCurve (Iio 1) := by
  let interval := Iio (1 : ℝ)
  have : PreconnectedSpace interval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Iio
  have hc : ContinuousOn escapeCurve interval :=
    fun t ht => (escapeCurve_derivative ht).continuousAt.continuousWithinAt
  let equality : Set interval := {t | γ t = escapeCurve t}
  have hclosed : IsClosed equality :=
    isClosed_eq (hγ.continuous.comp continuous_subtype_val)
      (continuousOn_iff_continuous_domRestrict.mp hc)
  have hopen : IsOpen equality := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have localEq : γ =ᶠ[𝓝 (t : ℝ)] escapeCurve := by
      obtain ⟨K, neighborhood, hn, hLip⟩ := cartan_smooth.locallyLipschitz (γ t)
      have hγn : ∀ᶠ s in 𝓝 (t : ℝ), γ s ∈ neighborhood :=
        hγ.continuous.continuousAt.preimage_mem_nhds hn
      have hEn : ∀ᶠ s in 𝓝 (t : ℝ), escapeCurve s ∈ neighborhood :=
        (escapeCurve_derivative t.property).continuousAt.preimage_mem_nhds (by
          change γ t = escapeCurve t at ht
          rwa [← ht])
      have ht' : ∀ᶠ s in 𝓝 (t : ℝ), s < 1 := isOpen_Iio.mem_nhds t.property
      exact ODE_solution_unique_of_eventually (v := cartan exampleA exampleV)
        (s := fun _ => neighborhood) (Eventually.of_forall fun _ => hLip)
        (hγn.mono fun s hs => ⟨hγ s, hs⟩)
        ((ht'.and hEn).mono fun _ hs => ⟨escapeCurve_derivative hs.1, hs.2⟩) ht
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds localEq
  have hnonempty : equality.Nonempty :=
    ⟨⟨0, by norm_num [interval]⟩, hstart.trans escapeCurve_zero.symm⟩
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ hnonempty
  intro t ht
  have hm : (⟨t, ht⟩ : interval) ∈ equality := by rw [hall]; trivial
  exact hm

private theorem no_global_curve {γ : ℝ → V × Mat} (hstart : γ 0 = initialFrame)
    (hγ : IsIntegralCurve γ (cartan exampleA exampleV)) : False := by
  let g : ℝ → ℝ := fun t => (1 - t) * (γ t).1 0
  have hg : Continuous g :=
    (continuous_const.sub continuous_id).mul ((continuous_apply 0).comp hγ.continuous.fst)
  have hclosed : IsClosed {t | g t = 1} := isClosed_eq hg continuous_const
  have hagree := agrees_before_one hγ hstart
  have hsubset : Iio (1 : ℝ) ⊆ {t | g t = 1} := by
    intro t ht
    change (1 - t) * (γ t).1 0 = 1
    rw [hagree ht]
    have ht' : t < 1 := ht
    simpa [escapeCurve, reciprocal] using mul_inv_cancel₀ (sub_ne_zero.mpr ht'.ne')
  have hlimit : (1 : ℝ) ∈ closure (Iio (1 : ℝ)) := by simp [closure_Iio]
  have h_one : g 1 = 1 := closure_minimal hsubset hclosed hlimit
  norm_num [g] at h_one

theorem main_proof :
    (∀ z : V × V, ∃ γ : ℝ → V × V,
      γ 0 = z ∧ IsIntegralCurve γ geodesic) ∧
    Matrix.det initialFrame.2 ≠ 0 ∧
    (¬ ∃ γ : ℝ → V × Mat,
      γ 0 = initialFrame ∧
      IsIntegralCurve γ (cartan exampleA exampleV) ∧
      ∀ t, Matrix.det (γ t).2 ≠ 0) := by
  refine ⟨geodesics_complete, ?_, ?_⟩
  · rw [← escapeCurve_zero]
    exact escapeCurve_invertible (by norm_num)
  · rintro ⟨γ, hstart, hγ, _⟩
    exact no_global_curve hstart hγ

end OMA.S_mo_450695

theorem OMA.solution : type_of% @OMA.S_mo_450695.main := OMA.S_mo_450695.main_proof
