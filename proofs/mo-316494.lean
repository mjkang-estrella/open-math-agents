import OMAStatements.S_mo_316494
import Mathlib

-- Problem: Diagonal is representable then composition is representable
-- Statement: statements/mo-316494.lean (declaration OMA.S_mo_316494.main)
-- Credit: @mjkang-estrella

open scoped Manifold ContDiff Topology
open Filter Set

namespace OMA.S_mo_316494

open SmoothManifold (Hom line plane)

universe t u

lemma projection_representable : Representable.{t,u,0,0} p := by
  intro N g
  let P := N.prod line
  let charted : ChartedSpace P.model P.carrier := P.charted
  let π : Hom P N := SmoothManifold.fst N line
  let ρ : Hom P line := SmoothManifold.snd N line
  let left : Hom P plane :=
    ⟨fun x => (g x.1, x.2), (g.comp π).contMDiff.prodMk_space ρ.contMDiff⟩
  refine ⟨P, left, π, rfl, ?_⟩
  intro T a b hab
  let y : Hom T line := ⟨fun x => (a x).2, contDiff_snd.contMDiff.comp a.contMDiff⟩
  let k : Hom T P := SmoothManifold.pair b y
  refine ⟨k, ⟨?_, rfl⟩, ?_⟩
  · apply ContMDiffMap.ext
    intro x
    have h := DFunLike.congr_fun hab x
    change (a x).1 = g (b x) at h
    change (g (b x), (a x).2) = a x
    exact Prod.ext h.symm rfl
  · rintro lift ⟨hl, hr⟩
    apply ContMDiffMap.ext
    intro x
    have hρ := congrArg Prod.snd (DFunLike.congr_fun hl x)
    have hπ := DFunLike.congr_fun hr x
    exact Prod.ext hπ hρ

lemma diagonal_pullback :
    IsPullback.{t,0,0,0,0} F F (P := line) ContMDiffMap.id ContMDiffMap.id := by
  refine ⟨rfl, ?_⟩
  intro T a b hab
  have h : a = b := ContMDiffMap.ext fun x =>
    congrArg Prod.fst (DFunLike.congr_fun hab x)
  exact ⟨a, ⟨rfl, h⟩, fun _ hl => hl.1⟩

lemma identity_representable :
    Representable.{t,u,0,0} (ContMDiffMap.id : Hom line line) := by
  intro N g
  refine ⟨N, g, ContMDiffMap.id, rfl, ?_⟩
  intro T a b hab
  exact ⟨b, ⟨hab.symm, rfl⟩, fun _ hl => hl.2⟩

/-- Differentiating a map into the two axes at a preimage of their intersection
keeps every derivative vector in the two axes. -/
lemma derivative_mem_axes {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ × ℝ} {z : E} {D : E →L[ℝ] (ℝ × ℝ)}
    (hD : HasFDerivAt H D z) (hz : H z = 0)
    (haxes : ∀ x, (H x).1 * (H x).2 = 0) (v : E) :
    (D v).1 * (D v).2 = 0 := by
  let curve : ℝ → E := fun s => z + s • v
  have hcurve : HasDerivAt curve v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
  have hcurve₀ : curve 0 = z := by simp [curve]
  have hc : HasDerivAt (H ∘ curve) (D v) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hcurve hcurve₀.symm
  have hzero : (H ∘ curve) 0 = 0 := by simp [Function.comp_apply, hcurve₀, hz]
  have hclosed : IsClosed {y : ℝ × ℝ | y.1 * y.2 = 0} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  apply hclosed.mem_of_tendsto hc.tendsto_slope
  apply Filter.Eventually.of_forall
  intro s
  change (slope (H ∘ curve) 0 s).1 * (slope (H ∘ curve) 0 s).2 = 0
  simp only [slope_def_module, sub_zero, hzero, Function.comp_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  rw [mul_mul_mul_comm, haxes, mul_zero]

lemma no_crossing_lifts {P : SmoothManifold.{u}} (j : Hom P plane)
    (hj : ∀ x, (j x).1 * (j x).2 = 0)
    (a b : Hom line P) (hw : a 0 = b 0)
    (ha : ∀ s : ℝ, j (a s) = (s, 0))
    (hb : ∀ s : ℝ, j (b s) = (0, s)) : False := by
  let w := a 0
  let c := extChartAt 𝓘(ℝ, P.model) w
  let z := c w
  let H : P.model → ℝ × ℝ := j ∘ c.symm
  have hrange : range 𝓘(ℝ, P.model) = univ := by
    rw [modelWithCornersSelf_coe, range_id]
  have hH : ContMDiffAt 𝓘(ℝ, P.model) 𝓘(ℝ, ℝ × ℝ) ∞ H z := by
    have hs := contMDiffAt_iff_source.mp (j.contMDiff.contMDiffAt (x := w))
    simpa only [hrange, contMDiffWithinAt_univ] using hs
  have hz : H z = 0 := by
    change j (c.symm (c w)) = (0, 0)
    rw [extChartAt_to_inv]
    exact ha 0
  let D := fderiv ℝ H z
  have hD : HasFDerivAt H D z :=
    (hH.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have lift_derivative (γ : Hom line P) (hγ : γ 0 = w)
      {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hf : HasDerivAt f v 0)
      (hproj : ∀ s, j (γ s) = f s) :
      ∃ d : P.model, D d = v := by
    let g : ℝ → P.model := c ∘ γ
    have hc : ContMDiffAt 𝓘(ℝ, P.model) 𝓘(ℝ, P.model) ∞ c w :=
      contMDiffAt_extChartAt
    have hg : ContDiffAt ℝ ∞ g 0 :=
      ((hc.comp_of_eq (γ.contMDiff.contMDiffAt (x := 0)) hγ)).contDiffAt
    have hg' : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiableAt (by simp)).hasDerivAt
    have hg₀ : z = g 0 := by change c w = c (γ 0); rw [hγ]
    have hcomp := hD.comp_hasDerivAt_of_eq 0 hg' hg₀
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ c.source := by
      have ht := γ.contMDiff.continuous.continuousAt (x := (0 : ℝ))
      apply ht.preimage_mem_nhds
      rw [hγ]
      exact extChartAt_source_mem_nhds w
    have heq : f =ᶠ[𝓝 (0 : ℝ)] H ∘ g := by
      filter_upwards [hnear] with s hs
      change f s = j (c.symm (c (γ s)))
      rw [c.left_inv hs, hproj]
    exact ⟨deriv g 0, (hcomp.congr_of_eventuallyEq heq).unique hf⟩
  have haxis₁ : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have haxis₂ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  obtain ⟨v₁, hv₁⟩ := lift_derivative a rfl haxis₁ ha
  obtain ⟨v₂, hv₂⟩ := lift_derivative b hw.symm haxis₂ hb
  have hsum : D (v₁ + v₂) = (1, 1) := by simp [hv₁, hv₂]
  have h := derivative_mem_axes hD hz (fun x => hj (c.symm x)) (v₁ + v₂)
  rw [hsum] at h
  norm_num at h

lemma bad_base_change : ¬ HasPullback.{0,u,0,0,0} (F.comp p) q := by
  rintro ⟨P, left, right, hcomm, hlift⟩
  have haxes (x : P.carrier) : (right x).1 * (right x).2 = 0 := by
    have h := congrArg Prod.snd (DFunLike.congr_fun hcomm x)
    exact h.symm
  let zero : Hom line plane := ContMDiffMap.const (0, 0)
  let vertical : Hom line plane :=
    ⟨fun s => (0, s), (contDiff_const.prodMk contDiff_id).contMDiff⟩
  have hcone₁ : (F.comp p).comp F = q.comp F := by
    apply ContMDiffMap.ext
    intro s
    change (s, 0) = (s, s * 0)
    rw [mul_zero]
  have hcone₂ : (F.comp p).comp zero = q.comp vertical := by
    apply ContMDiffMap.ext
    intro s
    change (0, 0) = (0, 0 * s)
    rw [zero_mul]
  have hcone₀ : (F.comp p).comp zero = q.comp zero := by
    apply ContMDiffMap.ext
    intro s
    change ((0 : ℝ), (0 : ℝ)) = (0, 0 * 0)
    rw [zero_mul]
  obtain ⟨a, ⟨hal, har⟩, _⟩ := hlift line F F hcone₁
  obtain ⟨b, ⟨hbl, hbr⟩, _⟩ := hlift line zero vertical hcone₂
  have ha (s : ℝ) : right (a s) = (s, 0) := DFunLike.congr_fun har s
  have hb (s : ℝ) : right (b s) = (0, s) := DFunLike.congr_fun hbr s
  obtain ⟨c, _, hc⟩ := hlift line zero zero hcone₀
  have ha₀ : (ContMDiffMap.const (a 0) : Hom line P) = c := by
    apply hc
    constructor
    · exact ContMDiffMap.ext fun _ => DFunLike.congr_fun hal 0
    · exact ContMDiffMap.ext fun _ => ha 0
  have hb₀ : (ContMDiffMap.const (b 0) : Hom line P) = c := by
    apply hc
    constructor
    · exact ContMDiffMap.ext fun _ => DFunLike.congr_fun hbl 0
    · exact ContMDiffMap.ext fun _ => hb 0
  have hw : a 0 = b 0 := DFunLike.congr_fun (ha₀.trans hb₀.symm) 0
  exact no_crossing_lifts right haxes a b hw ha hb

end OMA.S_mo_316494

theorem OMA.solution : type_of% @OMA.S_mo_316494.main :=
  ⟨OMA.S_mo_316494.projection_representable, OMA.S_mo_316494.diagonal_pullback,
    OMA.S_mo_316494.identity_representable, OMA.S_mo_316494.bad_base_change⟩
