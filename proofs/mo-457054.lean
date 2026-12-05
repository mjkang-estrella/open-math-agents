import OMAStatements.S_mo_457054
import Mathlib

namespace OMA.X_mo_457054

open Filter Set
open scoped Topology

private theorem bound (Y : ℝ → ℝ) (hY : ∀ s, 0 ≤ s →
    HasDerivWithinAt Y (-(Y s)^3) (Ici 0) s) (t : ℝ) (ht : 0 < t) :
    |Y t| ≤ Real.sqrt ((2 * t)⁻¹) := by
  let z (s : ℝ) := (Y s)^2
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt z (-2 * (z s)^2) (Ici 0) s := by
    have h := HasDerivWithinAt.fun_pow (hY s hs) 2
    have he : (↑(2 : ℕ) : ℝ) * Y s ^ (2 - 1 : ℕ) * (-(Y s)^3) = -2 * (z s)^2 := by
      dsimp [z]
      norm_num
      ring
    rw [he] at h
    exact h
  have hanti : AntitoneOn z (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs ↦ (hd s hs).continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset)
      (fun s _ ↦ mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  rw [← Real.sqrt_sq_eq_abs]
  change Real.sqrt (z t) ≤ Real.sqrt ((2 * t)⁻¹)
  apply Real.sqrt_le_sqrt
  by_cases hz : z t = 0
  · rw [hz]
    positivity
  have hzt : 0 < z t := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < z s :=
    hzt.trans_le (hanti hs.1 ht.le hs.2)
  let F (s : ℝ) := (z s)⁻¹ - 2 * s
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := fun _ hs ↦ hs.1
  have hF (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt F 0 (Icc 0 t) s := by
    have hv := (((hd s hs.1).mono hsub).inv (hp s hs).ne').sub
      (((hasDerivAt_id s).const_mul 2).hasDerivWithinAt (s := Icc 0 t))
    have hval : -(-2 * (z s)^2) / (z s)^2 - 2 = 0 := by
      field_simp [(hp s hs).ne']
      <;> ring
    rw [mul_one, hval] at hv
    exact hv
  have hcont : ContinuousOn F (Icc 0 t) := fun s hs ↦ (hF s hs).continuousWithinAt
  have hmon : MonotoneOn F (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
      (fun s hs ↦ (hF s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hantiF : AntitoneOn F (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcont
      (fun s hs ↦ (hF s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hFt : F 0 = F t :=
    le_antisymm (hmon (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le)
      (hantiF (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le)
  have h0 : 0 ≤ (z 0)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hineq : 2 * t ≤ (z t)⁻¹ := by dsimp [F] at hFt; linarith
  exact (le_inv_comm₀ hzt (by positivity)).2 hineq

end OMA.X_mo_457054

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_457054.main := by
  intro X _ hX t ht
  let C := Real.sqrt ((2 * t)⁻¹)
  let f (y : ℝ) := max 0 (C + 1 - |y|)
  have hf : Continuous f := continuous_const.max (continuous_const.sub continuous_abs)
  have hz : f =ᶠ[cocompact ℝ] fun _ ↦ 0 := by
    have hc : IsCompact (Icc (-(C + 1)) (C + 1)) := isCompact_Icc
    filter_upwards [hc.compl_mem_cocompact] with x hx
    have hg : ¬ |x| ≤ C + 1 := fun h ↦ hx (abs_le.1 h)
    exact max_eq_left (by linarith [lt_of_not_ge hg])
  refine ⟨f, hf, tendsto_const_nhds.congr' hz.symm, fun hconv ↦ ?_⟩
  have hl : ∀ x, 1 ≤ f (X x t) := by
    intro x
    have h := OMA.X_mo_457054.bound (X x) (hX x) t ht
    exact (by linarith : (1 : ℝ) ≤ C + 1 - |X x t|).trans (le_max_right _ _)
  have hbad := ge_of_tendsto hconv (Eventually.of_forall hl)
  norm_num at hbad
