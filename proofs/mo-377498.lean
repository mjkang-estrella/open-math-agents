import OMAStatements.S_mo_377498

open OMA.S_mo_377498 MeasureTheory Set
open scoped NNReal

namespace OMA.S_mo_377498.Rotation

private theorem excludes : ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (B : WienerPair P d) (T : ℝ → Ω → ℝ),
    (∀ a, Stopping B.F (T a)) → (∀ a, Integrable (T a) P) →
    (∀ a, ∀ᵐ ω ∂P, IsLeast {t | 0 ≤ t ∧ ‖rot B.W B.Z a t ω‖ = 1} (T a ω)) →
    ∀ j : Fin d, ¬ WienerD12 P (fun a ω => rot B.W B.Z a (T a ω) ω j) := by
  intro Ω _ P _ d B T hst hT hfirst j
  rintro ⟨C,hC,hD⟩
  let X := fun a ω => rot B.W B.Z a (T a ω) ω j
  let distT := fun a b => ∫ ω, |T a ω - T b ω| ∂P
  have hi a b := B.isometry a b (T a) (T b) (hst a) (hst b) (hT a) (hT b) j
  have var (a : ℝ) : (∫ ω, X a ω * X a ω ∂P) = ∫ ω, T a ω ∂P := by
    simpa [X] using (hi a a).2
  have bound (a h : ℝ) (hp : 0 < h) (hh : h ≤ 1) : distT (a+h) a ≤ C*h^2 := by
    let b := a+h
    have cross := (hi b a).2
    change (∫ ω, X b ω * X a ω ∂P) = _ at cross
    have expan : (∫ ω, (X b ω-X a ω)^2 ∂P) =
        (∫ ω, T b ω ∂P) + (∫ ω, T a ω ∂P) - 2*(∫ ω, X b ω*X a ω ∂P) := by
      simp_rw [show ∀ u v : ℝ, (u-v)^2=u*u+v*v-2*(u*v) by intros; ring]
      have hiX (r s : ℝ) : Integrable (fun ω => X r ω * X s ω) P := (hi r s).1
      rw [integral_sub (f := fun ω => X b ω*X b ω + X a ω*X a ω) (g := fun ω => 2*(X b ω*X a ω))
        ((hiX b b).add (hiX a a)) ((hiX b a).const_mul 2),
        integral_add (hiX b b) (hiX a a),integral_const_mul,var,var]
    have himin : Integrable (fun ω => min (T b ω) (T a ω)) P := by
      exact (hT b).inf (hT a)
    have absE : distT b a = (∫ ω, T b ω ∂P) + (∫ ω, T a ω ∂P) -
        2*(∫ ω, min (T b ω) (T a ω) ∂P) := by
      unfold distT
      simp_rw [show ∀ u v : ℝ, |u-v|=u+v-2*min u v by
        intro u v; rcases le_total u v with hh | hh
        · rw [abs_of_nonpos (sub_nonpos.mpr hh),min_eq_left hh]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hh),min_eq_right hh]; ring]
      rw [integral_sub (f := fun ω => T b ω + T a ω) ((hT b).add (hT a)) (himin.const_mul 2),integral_add (hT b) (hT a),integral_const_mul]
    have hmin : 0 ≤ ∫ ω, min (T b ω) (T a ω) ∂P := integral_nonneg fun ω => le_min ((hst b).1 ω) ((hst a).1 ω)
    have hd := hD a h hp hh
    change (∫ ω, (X b ω-X a ω)^2 ∂P) ≤ _ at hd
    rw [expan,cross] at hd
    change distT b a ≤ _
    rw [absE]
    nlinarith [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (b-a))) hmin]
  have tri (a b c : ℝ) : distT a c ≤ distT a b + distT b c := by
    unfold distT
    rw [← integral_add (f := fun ω => |T a ω - T b ω|) (g := fun ω => |T b ω - T c ω|) ((hT a).sub (hT b)).abs ((hT b).sub (hT c)).abs]
    exact integral_mono ((hT a).sub (hT c)).abs (((hT a).sub (hT b)).abs.add ((hT b).sub (hT c)).abs)
      (fun ω => abs_sub_le _ _ _)
  let q := Real.pi/2
  have hq : 0 < q := by dsimp [q]; positivity
  have hzero : distT q 0 = 0 := by
    have hnon : 0 ≤ distT q 0 := integral_nonneg (fun _ => abs_nonneg _)
    by_contra hn
    have hd := lt_of_le_of_ne hnon (Ne.symm hn)
    obtain ⟨N,hN⟩ := exists_nat_gt (max q (C*q^2 / distT q 0))
    have hNq := lt_of_le_of_lt (le_max_left _ _) hN
    have hNd := lt_of_le_of_lt (le_max_right _ _) hN
    have hNp : 0 < (N : ℝ) := hq.trans hNq
    let h := q / N
    have hp : 0 < h := div_pos hq hNp
    have hle : h ≤ 1 := (div_le_one hNp).mpr hNq.le
    have steps (k : ℕ) : distT (k*h) 0 ≤ k * (C*h^2) := by
      induction k with
      | zero => simp [distT]
      | succ k ih =>
        push_cast
        rw [add_mul,one_mul]
        linarith [tri (k*h+h) (k*h) 0,bound (k*h) h hp hle]
    have hlast := steps N
    have he : (N : ℝ)*h = q := by dsimp [h]; field_simp
    rw [he] at hlast
    have small := (div_lt_iff₀ hd).mp hNd
    dsimp [h] at hlast
    field_simp [ne_of_gt hNp] at hlast
    nlinarith
  have heq := (integral_eq_zero_iff_of_nonneg (μ := P) (fun ω => abs_nonneg (T q ω - T 0 ω))
    ((hT q).sub (hT 0)).abs).mp hzero
  have hbad : ∀ᵐ ω ∂P, ¬ (1 < ‖B.W 1 ω‖ ∧ ∀ t ∈ Icc 0 1, ‖B.Z t ω‖ < 1) := by
    filter_upwards [heq,B.starts,B.paths,hfirst 0,hfirst q] with ω he hs hc hf hg
    rintro ⟨hout,hin⟩
    have htt : T q ω = T 0 ω := sub_eq_zero.mp (abs_eq_zero.mp he)
    have hmem : (1 : ℝ) ∈ Icc ‖B.W 0 ω‖ ‖B.W 1 ω‖ := by simp [hs,hout.le]
    obtain ⟨t,ht,hit⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.norm hmem
    have htime : T 0 ω ≤ t := hf.2 (by simpa [rot,ht.1] using And.intro ht.1 hit)
    have hinside := hin (T q ω) ⟨(hst q).1 ω, htt ▸ htime.trans ht.2⟩
    have hex := hg.1.2
    simp [q,rot] at hex
    linarith
  exact B.supportEvent (by simpa [ae_iff] using hbad)

end OMA.S_mo_377498.Rotation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377498.main) := by
  rintro ⟨Ω,m,P,hP,d,B,T,hd,hs,hi,hf,hD⟩
  letI : IsProbabilityMeasure P := hP
  exact OMA.S_mo_377498.Rotation.excludes Ω P d B T hs hi hf ⟨0,hd⟩ (hD ⟨0,hd⟩)
