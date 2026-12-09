import OMAStatements.S_mo_480715
import Mathlib

namespace OMA.S_mo_480715

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

-- Right translations preserve normalized left Haar measure by uniqueness.
theorem haar_right : μ.IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure (μ.map (· * g)) :=
    μ.isProbabilityMeasure_map (continuous_mul_const g).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ μ

theorem haar_inv [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  have : μ.inv.IsHaarMeasure := ⟨⟩
  have : IsProbabilityMeasure μ.inv :=
    μ.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ μ⟩

theorem compact_swap (K : G → G → ℝ) (hK : Continuous (Function.uncurry K)) :
    (∫ x, (∫ y, K x y ∂μ) ∂μ) = ∫ y, (∫ x, K x y ∂μ) ∂μ :=
  integral_integral_swap_of_hasCompactSupport hK (HasCompactSupport.of_compactSpace _)

theorem zero_of_integral_sq {f : G → ℝ} (hf : Continuous f)
    (hz : (∫ x, f x ^ 2 ∂μ) = 0) (x : G) : f x = 0 := by
  have hcont : Continuous (fun y => f y ^ 2) := hf.pow _
  have hint := hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y)) hint).mp hz
  have hfun := (hcont.ae_eq_iff_eq μ continuous_zero).mp hae
  have hx : f x ^ 2 = 0 := congrFun hfun x
  exact mul_self_eq_zero.mp (by simpa only [pow_two] using hx)

noncomputable def pairConvolution (μ : Measure G) (f g : G → ℝ) (p : G) : ℝ :=
  ∫ y, f y * g (y⁻¹ * p) ∂μ

theorem continuous_pairConvolution (f g : G → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairConvolution μ f g) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (f := fun p y => f y * g (y⁻¹ * p))
    (k := Set.univ) isCompact_univ
  · exact Continuous.continuousOn (by
      exact (hf.comp continuous_snd).mul
        (hg.comp (continuous_snd.inv.mul continuous_fst)))
  · simp

theorem pairConvolution_assoc (f g h : G → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (p : G) :
    pairConvolution μ (pairConvolution μ f g) h p =
      pairConvolution μ f (pairConvolution μ g h) p := by
  calc
    pairConvolution μ (pairConvolution μ f g) h p =
        ∫ z, (∫ y, (f y * g (y⁻¹ * z)) * h (z⁻¹ * p) ∂μ) ∂μ := by
      simp only [pairConvolution, integral_mul_const]
    _ = ∫ y, (∫ z, (f y * g (y⁻¹ * z)) * h (z⁻¹ * p) ∂μ) ∂μ := by
      apply compact_swap
      exact ((hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))).mul
        (hh.comp (continuous_fst.inv.mul continuous_const))
    _ = pairConvolution μ f (pairConvolution μ g h) p := by
      apply integral_congr_ae
      filter_upwards with y
      change (∫ z, (f y * g (y⁻¹ * z)) * h (z⁻¹ * p) ∂μ) =
        f y * (∫ z, g z * h (z⁻¹ * (y⁻¹ * p)) ∂μ)
      rw [← integral_const_mul]
      simpa only [mul_inv_rev, inv_mul_cancel_left, mul_assoc] using
        (integral_mul_left_eq_self (μ := μ)
          (fun z => (f y * g (y⁻¹ * z)) * h (z⁻¹ * p)) y).symm

theorem pairConvolution_central [μ.IsInvInvariant] (f g : G → ℝ)
    (hf : ∀ x y, f (x * y) = f (y * x)) (p : G) :
    pairConvolution μ f g p = pairConvolution μ g f p := by
  calc
    pairConvolution μ f g p =
        ∫ y, f (p * y⁻¹) * g ((p * y⁻¹)⁻¹ * p) ∂μ := by
      rw [integral_inv_eq_self (fun z => f (p * z) * g ((p * z)⁻¹ * p)) μ]
      exact (integral_mul_left_eq_self (μ := μ) (fun z => f z * g (z⁻¹ * p)) p).symm
    _ = pairConvolution μ g f p := by
      apply integral_congr_ae
      filter_upwards with y
      simp [mul_inv_rev, mul_assoc, hf p y⁻¹, mul_comm]

-- The convolution with the inverse pullback detects any nonzero real central function.
theorem exists_pairConvolution_self_ne_zero [μ.IsInvInvariant]
    {f : G → ℝ} (hf : Continuous f) (hfcentral : ∀ x y, f (x * y) = f (y * x))
    (hnonzero : ∃ x, f x ≠ 0) : ∃ q, pairConvolution μ f f q ≠ 0 := by
  let r : G → ℝ := fun x => f x⁻¹
  let B := pairConvolution μ f r
  have hr : Continuous r := hf.comp continuous_inv
  have hB : Continuous B := continuous_pairConvolution f r hf hr
  have hBformula (p : G) : B p = ∫ y, f y * f (p⁻¹ * y) ∂μ := by
    simp [B, r, pairConvolution, mul_inv_rev]
  have hBsymm (p : G) : B p⁻¹ = B p := by
    rw [hBformula, hBformula]
    simpa only [inv_inv, mul_inv_cancel_left, mul_comm] using
      (integral_mul_left_eq_self (μ := μ) (fun y => f y * f (p * y)) p⁻¹).symm
  have hB1 : B 1 ≠ 0 := by
    intro h
    have hs : (∫ x, f x ^ 2 ∂μ) = 0 := by simpa [hBformula, pow_two] using h
    obtain ⟨x, hx⟩ := hnonzero
    exact hx (zero_of_integral_sq hf hs x)
  have hsquare : pairConvolution μ B B 1 ≠ 0 := by
    intro h
    apply hB1
    apply zero_of_integral_sq (μ := μ) hB _ 1
    simpa [pairConvolution, hBsymm, pow_two] using h
  by_contra! hzero
  apply hsquare
  have hcomm : pairConvolution μ r f = B :=
    funext fun p => (pairConvolution_central f r hfcentral p).symm
  calc
    pairConvolution μ B B 1 =
        pairConvolution μ f (pairConvolution μ r B) 1 :=
      pairConvolution_assoc f r B hf hr hB 1
    _ = pairConvolution μ f (pairConvolution μ f (pairConvolution μ r r)) 1 := by
      congr 1
      funext p
      change pairConvolution μ r (pairConvolution μ f r) p = _
      rw [← pairConvolution_assoc r f r hr hf hr, hcomm]
      exact pairConvolution_assoc f r r hf hr hr p
    _ = pairConvolution μ (pairConvolution μ f f) (pairConvolution μ r r) 1 :=
      (pairConvolution_assoc f f _ hf hf (continuous_pairConvolution r r hr hr) 1).symm
    _ = 0 := by
      have hzeroFun : pairConvolution μ f f = 0 := funext hzero
      rw [hzeroFun]
      simp [pairConvolution]

-- Integrate one free shift at a time. Every shift contributes the same Haar mean.
theorem average_tail [μ.IsMulRightInvariant] (F : G → ℝ) (hF : Continuous F)
    (n : ℕ) (B : G → ℝ) (hB : Continuous B) (c : ℝ)
    (hconstant : ∀ shifts : List G, shifts.length = n →
      (∫ x, B x * (shifts.map (fun a => F (a * x))).prod ∂μ) = c) :
    (∫ x, B x ∂μ) * (∫ x, F x ∂μ) ^ n = c := by
  induction n generalizing B with
  | zero => simpa using hconstant [] rfl
  | succ n ih =>
    let A := ∫ x, F x ∂μ
    have htail (shifts : List G) (hlen : shifts.length = n) :
        (∫ x, (B x * A) * (shifts.map (fun a => F (a * x))).prod ∂μ) = c := by
      let C : G → ℝ := fun x => B x * (shifts.map (fun a => F (a * x))).prod
      have hC : Continuous C :=
        hB.mul (continuous_list_prod shifts
          (fun a _ => hF.comp (continuous_const.mul continuous_id)))
      calc
        (∫ x, (B x * A) * (shifts.map (fun a => F (a * x))).prod ∂μ) =
            ∫ x, C x * A ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          dsimp [C]
          ring
        _ = ∫ x, (∫ a, C x * F (a * x) ∂μ) ∂μ := by
          simp_rw [integral_const_mul, integral_mul_right_eq_self, A]
        _ = ∫ a, (∫ x, C x * F (a * x) ∂μ) ∂μ := by
          apply compact_swap
          exact (hC.comp continuous_fst).mul (hF.comp (continuous_snd.mul continuous_fst))
        _ = ∫ _ : G, c ∂μ := by
          apply integral_congr_ae
          filter_upwards with a
          rw [← hconstant (a :: shifts) (by simp [hlen])]
          apply integral_congr_ae
          filter_upwards with x
          simp only [C, List.map_cons, List.prod_cons]
          ring
        _ = c := by simp
    have havg := ih (fun x => B x * A) (hB.mul continuous_const) htail
    rw [integral_mul_const] at havg
    simpa only [A, mul_assoc, pow_succ'] using havg

-- Equal correlations force the squared difference of any translate to have zero integral.
theorem constant_of_pair_correlation (F : G → ℝ) (hF : Continuous F)
    (hcorr : ∀ a b : G,
      (∫ x, F (a * x) * F (b * x) ∂μ) = ∫ x, F x * F x ∂μ) (a : G) :
    F a = F 1 := by
  have hc : Continuous (fun x => F (a * x)) := hF.comp (continuous_const.mul continuous_id)
  have hintegrable (g : G → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have haa : Integrable (fun x => F (a * x) * F (a * x)) μ :=
    hintegrable _ (hc.mul hc)
  have hcrossScaled : Integrable (fun x => 2 * (F (a * x) * F x)) μ :=
    hintegrable _ (continuous_const.mul (hc.mul hF))
  have hdiff : Integrable (fun x => F (a * x) * F (a * x) - 2 * (F (a * x) * F x)) μ :=
    haa.sub hcrossScaled
  have hzero : (∫ x, (F (a * x) - F x) ^ 2 ∂μ) = 0 := by
    calc
      (∫ x, (F (a * x) - F x) ^ 2 ∂μ) =
          ∫ x, (F (a * x) * F (a * x) - 2 * (F (a * x) * F x)) + F x * F x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = 0 := by
        have hff : Integrable (fun x => F x * F x) μ := hintegrable _ (hF.mul hF)
        rw [integral_add hdiff hff, integral_sub haa hcrossScaled, integral_const_mul, hcorr a a]
        have hcross := hcorr a 1
        simp only [one_mul] at hcross
        rw [hcross]
        ring
  have hpoint : F (a * 1) - F 1 = 0 := zero_of_integral_sq (hc.sub hF) hzero 1
  exact sub_eq_zero.mp (by simpa only [mul_one] using hpoint)

theorem mul_of_alternating [μ.IsInvInvariant] [μ.IsMulRightInvariant]
    (k : ℕ) (hk : 2 ≤ k) (f h : ContinuousMap G ℝ)
    (hcentral : ∀ a b : G, f (a * b) = f (b * a))
    (heq : ∀ pairs : List (G × G), pairs.length = k →
      (∫ x : G, (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod ∂μ) =
        h ((pairs.map (fun ab => ab.1 * ab.2)).prod)) (y z : G) :
    f y * f z = f 1 * f (y * z) := by
  classical
  by_cases hfzero : ∀ x, f x = 0
  · simp [hfzero]
  obtain ⟨q, hq⟩ := exists_pairConvolution_self_ne_zero (μ := μ) f.continuous hcentral (not_forall.mp hfzero)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  let F : G → G → ℝ := fun p x => f x * f (x⁻¹ * p)
  have hF (p : G) : Continuous (F p) :=
    f.continuous.mul (f.continuous.comp (continuous_id.inv.mul continuous_const))
  have hword (shifts : List G) :
      (shifts.map (fun a => a * (a⁻¹ * q))).prod = q ^ shifts.length := by
    induction shifts with
    | nil => simp
    | cons a shifts ih =>
      rw [List.map_cons, List.prod_cons, ih, mul_inv_cancel_left, List.length_cons, pow_succ']
  have havg (p a b : G) :
      (∫ x, F p (a * x) * F p (b * x) ∂μ) * (∫ x, F q x ∂μ) ^ n =
        h ((p * p) * q ^ n) := by
    refine average_tail (F q) (hF q) n (fun x => F p (a * x) * F p (b * x)) ?_ _ ?_
    · exact ((hF p).comp (continuous_const.mul continuous_id)).mul
        ((hF p).comp (continuous_const.mul continuous_id))
    intro shifts hlen
    have hw := heq ((a, a⁻¹ * p) :: (b, b⁻¹ * p) ::
      shifts.map (fun d => (d, d⁻¹ * q))) (by simp [hlen]; omega)
    simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] at hw
    rw [hword, hlen] at hw
    simp only [mul_inv_cancel_left] at hw
    simpa only [F, mul_inv_rev, mul_assoc] using hw
  have hcorr (p a b : G) :
      (∫ x, F p (a * x) * F p (b * x) ∂μ) = ∫ x, F p x * F p x ∂μ := by
    have hq' : (∫ x, F q x ∂μ) ≠ 0 := hq
    apply mul_right_cancel₀ (pow_ne_zero n hq')
    simpa only [one_mul] using (havg p a b).trans (havg p 1 1).symm
  have hc := constant_of_pair_correlation (F (y * z)) (hF _) (hcorr _) y
  simpa [F, mul_assoc] using hc

theorem sign_of_compact_character (χ : G →* ℝ) (hχ : Continuous χ) (x : G) :
    χ x = 1 ∨ χ x = -1 := by
  obtain ⟨m, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hχ.abs.continuousOn
  have hbound (g : G) : |χ g| ≤ |χ m| := hmax (Set.mem_univ g)
  have hone : 1 ≤ |χ m| := by simpa using hbound 1
  have hsq : |χ m| * |χ m| ≤ |χ m| := by simpa only [map_mul, abs_mul] using hbound (m * m)
  have hmaxle : |χ m| ≤ 1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hsq) (lt_of_lt_of_le zero_lt_one hone)
  have hx : |χ x| = 1 := by
    apply le_antisymm ((hbound x).trans hmaxle)
    calc
      1 = |χ x| * |χ x⁻¹| := by rw [← abs_mul, ← map_mul, mul_inv_cancel, map_one, abs_one]
      _ ≤ |χ x| * 1 :=
        mul_le_mul_of_nonneg_left ((hbound x⁻¹).trans hmaxle) (abs_nonneg _)
      _ = |χ x| := mul_one _
  rcases le_total 0 (χ x) with hp | hn
  · left
    rwa [abs_of_nonneg hp] at hx
  · right
    rw [abs_of_nonpos hn] at hx
    linarith

theorem character_of_mul (f : ContinuousMap G ℝ)
    (hmul : ∀ y z, f y * f z = f 1 * f (y * z)) :
    ∃ χ : G →* ℝ, Continuous χ ∧ (∀ x, χ x = 1 ∨ χ x = -1) ∧
      (∀ x, f x = f 1 * χ x) := by
  by_cases hzero : f 1 = 0
  · have hfzero (x : G) : f x = 0 :=
      mul_self_eq_zero.mp (by simpa only [hzero, zero_mul] using hmul x x)
    exact ⟨1, continuous_const, fun x => Or.inl rfl, fun x => by simp [hfzero]⟩
  · let χ : G →* ℝ :=
      { toFun := fun x => f x / f 1
        map_one' := div_self hzero
        map_mul' := fun y z => by
          change f (y * z) / f 1 = (f y / f 1) * (f z / f 1)
          field_simp
          linarith only [hmul y z] }
    have hχ : Continuous χ := f.continuous.div_const _
    refine ⟨χ, hχ, sign_of_compact_character χ hχ, fun x => ?_⟩
    change f x = f 1 * (f x / f 1)
    field_simp

theorem alternating_value (f : ContinuousMap G ℝ) (χ : G →* ℝ)
    (hf : ∀ x, f x = f 1 * χ x) (pairs : List (G × G)) (x : G) :
    (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod =
      (f 1) ^ (2 * pairs.length) * χ ((pairs.map (fun ab => ab.1 * ab.2)).prod) := by
  induction pairs with
  | nil => simp
  | cons ab pairs ih =>
    have hcancel : χ (ab.1 * x) * χ (x⁻¹ * ab.2) = χ (ab.1 * ab.2) := by
      rw [← map_mul, mul_assoc, mul_inv_cancel_left]
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, map_mul _ (ab.1 * ab.2)]
    rw [hf (ab.1 * x), hf (x⁻¹ * ab.2), Nat.mul_succ, pow_add]
    calc
      _ = ((f 1) ^ 2 * (χ (ab.1 * x) * χ (x⁻¹ * ab.2))) *
          ((f 1) ^ (2 * pairs.length) * χ ((pairs.map (fun ab => ab.1 * ab.2)).prod)) := by ring
      _ = _ := by rw [hcancel]; ring

theorem alternating_integral (f : ContinuousMap G ℝ) (χ : G →* ℝ)
    (hf : ∀ x, f x = f 1 * χ x) (pairs : List (G × G)) :
    (∫ x : G, (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod ∂μ) =
      (f 1) ^ (2 * pairs.length) * χ ((pairs.map (fun ab => ab.1 * ab.2)).prod) := by
  simp [alternating_value f χ hf]

end OMA.S_mo_480715

open OMA.S_mo_480715 in
theorem OMA.solution : type_of% @OMA.S_mo_480715.main := by
  intro G _ _ _ _ _ _ _ μ _ _ k hk f h
  let _ : μ.IsMulRightInvariant := haar_right
  let _ : μ.IsInvInvariant := haar_inv
  constructor
  · rintro ⟨hcentral, heq⟩
    obtain ⟨χ, hχ, hsign, hf⟩ :=
      character_of_mul f (mul_of_alternating k hk f h hcentral heq)
    refine ⟨χ, hχ, hsign, hf, fun x => ?_⟩
    let pairs : List (G × G) := (x, 1) :: List.replicate (k - 1) (1, 1)
    have hlen : pairs.length = k := by
      simp only [pairs, List.length_cons, List.length_replicate]
      omega
    have hword : (pairs.map (fun ab => ab.1 * ab.2)).prod = x := by simp [pairs]
    simpa only [hlen, hword] using
      (heq pairs hlen).symm.trans (alternating_integral f χ hf pairs)
  · rintro ⟨χ, _, _, hf, hh⟩
    refine ⟨fun a b => ?_, fun pairs hlen => ?_⟩
    · rw [hf (a * b), hf (b * a), map_mul, map_mul, mul_comm (χ a) (χ b)]
    · rw [alternating_integral f χ hf, hlen, hh]
