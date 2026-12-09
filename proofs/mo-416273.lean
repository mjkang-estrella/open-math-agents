import OMAStatements.S_mo_416273
import Mathlib

-- Problem: Bezout theorem and real solutions
-- Statement: statements/mo-416273.lean (declaration OMA.S_mo_416273.main)
-- Credit: @mjkang-estrella

namespace OMA.S_mo_416273

open MvPolynomial

/-- pairs `(a, b)` with `a + b ≤ j` -/
def pairsLe (j : ℕ) : Finset (ℕ × ℕ) := (Finset.range (j + 1)).biUnion Finset.HasAntidiagonal.antidiagonal

lemma mem_pairsLe (j : ℕ) (p : ℕ × ℕ) : p ∈ pairsLe j ↔ p.1 + p.2 ≤ j := by
  simp only [pairsLe, Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨s, hs, rfl⟩; omega
  · intro h; exact ⟨p.1 + p.2, by omega, rfl⟩

lemma two_mul_card_pairsLe (j : ℕ) : 2 * (pairsLe j).card = (j + 1) * (j + 2) := by
  have hc : (pairsLe j).card = ∑ s ∈ Finset.range (j + 1), (s + 1) := by
    rw [pairsLe, Finset.card_biUnion]
    · simp [Finset.Nat.card_antidiagonal]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpa hpb
      exact hab (hpa.symm.trans hpb)
  rw [hc]
  clear hc
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- the exponent `(a, b)` as a finsupp -/
noncomputable def expo (p : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 p.1 + Finsupp.single 1 p.2

lemma expo_injective : Function.Injective expo := by
  intro p q h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp [expo] at h0 h1
  exact Prod.ext h0 h1

lemma finsupp_sum_two (n : Fin 2 →₀ ℕ) : (n.sum fun _ e => e) = n 0 + n 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

lemma set_eq_image (j : ℕ) :
    {n : Fin 2 →₀ ℕ | (n.sum fun _ e => e) ≤ j} = expo '' (pairsLe j : Set (ℕ × ℕ)) := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_pairsLe, finsupp_sum_two]
  constructor
  · intro h
    refine ⟨(n 0, n 1), h, ?_⟩
    ext i; fin_cases i <;> simp [expo]
  · rintro ⟨p, hp, rfl⟩
    simpa [expo] using hp

lemma two_mul_finrank (j : ℕ) :
    2 * Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ j) = (j + 1) * (j + 2) := by
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _),
    Nat.card_coe_set_eq, set_eq_image, Set.ncard_image_of_injective _ expo_injective,
    Set.ncard_coe_finset, two_mul_card_pairsLe]

/-- a point of the plane as a valuation of the two variables -/
def pt (z : ℝ × ℝ) : Fin 2 → ℝ := ![z.1, z.2]

/-- a linear polynomial vanishing at `q` but not at `p` (when `p ≠ q`) -/
noncomputable def linSep (p q : ℝ × ℝ) : MvPolynomial (Fin 2) ℝ :=
  if p.1 = q.1 then X 1 - C q.2 else X 0 - C q.1

lemma linSep_totalDegree (p q : ℝ × ℝ) : (linSep p q).totalDegree ≤ 1 := by
  unfold linSep
  split_ifs
  · refine (totalDegree_sub _ _).trans ?_
    simp
  · refine (totalDegree_sub _ _).trans ?_
    simp

lemma linSep_eval_self (p q : ℝ × ℝ) : eval (pt q) (linSep p q) = 0 := by
  unfold linSep
  split_ifs <;> simp [pt]

lemma linSep_eval_ne (p q : ℝ × ℝ) (h : q ≠ p) : eval (pt p) (linSep p q) ≠ 0 := by
  unfold linSep
  split_ifs with h1
  · simp only [pt, map_sub, eval_X, eval_C, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    intro h2
    exact h (Prod.ext h1.symm (by linarith))
  · simp only [pt, map_sub, eval_X, eval_C, Matrix.cons_val_zero]
    intro h2
    exact h1 (by linarith)

lemma exists_interp (T : Finset (ℝ × ℝ)) (p : ℝ × ℝ) :
    ∃ e : MvPolynomial (Fin 2) ℝ, e.totalDegree ≤ T.card ∧ eval (pt p) e = 1 ∧
      ∀ q ∈ T, q ≠ p → eval (pt q) e = 0 := by
  classical
  set P := ∏ q ∈ T.erase p, linSep p q with hP
  have hPp : eval (pt p) P ≠ 0 := by
    rw [hP, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q hq => linSep_eval_ne p q (Finset.ne_of_mem_erase hq)
  refine ⟨C (eval (pt p) P)⁻¹ * P, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun q _ => linSep_totalDegree p q).trans ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [map_mul, eval_C]
    exact inv_mul_cancel₀ hPp
  · intro q hq hqp
    have hPq : eval (pt q) P = 0 := by
      rw [hP, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hqp, hq⟩) (linSep_eval_self p q)
    rw [map_mul, hPq, mul_zero]

/-- evaluation at the points of a finite set -/
noncomputable def evT (T : Finset (ℝ × ℝ)) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] (T → ℝ) :=
  LinearMap.pi fun q : T => (aeval (pt q.1)).toLinearMap

lemma evT_apply (T : Finset (ℝ × ℝ)) (f : MvPolynomial (Fin 2) ℝ) (q : T) :
    evT T f q = eval (pt q.1) f := by
  simp [evT]

/-- polynomials of total degree at most `j` -/
noncomputable abbrev Vd (j : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) := restrictTotalDegree (Fin 2) ℝ j

lemma evT_surj (T : Finset (ℝ × ℝ)) (k : ℕ) (hk : T.card ≤ k) :
    Function.Surjective ((evT T).domRestrict (Vd k)) := by
  classical
  intro c
  have he : ∀ q : T, ∃ e : MvPolynomial (Fin 2) ℝ, e ∈ (Vd k) ∧ evT T e = Pi.single q 1 := by
    intro q
    obtain ⟨e, hdeg, h1, h0⟩ := exists_interp T q.1
    refine ⟨e, (mem_restrictTotalDegree _ _ _).mpr (hdeg.trans hk), ?_⟩
    funext r
    rw [evT_apply]
    by_cases hr : r = q
    · subst hr; simp [h1]
    · rw [Pi.single_apply, if_neg hr]
      exact h0 r.1 r.2 (fun h => hr (Subtype.ext h))
  choose e he1 he2 using he
  refine ⟨⟨∑ q : T, c q • e q, Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (he1 q)⟩, ?_⟩
  rw [LinearMap.domRestrict_apply, map_sum]
  simp only [map_smul, he2]
  conv_rhs => rw [← Finset.univ_sum_single c]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

lemma finrank_map_mul (A : MvPolynomial (Fin 2) ℝ) (hA : A ≠ 0) (j : ℕ) :
    Module.finrank ℝ ((Vd j).map (LinearMap.mulLeft ℝ A)) = Module.finrank ℝ (Vd j) :=
  (Submodule.equivMapOfInjective _ (mul_right_injective₀ hA) _).finrank_eq.symm

lemma map_mul_le (A : MvPolynomial (Fin 2) ℝ) (j k : ℕ) (h : A.totalDegree + j ≤ k) :
    (Vd j).map (LinearMap.mulLeft ℝ A) ≤ Vd k := by
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree] at ha
  rw [mem_restrictTotalDegree]
  exact (totalDegree_mul _ _).trans (by omega)

lemma inf_le_map (A B : MvPolynomial (Fin 2) ℝ) (hAB : IsRelPrime A B) (hB : B ≠ 0) (k m n : ℕ)
    (hn : B.totalDegree = n) :
    (Vd (k - m)).map (LinearMap.mulLeft ℝ A) ⊓ (Vd (k - n)).map (LinearMap.mulLeft ℝ B) ≤
      (Vd (k - m - n)).map (LinearMap.mulLeft ℝ (A * B)) := by
  rintro p ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree] at ha
  simp only [LinearMap.mulLeft_apply] at hab ⊢
  have hdvd : B ∣ A * a := ⟨b, hab.symm⟩
  obtain ⟨c, rfl⟩ := hAB.symm.dvd_of_dvd_mul_left hdvd
  by_cases hc : c = 0
  · subst hc
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  refine ⟨c, ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree]
  rw [totalDegree_mul_of_isDomain hB hc] at ha
  omega

theorem coprime_bound (A B : MvPolynomial (Fin 2) ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : IsRelPrime A B) (T : Finset (ℝ × ℝ))
    (hT : ∀ z ∈ T, eval (pt z) A = 0 ∧ eval (pt z) B = 0) :
    T.card ≤ A.totalDegree * B.totalDegree := by
  classical
  set m := A.totalDegree with hm
  set n := B.totalDegree with hn
  set N := T.card with hN
  set k := N + m + n with hk
  set WA := (Vd (k - m)).map (LinearMap.mulLeft ℝ A) with hWA
  set WB := (Vd (k - n)).map (LinearMap.mulLeft ℝ B) with hWB
  have hfA : Module.finrank ℝ WA = Module.finrank ℝ (Vd (k - m)) := finrank_map_mul A hA _
  have hfB : Module.finrank ℝ WB = Module.finrank ℝ (Vd (k - n)) := finrank_map_mul B hB _
  have hinf : Module.finrank ℝ ↥(WA ⊓ WB) ≤ Module.finrank ℝ (Vd (k - m - n)) :=
    (Submodule.finrank_mono (inf_le_map A B hAB hB k m n rfl)).trans (Submodule.finrank_map_le _ _)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq WA WB
  -- the evaluation map on `Vd k`
  set f := (evT T).domRestrict (Vd k) with hf
  have hrange : Module.finrank ℝ (LinearMap.range f) = N := by
    rw [LinearMap.range_eq_top.mpr (evT_surj T k (by omega)), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hWle : WA ⊔ WB ≤ Vd k :=
    sup_le (map_mul_le A _ _ (by omega)) (map_mul_le B _ _ (by omega))
  have hWker : Submodule.comap (Vd k).subtype (WA ⊔ WB) ≤ LinearMap.ker f := by
    intro x hx
    rw [Submodule.mem_comap] at hx
    rw [LinearMap.mem_ker, hf, LinearMap.domRestrict_apply]
    funext q
    rw [evT_apply, Pi.zero_apply]
    have hq := hT q.1 q.2
    obtain ⟨y, ⟨a, _, rfl⟩, z, ⟨b, _, rfl⟩, hyz⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.subtype_apply] at hyz
    rw [← hyz]
    simp [hq.1, hq.2]
  have hcomap : Module.finrank ℝ (Submodule.comap (Vd k).subtype (WA ⊔ WB)) =
      Module.finrank ℝ ↥(WA ⊔ WB) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr hWle]
  have hker : Module.finrank ℝ ↥(WA ⊔ WB) ≤ Module.finrank ℝ (LinearMap.ker f) :=
    hcomap ▸ Submodule.finrank_mono hWker
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have d1 := two_mul_finrank (k - m)
  have d2 := two_mul_finrank (k - n)
  have d3 := two_mul_finrank (k - m - n)
  have d4 := two_mul_finrank k
  have e1 : k - m = N + n := by omega
  have e2 : k - n = N + m := by omega
  have e3 : k - m - n = N := by omega
  rw [e1] at d1 hfA
  rw [e2] at d2 hfB
  rw [e3] at d3 hinf
  rw [hk] at d4
  nlinarith

lemma totalDegree_pos_of_irreducible (H : MvPolynomial (Fin 2) ℝ) (hH : Irreducible H) :
    0 < H.totalDegree := by
  by_contra h0
  have h0' : H.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0'
  have hc : coeff 0 H ≠ 0 := by
    intro hc
    rw [hc, map_zero] at h0'
    exact hH.ne_zero h0'
  exact hH.not_isUnit (h0' ▸ (Ne.isUnit hc).map C)

lemma exists_pderiv_ne_zero (H : MvPolynomial (Fin 2) ℝ) (hH : 0 < H.totalDegree) :
    ∃ i : Fin 2, pderiv i H ≠ 0 := by
  have hne : H.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [totalDegree, he, Finset.sup_empty] at hH
    exact lt_irrefl _ hH
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup H.support hne (fun s => s.sum fun _ e => e)
  rw [totalDegree, hsup, finsupp_sum_two] at hH
  have key : ∀ i : Fin 2, s i ≠ 0 → pderiv i H ≠ 0 := by
    intro i hi hzero
    have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]; omega
    have hc := coeff_pderiv (i := i) H (s - Finsupp.single i 1)
    rw [hzero, coeff_zero, tsub_add_cancel_of_le hle] at hc
    have hcs : coeff s H ≠ 0 := mem_support_iff.mp hs
    have hc' := hc.symm
    rw [mul_eq_zero] at hc'
    rcases hc' with hc' | hc'
    · exact hcs hc'
    · have : (0 : ℝ) < ((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℝ) + 1 := by positivity
      linarith
  by_cases h0 : s 0 = 0
  · exact ⟨1, key 1 (by omega)⟩
  · exact ⟨0, key 0 h0⟩

lemma totalDegree_pderiv_succ_le (H : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (h : pderiv i H ≠ 0) :
    (pderiv i H).totalDegree + 1 ≤ H.totalDegree := by
  have hne : (pderiv i H).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact h
  obtain ⟨t, ht, hsup⟩ :=
    Finset.exists_mem_eq_sup (pderiv i H).support hne (fun s => s.sum fun _ e => e)
  rw [totalDegree, hsup]
  have hc := coeff_pderiv (i := i) H t
  have hct : coeff t (pderiv i H) ≠ 0 := mem_support_iff.mp ht
  have hmem : t + Finsupp.single i 1 ∈ H.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, zero_mul] at hc
    exact hct hc
  have := le_totalDegree hmem
  rw [finsupp_sum_two] at this ⊢
  fin_cases i <;> simp at this <;> omega

lemma isRelPrime_pderiv (H : MvPolynomial (Fin 2) ℝ) (hH : Irreducible H) (i : Fin 2)
    (h : pderiv i H ≠ 0) : IsRelPrime H (pderiv i H) := by
  intro d hdH hdD
  obtain ⟨k, hk⟩ := hdH
  rcases hH.isUnit_or_isUnit hk with hu | hu
  · exact hu
  · exfalso
    have hass : Associated d H := ⟨hu.unit, by rw [hk, IsUnit.unit_spec]⟩
    have hHD : H ∣ pderiv i H := hass.dvd_iff_dvd_left.mp hdD
    have h1 := totalDegree_le_of_dvd_of_isDomain hHD h
    have h2 := totalDegree_pderiv_succ_le H i h
    omega

/-- an injective continuous image of a nonempty open interval inside `Z` -/
def HasArc (Z : Set (ℝ × ℝ)) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
    ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧ Set.MapsTo γ (Set.Ioo a b) Z

lemma HasArc.mono {Z Z' : Set (ℝ × ℝ)} (h : HasArc Z) (hZ : Z ⊆ Z') : HasArc Z' := by
  obtain ⟨a, b, hab, γ, h1, h2, h3⟩ := h
  exact ⟨a, b, hab, γ, h1, h2, h3.mono_right hZ⟩

/-- the gradient of a polynomial at a point, as a continuous linear map -/
noncomputable def grad (H : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  eval (pt z) (pderiv 0 H) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    eval (pt z) (pderiv 1 H) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma grad_apply (H : MvPolynomial (Fin 2) ℝ) (z v : ℝ × ℝ) :
    grad H z v = eval (pt z) (pderiv 0 H) * v.1 + eval (pt z) (pderiv 1 H) * v.2 := by
  simp [grad]

lemma hasStrictFDerivAt_eval (H : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    HasStrictFDerivAt (fun w : ℝ × ℝ => eval (pt w) H) (grad H z) z := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have hg : grad (C a) z = 0 := by
      ext <;> simp [grad_apply]
    rw [hg]
    simpa using hasStrictFDerivAt_const (𝕜 := ℝ) a z
  | add p q hp hq =>
    have hg : grad (p + q) z = grad p z + grad q z := by
      ext <;> simp [grad_apply]
    have hfun : (fun w : ℝ × ℝ => eval (pt w) (p + q)) =
        (fun w => eval (pt w) p) + (fun w => eval (pt w) q) := by
      funext w; simp
    rw [hg, hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun w : ℝ × ℝ => eval (pt w) (X i : MvPolynomial (Fin 2) ℝ))
        (grad (X i) z) z := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hg : grad (X 0) z = ContinuousLinearMap.fst ℝ ℝ ℝ := by
          ext <;> simp [grad_apply, pderiv_X]
        have hfun : (fun w : ℝ × ℝ => eval (pt w) (X 0 : MvPolynomial (Fin 2) ℝ)) = Prod.fst := by
          funext w; simp [pt]
        rw [hg, hfun]
        exact hasStrictFDerivAt_fst
      · have hg : grad (X 1) z = ContinuousLinearMap.snd ℝ ℝ ℝ := by
          ext <;> simp [grad_apply, pderiv_X]
        have hfun : (fun w : ℝ × ℝ => eval (pt w) (X 1 : MvPolynomial (Fin 2) ℝ)) = Prod.snd := by
          funext w; simp [pt]
        rw [hg, hfun]
        exact hasStrictFDerivAt_snd
    have hm := hp.mul hX
    have hg : grad (p * X i) z = eval (pt z) p • grad (X i) z + eval (pt z) (X i) • grad p z := by
      ext <;> simp [grad_apply]
    have hfun : (fun w : ℝ × ℝ => eval (pt w) (p * X i)) =
        (fun w => eval (pt w) p) * (fun w => eval (pt w) (X i)) := by
      funext w; simp
    rw [hg, hfun]
    exact hm

lemma clm_two (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma arc_of_deriv_snd (h : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (z : ℝ × ℝ)
    (hh : HasStrictFDerivAt h L z) (hz : h z = 0) (hL : L (0, 1) ≠ 0) :
    HasArc {w | h w = 0} := by
  set a := L (1, 0)
  set b := L (0, 1)
  let f₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L
  let f₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (b⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have h₁ : Function.LeftInverse f₂ f₁ := by
    intro v
    simp only [f₁, f₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_sub', Pi.smul_apply,
      Pi.sub_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [clm_two L v]
    ext
    · rfl
    · simp only
      field_simp
      ring
  have h₂ : Function.RightInverse f₂ f₁ := by
    intro v
    simp only [f₁, f₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_sub', Pi.smul_apply,
      Pi.sub_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [clm_two L]
    ext
    · rfl
    · simp only
      field_simp
      ring
  let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse f₁ f₂ h₁ h₂
  let Φ : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, h w)
  have hΦ : HasStrictFDerivAt Φ (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) z :=
    hasStrictFDerivAt_fst.prodMk hh
  set R := hΦ.toOpenPartialHomeomorph Φ with hR
  have hRcoe : (R : ℝ × ℝ → ℝ × ℝ) = Φ := rfl
  have htarget : Φ z ∈ R.target := hΦ.image_mem_toOpenPartialHomeomorph_target
  have hopen : IsOpen {t : ℝ | (t, (0 : ℝ)) ∈ R.target} :=
    R.open_target.preimage (by fun_prop)
  have hz1 : z.1 ∈ {t : ℝ | (t, (0 : ℝ)) ∈ R.target} := by
    simpa [Φ, hz] using htarget
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z.1 hz1
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨z.1 - ε, z.1 + ε, by linarith, fun t => R.symm (t, 0), ?_, ?_, ?_⟩
  · refine R.continuousOn_symm.comp (by fun_prop) ?_
    intro t ht
    exact hball ht
  · intro s hs t ht hst
    have e1 := R.right_inv (hball hs)
    have e2 := R.right_inv (hball ht)
    simp only at hst
    rw [hst, e2] at e1
    exact (congrArg Prod.fst e1).symm
  · intro t ht
    have e1 := R.right_inv (hball ht)
    rw [hRcoe] at e1
    have := congrArg Prod.snd e1
    simpa [Φ] using this

lemma arc_of_deriv_fst (h : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (z : ℝ × ℝ)
    (hh : HasStrictFDerivAt h L z) (hz : h z = 0) (hL : L (1, 0) ≠ 0) :
    HasArc {w | h w = 0} := by
  let S : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hS : HasStrictFDerivAt (fun w : ℝ × ℝ => w.swap) (S : ℝ × ℝ →L[ℝ] ℝ × ℝ) z.swap :=
    S.hasStrictFDerivAt
  have hc : HasStrictFDerivAt (fun w : ℝ × ℝ => h w.swap) (L.comp (S : ℝ × ℝ →L[ℝ] ℝ × ℝ)) z.swap := by
    have := hh.comp z.swap (by simpa using hS)
    exact this
  obtain ⟨a, b, hab, γ, h1, h2, h3⟩ :=
    arc_of_deriv_snd _ _ z.swap hc (by simpa using hz) (by simpa [S] using hL)
  refine ⟨a, b, hab, fun t => (γ t).swap, ?_, ?_, ?_⟩
  · exact continuous_swap.comp_continuousOn h1
  · intro s hs t ht hst
    exact h2 hs ht (Prod.swap_injective hst)
  · intro t ht
    exact h3 ht

/-- the real zero set of a polynomial -/
def Zs (P : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) := {z | eval (pt z) P = 0}

theorem arc_of_regular (H : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) (hz : eval (pt z) H = 0)
    (i : Fin 2) (hi : eval (pt z) (pderiv i H) ≠ 0) : HasArc (Zs H) := by
  have hd := hasStrictFDerivAt_eval H z
  fin_cases i
  · exact arc_of_deriv_fst _ _ z hd hz (by simpa [grad_apply] using hi)
  · exact arc_of_deriv_snd _ _ z hd hz (by simpa [grad_apply] using hi)

theorem bound_aux (N : ℕ) : ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ N → P ≠ 0 → Q ≠ 0 →
    ¬ HasArc (Zs P ∩ Zs Q) → ∀ T : Finset (ℝ × ℝ), (∀ z ∈ T, z ∈ Zs P ∩ Zs Q) →
    T.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P Q hPN hP hQ hno T hT
  by_cases hrel : IsRelPrime P Q
  · exact coprime_bound P Q hP hQ hrel T fun z hz => hT z hz
  -- a common irreducible factor
  simp only [IsRelPrime, not_forall] at hrel
  obtain ⟨d, hdP, hdQ, hdu⟩ := hrel
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hP (zero_dvd_iff.mp hdP)
  obtain ⟨H, hHirr, hHd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0
  obtain ⟨P', rfl⟩ := hHd.trans hdP
  obtain ⟨Q', rfl⟩ := hHd.trans hdQ
  have hH0 : H ≠ 0 := hHirr.ne_zero
  have hP' : P' ≠ 0 := right_ne_zero_of_mul hP
  have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
  have he := totalDegree_pos_of_irreducible H hHirr
  rw [totalDegree_mul_of_isDomain hH0 hP'] at hPN ⊢
  rw [totalDegree_mul_of_isDomain hH0 hQ']
  -- the points off `H = 0`
  have hsub : Zs P' ∩ Zs Q' ⊆ Zs (H * P') ∩ Zs (H * Q') := by
    rintro z ⟨h1, h2⟩
    simp only [Zs, Set.mem_setOf_eq] at h1 h2
    exact ⟨show eval (pt z) (H * P') = 0 by simp [h1], show eval (pt z) (H * Q') = 0 by simp [h2]⟩
  have hT2 := ih P'.totalDegree (by omega) P' Q' le_rfl hP' hQ' (fun h => hno (h.mono hsub))
    (T.filter fun z => eval (pt z) H ≠ 0) (by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨h1, h2⟩ := hT z hz.1
      simp only [Zs, Set.mem_setOf_eq, map_mul, mul_eq_zero] at h1 h2 ⊢
      exact ⟨h1.resolve_left hz.2, h2.resolve_left hz.2⟩)
  -- the points on `H = 0`
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero H he
  have hHsub : Zs H ⊆ Zs (H * P') ∩ Zs (H * Q') := by
    intro z hz
    simp only [Zs, Set.mem_setOf_eq] at hz
    exact ⟨show eval (pt z) (H * P') = 0 by simp [hz], show eval (pt z) (H * Q') = 0 by simp [hz]⟩
  have hT1 := coprime_bound H (pderiv i H) hH0 hi (isRelPrime_pderiv H hHirr i hi)
    (T.filter fun z => eval (pt z) H = 0) (by
      intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨hz.2, ?_⟩
      by_contra hne
      exact hno ((arc_of_regular H z hz.2 i hne).mono hHsub))
  have hdi := totalDegree_pderiv_succ_le H i hi
  have hcard := Finset.card_filter_add_card_filter_not (s := T) (fun z => eval (pt z) H = 0)
  have h3 : H.totalDegree * (pderiv i H).totalDegree ≤ H.totalDegree * H.totalDegree :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem bound (P Q : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hno : ¬ HasArc (Zs P ∩ Zs Q)) (T : Finset (ℝ × ℝ)) (hT : ∀ z ∈ T, z ∈ Zs P ∩ Zs Q) :
    T.card ≤ P.totalDegree * Q.totalDegree :=
  bound_aux P.totalDegree P Q le_rfl hP hQ hno T hT

lemma equation_ne_zero (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree = 6) :
    equation F ≠ 0 := by
  intro h
  set d : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 4 with hd
  have hc := congrArg (coeff d) h
  rw [equation, coeff_add, coeff_zero] at hc
  have h1 : coeff d (X 0 ^ 4 * X 1 ^ 4 : MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, coeff_monomial, if_pos rfl, one_mul]
  have h2 : coeff d F = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    have hs : (∑ i ∈ d.support, d i) = d.sum fun _ e => e := rfl
    rw [hF, hs, finsupp_sum_two, hd]
    simp
  rw [h1, h2] at hc
  norm_num at hc

lemma equation_totalDegree_le (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree = 6) :
    (equation F).totalDegree ≤ 8 := by
  rw [equation]
  refine (totalDegree_add _ _).trans (max_le ?_ (by omega))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X_pow, totalDegree_X_pow]

theorem main_proof :
    ∀ (F₁ F₂ : MvPolynomial (Fin 2) ℝ), F₁.totalDegree = 6 → F₂.totalDegree = 6 →
    ∀ S : Finset (ℝ × ℝ), (∀ z ∈ S, z ∈ Solutions F₁ F₂) → 64 < S.card →
      ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧
        Set.MapsTo γ (Set.Ioo a b) (Solutions F₁ F₂) := by
  intro F₁ F₂ h₁ h₂ S hS hcard
  by_contra hno
  have hsol : Solutions F₁ F₂ = Zs (equation F₁) ∩ Zs (equation F₂) := rfl
  have hb := bound (equation F₁) (equation F₂) (equation_ne_zero F₁ h₁) (equation_ne_zero F₂ h₂)
    (by rw [← hsol]; exact hno) S (by rw [← hsol]; exact hS)
  have d1 := equation_totalDegree_le F₁ h₁
  have d2 := equation_totalDegree_le F₂ h₂
  have := Nat.mul_le_mul d1 d2
  omega

end OMA.S_mo_416273

theorem OMA.solution : type_of% @OMA.S_mo_416273.main := OMA.S_mo_416273.main_proof
