import OMAStatements.S_mo_342319

open Filter Topology

namespace OMA.X_mo_342319
open OMA.S_mo_342319

variable {n : ℕ}

def Bl (s : V n) : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (form s)
    (fun a b c => by simp [form, mul_add, add_mul, Finset.sum_add_distrib])
    (fun r a b => by simp [form, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro i _; ring)
    (fun a b c => by simp [form, mul_add, add_mul, Finset.sum_add_distrib])
    (fun r a b => by simp [form, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro i _; ring)

lemma Bl_apply (s u v : V n) : Bl s u v = form s u v := rfl

lemma form_add_left (s u u' v : V n) : form s (u + u') v = form s u v + form s u' v := by
  simp [← Bl_apply]
lemma form_add_right (s u v v' : V n) : form s u (v + v') = form s u v + form s u v' := by
  simp [← Bl_apply]
lemma form_sub_left (s u u' v : V n) : form s (u - u') v = form s u v - form s u' v := by
  simp [← Bl_apply]
lemma form_sub_right (s u v v' : V n) : form s u (v - v') = form s u v - form s u v' := by
  simp [← Bl_apply]
lemma form_smul_left (s u v : V n) (r : ℝ) : form s (r • u) v = r * form s u v := by
  simp [← Bl_apply]
lemma form_smul_right (s u v : V n) (r : ℝ) : form s u (r • v) = r * form s u v := by
  simp [← Bl_apply]
lemma form_neg_left (s u v : V n) : form s (-u) v = - form s u v := by
  simp [← Bl_apply]
lemma form_neg_right (s u v : V n) : form s u (-v) = - form s u v := by
  simp [← Bl_apply]
lemma form_zero_left (s v : V n) : form s 0 v = 0 := by simp [← Bl_apply]
lemma form_zero_right (s v : V n) : form s v 0 = 0 := by simp [← Bl_apply]
lemma form_comm (s u v : V n) : form s u v = form s v u := by
  unfold form; refine Finset.sum_congr rfl ?_; intro i _; ring

lemma form_single (s y : V n) (i : Fin n) : form s y (Pi.single i 1) = s i * y i := by
  simp [form, Pi.single_apply]

lemma nondeg {s : V n} (hs : ∀ i, s i ≠ 0) {y : V n} (h : ∀ z, form s y z = 0) : y = 0 := by
  funext i
  have := h (Pi.single i 1)
  rw [form_single] at this
  simpa [hs i] using this

noncomputable def Bc (s : V n) : V n →L[ℝ] V n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V n →L[ℝ] ℝ)).toLinearMap ∘ₗ Bl s)

lemma Bc_apply (s u v : V n) : Bc s u v = form s u v := rfl

lemma hasFDerivAt_form {s : V n} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g k : E → V n} {g' k' : E →L[ℝ] V n} {x : E}
    (hg : HasFDerivAt g g' x) (hk : HasFDerivAt k k' x) :
    HasFDerivAt (fun y => form s (g y) (k y))
      ((Bc s).precompR E (g x) k' + (Bc s).precompL E g' (k x)) x :=
  (Bc s).hasFDerivAt_of_bilinear hg hk

lemma form_deriv_apply (s : V n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : V n) (g' k' : E →L[ℝ] V n) (w : E) :
    ((Bc s).precompR E a k' + (Bc s).precompL E g' b) w = form s a (k' w) + form s (g' w) b := by
  simp [Bc_apply]


/-- normalization onto the quadric -/
noncomputable def N (s : V n) (c : ℝ) (y : V n) : V n := Real.sqrt (c / form s y y) • y

lemma hasFDerivAt_Q (s y : V n) : HasFDerivAt (fun z => form s z z)
    ((Bc s).precompR (V n) y (ContinuousLinearMap.id ℝ (V n)) +
      (Bc s).precompL (V n) (ContinuousLinearMap.id ℝ (V n)) y) y :=
  hasFDerivAt_form (hasFDerivAt_id y) (hasFDerivAt_id y)

lemma N_mem {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) : N s c y ∈ quadric s c := by
  have hQ : form s y y ≠ 0 := by rintro h; simp [h] at hy
  have hpos : 0 ≤ c / form s y y := by
    rw [div_eq_mul_inv]; have : 0 < c * form s y y := hy
    rcases lt_or_gt_of_ne hQ with h | h
    · have : c < 0 := by nlinarith
      exact le_of_lt (mul_pos_of_neg_of_neg this (inv_lt_zero.mpr h))
    · have : 0 < c := by nlinarith
      exact le_of_lt (mul_pos this (inv_pos.mpr h))
  show form s _ _ = c
  unfold N
  rw [form_smul_left, form_smul_right, ← mul_assoc, Real.mul_self_sqrt hpos]
  field_simp

lemma N_of_mem {s : V n} {c : ℝ} (hc : c ≠ 0) {x : V n} (hx : x ∈ quadric s c) : N s c x = x := by
  have : form s x x = c := hx
  simp [N, this, hc]

lemma hasFDerivAt_r {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) :
    ∃ d : ℝ, HasFDerivAt (fun z => Real.sqrt (c / form s z z))
      (d • ((Bc s).precompR (V n) y (ContinuousLinearMap.id ℝ (V n)) +
      (Bc s).precompL (V n) (ContinuousLinearMap.id ℝ (V n)) y)) y := by
  have hQ : form s y y ≠ 0 := by rintro h; simp [h] at hy
  have hpos : 0 < c / form s y y := by
    rcases lt_or_gt_of_ne hQ with h | h
    · exact div_pos_of_neg_of_neg (by nlinarith) h
    · exact div_pos (by nlinarith) h
  have h1 : HasDerivAt (fun t : ℝ => c / t) _ (form s y y) :=
    (hasDerivAt_const (form s y y) c).div (hasDerivAt_id _) hQ
  have h2 := h1.sqrt (ne_of_gt (by simpa using hpos))
  exact ⟨_, HasDerivAt.comp_hasFDerivAt (f := fun z => form s z z) y h2 (hasFDerivAt_Q s y)⟩

lemma hasFDerivAt_N {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) :
    ∃ d : ℝ, HasFDerivAt (N s c)
      (Real.sqrt (c / form s y y) • ContinuousLinearMap.id ℝ (V n) +
        (d • ((Bc s).precompR (V n) y (ContinuousLinearMap.id ℝ (V n)) +
          (Bc s).precompL (V n) (ContinuousLinearMap.id ℝ (V n)) y)).smulRight y) y := by
  obtain ⟨d, hd⟩ := hasFDerivAt_r hy
  exact ⟨d, hd.smul (hasFDerivAt_id y)⟩

lemma isOpen_cone (s : V n) (c : ℝ) : IsOpen {y : V n | 0 < c * form s y y} := by
  have : Continuous fun y : V n => c * form s y y := by
    unfold form; fun_prop
  exact isOpen_lt continuous_const this

/-- two functions agreeing on the quadric have the same derivative in tangent directions -/
lemma key_eq {s : V n} {c : ℝ} (hc : c ≠ 0) {x : V n} (hx : x ∈ quadric s c) {w : V n}
    (hw : form s x w = 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G H : V n → E} {G' H' : V n →L[ℝ] E} (hG : HasFDerivAt G G' x) (hH : HasFDerivAt H H' x)
    (hGH : ∀ y ∈ quadric s c, G y = H y) : G' w = H' w := by
  have hxx : form s x x = c := hx
  have hy : 0 < c * form s x x := by rw [hxx]; exact mul_self_pos.mpr hc
  obtain ⟨d, hN⟩ := hasFDerivAt_N hy
  have hNx := N_of_mem hc hx
  rw [← hNx] at hG hH
  have e1 := hG.comp x hN
  have e2 := hH.comp x hN
  have hev : (G ∘ N s c) =ᶠ[𝓝 x] (H ∘ N s c) := by
    filter_upwards [(isOpen_cone s c).mem_nhds hy] with y hy'
    exact hGH _ (N_mem hy')
  have := e1.unique (e2.congr_of_eventuallyEq hev)
  have h2 := congrArg (fun L => L w) this
  simp only [ContinuousLinearMap.comp_apply] at h2
  have hNw : (Real.sqrt (c / form s x x) • ContinuousLinearMap.id ℝ (V n) +
        (d • ((Bc s).precompR (V n) x (ContinuousLinearMap.id ℝ (V n)) +
          (Bc s).precompL (V n) (ContinuousLinearMap.id ℝ (V n)) x)).smulRight x) w = w := by
    simp [Bc_apply, hxx, hc, hw, form_comm s w x]
  rwa [hNw] at h2

/-- the derivative of N is tangent at N y -/
lemma N_tangent {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) (z : V n) :
    form s (N s c y) (fderiv ℝ (N s c) y z) = 0 := by
  obtain ⟨d, hN⟩ := hasFDerivAt_N hy
  have hD := hasFDerivAt_form (s := s) hN hN
  have hev : (fun y => form s (N s c y) (N s c y)) =ᶠ[𝓝 y] fun _ => c := by
    filter_upwards [(isOpen_cone s c).mem_nhds hy] with y' hy'
    exact N_mem hy'
  have := (hD.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const c y)
  have h2 := congrArg (fun L => L z) this
  rw [hN.fderiv]
  simp only [form_deriv_apply] at h2
  simp only [zero_apply] at h2
  rw [form_comm s _ (N s c y)] at h2
  linarith


noncomputable def Psi (s : V n) (c : ℝ) (F : V n → V n) (v y : V n) : V n :=
  (form s v y / c) • F y + fderiv ℝ F y (v - (form s v y / c) • y)

lemma hasFDerivAt_Psi {s : V n} {c : ℝ} {F : V n → V n} (hF : ContDiff ℝ ⊤ F) (v x : V n) :
    ∃ D : V n →L[ℝ] V n, HasFDerivAt (Psi s c F v) D x ∧ ∀ w, D w =
      (form s v w / c) • (F x - fderiv ℝ F x x) + fderiv ℝ (fderiv ℝ F) x w (v - (form s v x / c) • x) := by
  have hF1 : HasFDerivAt F (fderiv ℝ F x) x :=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hF2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x := by
    have : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by simp)
    exact (this.differentiable (by simp)).differentiableAt.hasFDerivAt
  have ha : HasFDerivAt (fun y => form s v y / c) (c⁻¹ • Bc s v) x := by
    have : HasFDerivAt (fun y => c⁻¹ • Bc s v y) (c⁻¹ • Bc s v) x :=
      (Bc s v).hasFDerivAt.const_smul c⁻¹
    convert this using 2 with y
    simp [Bc_apply, div_eq_inv_mul]
  have hu : HasFDerivAt (fun y => v - (form s v y / c) • y)
      (0 - ((form s v x / c) • ContinuousLinearMap.id ℝ (V n) + (c⁻¹ • Bc s v).smulRight x)) x :=
    (hasFDerivAt_const v x).sub (ha.smul (hasFDerivAt_id x))
  have hT := (ha.smul hF1).add (hF2.clm_apply hu)
  refine ⟨_, hT, fun w => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.sub_apply, zero_apply,
    ContinuousLinearMap.id_apply, Bc_apply]
  simp only [map_sub, map_add, map_smul, zero_sub, map_neg, smul_sub]
  simp only [smul_eq_mul, div_eq_inv_mul]
  abel

lemma Psi_self {s : V n} {c : ℝ} (hc : c ≠ 0) (F : V n → V n) {x : V n} (hx : x ∈ quadric s c) :
    Psi s c F x x = F x := by
  have : form s x x = c := hx
  simp [Psi, this, hc]


noncomputable def PsiL (s : V n) (c : ℝ) (F : V n → V n) (x : V n) : V n →ₗ[ℝ] V n where
  toFun v := Psi s c F v x
  map_add' v v' := by
    simp only [Psi, form_add_left, add_div, add_smul, map_add, map_sub]
    abel
  map_smul' r v := by
    simp only [Psi, form_smul_left, mul_div_assoc, mul_smul, map_smul, map_sub, smul_sub,
      RingHom.id_apply, smul_add]

lemma PsiL_apply (s : V n) (c : ℝ) (F : V n → V n) (x v : V n) : PsiL s c F x v = Psi s c F v x := rfl

section point
variable {s : V n} {c : ℝ} {F : V n → V n}

lemma tangent_FF (hc : c ≠ 0) (hF : ContDiff ℝ ⊤ F)
    (hmaps : Set.MapsTo F (quadric s c) (quadric s c)) {x : V n} (hx : x ∈ quadric s c)
    {w : V n} (hw : form s x w = 0) : form s (F x) (fderiv ℝ F x w) = 0 := by
  have hF1 : HasFDerivAt F (fderiv ℝ F x) x :=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h := key_eq hc hx hw (hasFDerivAt_form (s := s) hF1 hF1) (hasFDerivAt_const c x)
    (fun y hy => hmaps hy)
  rw [form_deriv_apply, zero_apply, form_comm s (fderiv ℝ F x w)] at h
  linarith

lemma Psi_form (hc : c ≠ 0) (hF : ContDiff ℝ ⊤ F)
    (hmaps : Set.MapsTo F (quadric s c) (quadric s c)) (hiso : preservesTangentMetric s c F)
    {x : V n} (hx : x ∈ quadric s c) (v v' : V n) :
    form s (Psi s c F v x) (Psi s c F v' x) = form s v v' := by
  have hxx : form s x x = c := hx
  set α := form s v x / c with hα
  set β := form s v' x / c with hβ
  set u := v - α • x with hu
  set u' := v' - β • x with hu'
  have tu : form s x u = 0 := by
    rw [hu, form_sub_right, form_smul_right, hxx, form_comm, hα]; field_simp; ring
  have tu' : form s x u' = 0 := by
    rw [hu', form_sub_right, form_smul_right, hxx, form_comm, hβ]; field_simp; ring
  have e1 : Psi s c F v x = α • F x + fderiv ℝ F x u := rfl
  have e2 : Psi s c F v' x = β • F x + fderiv ℝ F x u' := rfl
  have hv : v = α • x + u := by rw [hu]; abel
  have hv' : v' = β • x + u' := by rw [hu']; abel
  have hFx : form s (F x) (F x) = c := hmaps hx
  have k1 := tangent_FF hc hF hmaps hx tu
  have k2 := tangent_FF hc hF hmaps hx tu'
  have k3 := hiso x hx u u' tu tu'
  rw [e1, e2]
  conv_rhs => rw [hv, hv']
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right]
  rw [hFx, form_comm s (fderiv ℝ F x u) (F x), k1, k2, k3, hxx, tu', form_comm s u x, tu]

lemma PsiL_injective (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) (hF : ContDiff ℝ ⊤ F)
    (hmaps : Set.MapsTo F (quadric s c) (quadric s c)) (hiso : preservesTangentMetric s c F)
    {x : V n} (hx : x ∈ quadric s c) : Function.Injective (PsiL s c F x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply nondeg hs
  intro z
  rw [← Psi_form hc hF hmaps hiso hx, ← PsiL_apply, hv]
  exact form_zero_left s _

/-- derivative of the frame -/
noncomputable def Sd (s : V n) (c : ℝ) (F : V n → V n) (x w v : V n) : V n :=
  (form s v w / c) • (F x - fderiv ℝ F x x) + fderiv ℝ (fderiv ℝ F) x w (v - (form s v x / c) • x)

lemma S_anti (hc : c ≠ 0) (hF : ContDiff ℝ ⊤ F)
    (hmaps : Set.MapsTo F (quadric s c) (quadric s c)) (hiso : preservesTangentMetric s c F)
    {x : V n} (hx : x ∈ quadric s c) {w : V n} (hw : form s x w = 0) (a b : V n) :
    form s (Sd s c F x w a) (Psi s c F b x) = - form s (Sd s c F x w b) (Psi s c F a x) := by
  obtain ⟨Da, hDa, eDa⟩ := hasFDerivAt_Psi (s := s) (c := c) hF a x
  obtain ⟨Db, hDb, eDb⟩ := hasFDerivAt_Psi (s := s) (c := c) hF b x
  have h := key_eq hc hx hw (hasFDerivAt_form (s := s) hDa hDb) (hasFDerivAt_const (form s a b) x)
    (fun y hy => Psi_form hc hF hmaps hiso hy a b)
  rw [form_deriv_apply, zero_apply, eDa, eDb] at h
  simp only [Sd]
  rw [form_comm s (Psi s c F a x)] at h
  linarith

lemma S_symm (hF : ContDiff ℝ ⊤ F) {x a b : V n} (ha : form s x a = 0) (hb : form s x b = 0) :
    Sd s c F x a b = Sd s c F x b a := by
  have hsym : IsSymmSndFDerivAt ℝ F x :=
    (hF.contDiffAt).isSymmSndFDerivAt (by simp)
  simp only [Sd]
  rw [form_comm s b x, hb, form_comm s a x, ha, form_comm s b a]
  simp only [zero_div, zero_smul, sub_zero]
  rw [hsym a b]

lemma S_zero (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) (hF : ContDiff ℝ ⊤ F)
    (hmaps : Set.MapsTo F (quadric s c) (quadric s c)) (hiso : preservesTangentMetric s c F)
    {x : V n} (hx : x ∈ quadric s c) {w : V n} (hw : form s x w = 0) (v : V n) :
    Sd s c F x w v = 0 := by
  have hxx : form s x x = c := hx
  have anti := fun {w} (hw : form s x w = 0) => S_anti hc hF hmaps hiso hx hw
  have T0 : ∀ u v, form s x u = 0 → form s x v = 0 →
      form s (Sd s c F x w u) (Psi s c F v x) = 0 := by
    intro u v hu hv
    have h1 := anti hw u v
    have h2 := anti hv w u
    have h3 := anti hu v w
    rw [S_symm hF hw hv] at h1
    rw [S_symm hF hv hu] at h2
    rw [S_symm hF hu hw] at h3
    linarith
  have Sx : Sd s c F x w x = 0 := by
    simp [Sd, hxx, hc, hw, form_comm s x w]
  -- general target vector
  have T1 : ∀ u, form s x u = 0 → ∀ b, form s (Sd s c F x w u) (Psi s c F b x) = 0 := by
    intro u hu b
    set α := form s b x / c with hα
    set ub := b - α • x with hub
    have tub : form s x ub = 0 := by
      rw [hub, form_sub_right, form_smul_right, hxx, form_comm, hα]; field_simp; ring
    have hb : Psi s c F b x = α • Psi s c F x x + Psi s c F ub x := by
      rw [← PsiL_apply, ← PsiL_apply, ← PsiL_apply, ← map_smul, ← map_add, hub]
      congr 1; abel
    rw [hb, form_add_right, form_smul_right, T0 u ub hu tub]
    have := anti hw u x
    rw [Sx, form_zero_left] at this
    rw [this]; ring
  have T2 : ∀ u, form s x u = 0 → Sd s c F x w u = 0 := by
    intro u hu
    apply nondeg hs
    intro z
    obtain ⟨b, rfl⟩ := (LinearMap.injective_iff_surjective.mp
      (PsiL_injective hs hc hF hmaps hiso hx)) z
    exact T1 u hu b
  set α := form s v x / c with hα
  set u := v - α • x with hu
  have tu : form s x u = 0 := by
    rw [hu, form_sub_right, form_smul_right, hxx, form_comm, hα]; field_simp; ring
  have : Sd s c F x w v = Sd s c F x w u := by
    simp only [Sd]
    rw [form_comm s u x, tu, hu, form_sub_left, form_smul_left, hw]
    simp [hα]
  rw [this, T2 u tu]

end point


section part3
variable {s : V n} {c : ℝ} {F : V n → V n}

lemma Psi_local (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) (hF : ContDiff ℝ ⊤ F)
    (hmaps : Set.MapsTo F (quadric s c) (quadric s c)) (hiso : preservesTangentMetric s c F)
    {x0 : V n} (hx0 : x0 ∈ quadric s c) :
    ∀ᶠ y in 𝓝 x0, y ∈ quadric s c → ∀ v, Psi s c F v y = Psi s c F v x0 := by
  have hxx : form s x0 x0 = c := hx0
  have hy0 : 0 < c * form s x0 x0 := by rw [hxx]; exact mul_self_pos.mpr hc
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.mp (isOpen_cone s c) x0 hy0
  filter_upwards [Metric.ball_mem_nhds x0 εpos] with y hy hyQ v
  have hdiff : ∀ z ∈ Metric.ball x0 ε, HasFDerivAt (Psi s c F v ∘ N s c) (0 : V n →L[ℝ] V n) z := by
    intro z hz
    have hzC : 0 < c * form s z z := hε hz
    obtain ⟨d, hN⟩ := hasFDerivAt_N hzC
    obtain ⟨D, hD, eD⟩ := hasFDerivAt_Psi (s := s) (c := c) hF v (N s c z)
    have hcomp := hD.comp z hN
    have hz0 : D.comp (fderiv ℝ (N s c) z) = 0 := by
      ext1 w
      rw [ContinuousLinearMap.comp_apply, eD, zero_apply]
      have ht := N_tangent hzC w
      exact S_zero hs hc hF hmaps hiso (N_mem hzC) ht v
    rw [hN.fderiv] at hz0
    rw [hz0] at hcomp
    exact hcomp
  have hconst := (Metric.isOpen_ball).is_const_of_fderiv_eq_zero (𝕜 := ℝ)
    (convex_ball x0 ε).isPreconnected
    (fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hdiff z hz).fderiv) hy (Metric.mem_ball_self εpos)
  simpa [Function.comp, N_of_mem hc hyQ, N_of_mem hc hx0] using hconst

lemma forward (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) (hconn : IsConnected (quadric s c))
    (hF : ContDiff ℝ ⊤ F)
    (hmaps : Set.MapsTo F (quadric s c) (quadric s c)) (hiso : preservesTangentMetric s c F) :
    ∃ A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x ∈ quadric s c, F x = A x := by
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  have : ConnectedSpace (quadric s c) := isConnected_iff_connectedSpace.mp hconn
  let g : quadric s c → V n → V n := fun y v => Psi s c F v y
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have h := Psi_local hs hc hF hmaps hiso y.2
    have h2 := (continuous_subtype_val.tendsto y).eventually h
    filter_upwards [h2] with y' hy'
    funext v
    exact hy' y'.2 v
  refine ⟨LinearEquiv.ofInjectiveEndo (PsiL s c F x0) (PsiL_injective hs hc hF hmaps hiso hx0),
    fun u v => Psi_form hc hF hmaps hiso hx0 u v, fun x hx => ?_⟩
  have := congrFun (hg.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x0, hx0⟩) x
  simp only [g] at this
  show F x = PsiL s c F x0 x
  rw [PsiL_apply, ← this, Psi_self hc F hx]

lemma linear_hasFDerivAt (A : V n ≃ₗ[ℝ] V n) (x : V n) :
    HasFDerivAt (fun y => A y) (LinearMap.toContinuousLinearMap (A : V n →ₗ[ℝ] V n)) x :=
  (LinearMap.toContinuousLinearMap (A : V n →ₗ[ℝ] V n)).hasFDerivAt

lemma uniq (hc : c ≠ 0) (hne : (quadric s c).Nonempty) (A1 A2 : V n ≃ₗ[ℝ] V n)
    (h : ∀ x ∈ quadric s c, A1 x = A2 x) : A1 = A2 := by
  obtain ⟨x0, hx0⟩ := hne
  have hxx : form s x0 x0 = c := hx0
  ext v
  set α := form s v x0 / c with hα
  set u := v - α • x0 with hu
  have tu : form s x0 u = 0 := by
    rw [hu, form_sub_right, form_smul_right, hxx, form_comm, hα]; field_simp; ring
  have hv : v = α • x0 + u := by rw [hu]; abel
  have hu' := key_eq hc hx0 tu (linear_hasFDerivAt A1 x0) (linear_hasFDerivAt A2 x0) h
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe] at hu'
  rw [hv, map_add, map_add, map_smul, map_smul, h x0 hx0, hu']

lemma backward (hc : c ≠ 0) (hF : ContDiff ℝ ⊤ F) (A : V n ≃ₗ[ℝ] V n) (hA : preservesForm s A)
    (hfA : ∀ x ∈ quadric s c, F x = A x) : preservesTangentMetric s c F := by
  intro x hx u v hu hv
  have hF1 : HasFDerivAt F (fderiv ℝ F x) x :=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have e1 := key_eq hc hx hu hF1 (linear_hasFDerivAt A x) hfA
  have e2 := key_eq hc hx hv hF1 (linear_hasFDerivAt A x) hfA
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe] at e1 e2
  rw [e1, e2, hA]

end part3


section parts12
variable {s : V n}

noncomputable def ofIsom (hs : ∀ i, s i ≠ 0) (L : V n →ₗ[ℝ] V n)
    (hL : ∀ u v, form s (L u) (L v) = form s u v) : V n ≃ₗ[ℝ] V n :=
  LinearEquiv.ofInjectiveEndo L (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply nondeg hs
    intro z
    rw [← hL, hv]
    exact form_zero_left s _)

lemma ofIsom_apply (hs : ∀ i, s i ≠ 0) (L : V n →ₗ[ℝ] V n)
    (hL : ∀ u v, form s (L u) (L v) = form s u v) (x : V n) : ofIsom hs L hL x = L x := rfl

lemma polar (a b : V n) : form s (a - b) (a - b) = form s a a - 2 * form s a b + form s b b := by
  simp only [form_sub_left, form_sub_right, form_comm s b a]; ring

lemma part1 (hs : ∀ i, s i ≠ 0) (f : V n → V n) (hbij : Function.Bijective f) :
    (∀ x y, form s (f x - f y) (f x - f y) = form s (x-y) (x-y)) ↔
      ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x, f x = A x + f 0 := by
  constructor
  · intro hf
    set g : V n → V n := fun x => f x - f 0 with hg
    have hQ : ∀ x, form s (g x) (g x) = form s x x := by
      intro x; have := hf x 0; simpa [hg] using this
    have hB : ∀ x y, form s (g x) (g y) = form s x y := by
      intro x y
      have h1 := hf x y
      have e : f x - f y = g x - g y := by simp [hg]
      rw [e, polar (g x) (g y), polar x y, hQ, hQ] at h1
      linarith
    have hsurj : ∀ w, ∃ z, g z = w := by
      intro w
      obtain ⟨z, hz⟩ := hbij.2 (w + f 0)
      exact ⟨z, by simp [hg, hz]⟩
    have zero_of : ∀ d, (∀ z, form s d (g z) = 0) → d = 0 := by
      intro d hd
      apply nondeg hs
      intro w
      obtain ⟨z, rfl⟩ := hsurj w
      exact hd z
    have gadd : ∀ x y, g (x + y) = g x + g y := by
      intro x y
      have := zero_of (g (x + y) - g x - g y) (fun z => by
        rw [form_sub_left, form_sub_left, hB, hB, hB, form_add_left]; ring)
      rw [sub_sub, sub_eq_zero] at this; exact this
    have gsmul : ∀ (r : ℝ) x, g (r • x) = r • g x := by
      intro r x
      have := zero_of (g (r • x) - r • g x) (fun z => by
        rw [form_sub_left, form_smul_left, hB, hB, form_smul_left]; ring)
      exact sub_eq_zero.mp this
    let gl : V n →ₗ[ℝ] V n := ⟨⟨g, gadd⟩, gsmul⟩
    refine ⟨ofIsom hs gl hB, ⟨hB, fun x => ?_⟩, ?_⟩
    · show f x = g x + f 0
      simp [hg]
    · rintro A ⟨_, hA⟩
      refine LinearEquiv.ext fun x => ?_
      show A x = g x
      simp [hg, hA x]
  · rintro ⟨A, ⟨hA, hfA⟩, _⟩ x y
    rw [hfA x, hfA y, add_sub_add_right_eq_sub, ← map_sub, hA]

noncomputable def reflL (s u : V n) : V n →ₗ[ℝ] V n where
  toFun z := z - (2 * form s z u / form s u u) • u
  map_add' a b := by
    simp only [form_add_left, mul_add, add_div, add_smul]; abel
  map_smul' r a := by
    simp only [form_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

lemma reflL_form (u : V n) (hu : form s u u ≠ 0) (a b : V n) :
    form s (reflL s u a) (reflL s u b) = form s a b := by
  simp only [reflL, LinearMap.coe_mk, AddHom.coe_mk, form_sub_left, form_sub_right,
    form_smul_left, form_smul_right, form_comm s u b]
  field_simp
  ring

lemma part2a (hs : ∀ i, s i ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    ∀ x ∈ quadric s c, ∀ y ∈ quadric s c,
      ∃ A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ A x = y := by
  intro x hx y hy
  have hxx : form s x x = c := hx
  have hyy : form s y y = c := hy
  by_cases h : form s (x - y) (x - y) = 0
  · have hB : form s x y = c := by rw [polar, hxx, hyy] at h; linarith
    have hp : form s (x + y) (x + y) ≠ 0 := by
      simp only [form_add_left, form_add_right, form_comm s y x, hxx, hyy, hB]
      intro h'; apply hc; linarith
    let R := ofIsom hs (reflL s (x + y)) (reflL_form _ hp)
    refine ⟨R.trans (LinearEquiv.neg ℝ), fun u v => ?_, ?_⟩
    · simp [R, ofIsom_apply, form_neg_left, form_neg_right, reflL_form _ hp]
    · simp only [LinearEquiv.trans_apply, LinearEquiv.coe_neg, R, ofIsom_apply, reflL,
        LinearMap.coe_mk, AddHom.coe_mk]
      have e : 2 * form s x (x + y) / form s (x + y) (x + y) = 1 := by
        simp only [form_add_left, form_add_right, form_comm s y x, hxx, hyy, hB]
        field_simp; ring
      rw [e, one_smul]; simp
  · refine ⟨ofIsom hs (reflL s (x - y)) (reflL_form _ h), fun u v => reflL_form _ h u v, ?_⟩
    simp only [ofIsom_apply, reflL, LinearMap.coe_mk, AddHom.coe_mk]
    have e : 2 * form s x (x - y) / form s (x - y) (x - y) = 1 := by
      rw [div_eq_one_iff_eq h, polar, form_sub_right, hxx, hyy]; ring
    rw [e, one_smul]; abel

end parts12

end OMA.X_mo_342319

open OMA.S_mo_342319 OMA.X_mo_342319 in
theorem OMA.solution : type_of% @OMA.S_mo_342319.main := by
  refine ⟨fun n s f hs hbij => part1 hs f hbij, fun n s c hs hc => ⟨part2a hs hc, ?_, ?_⟩⟩
  · intro x _ A B
    constructor
    · intro h; rw [h]; simp
    · intro h; have := congrArg B h; simpa using this
  · intro hconn f h hf _ hmaps _ _
    constructor
    · intro hiso
      obtain ⟨A, hA, hfA⟩ := forward hs hc hconn hf hmaps hiso
      exact ⟨A, ⟨hA, hfA⟩, fun A' ⟨_, hfA'⟩ =>
        uniq hc hconn.nonempty A' A (fun x hx => (hfA' x hx).symm.trans (hfA x hx))⟩
    · rintro ⟨A, ⟨hA, hfA⟩, _⟩
      exact backward hc hf A hA hfA
