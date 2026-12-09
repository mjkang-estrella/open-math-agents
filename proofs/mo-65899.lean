import OMAStatements.S_mo_65899
import Mathlib

-- Credit: @mjkang-estrella

open scoped Manifold ContDiff Quaternion
open Metric

namespace OMA.S_mo_65899

noncomputable section

abbrev UnitQuat := sphere (0 : ℍ) 1

abbrev ExampleGroup := UnitQuat × Circle

instance quatFinrank : Fact (Module.finrank ℝ ℍ = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

instance : ConnectedSpace UnitQuat :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) (0 : ℍ) zero_le_one)

theorem unitQuat_norm (a : UnitQuat) : ‖(a : ℍ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp a.property

theorem unitQuat_inv_eq_star (a : UnitQuat) : (↑a⁻¹ : ℍ) = star (a : ℍ) := by
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def,
    Quaternion.normSq_eq_norm_mul_self, unitQuat_norm, mul_one, inv_one, one_smul]

-- The unit quaternion sphere uses Mathlib's sphere charts and group operations.
instance : LieGroup (𝓡 3) ω UnitQuat where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere
    let coeQuat : UnitQuat → ℍ := (↑)
    have mulSmooth :
        ContMDiff (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) 𝓘(ℝ, ℍ) ω (fun q : ℍ × ℍ => q.1 * q.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    suffices h : ContMDiff _ _ _ (Prod.map coeQuat coeQuat) from mulSmooth.comp h
    apply ContMDiff.prodMap <;> exact contMDiff_coe_sphere
  contMDiff_inv := by
    apply ContMDiff.codRestrict_sphere
    change ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ω (fun a : UnitQuat => (↑a⁻¹ : ℍ))
    rw [show (fun a : UnitQuat => (↑a⁻¹ : ℍ)) = (fun a : UnitQuat => star (a : ℍ)) from
      funext unitQuat_inv_eq_star]
    let conjugation : ℍ →ₗ[ℝ] ℍ :=
      { toFun := star
        map_add' := star_add
        map_smul' := Quaternion.star_smul }
    exact conjugation.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere

theorem norm_complex_as_quat (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  have hs : ‖(z : ℍ)‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [pow_two ‖(z : ℍ)‖, ← Quaternion.normSq_eq_norm_mul_self, Complex.sq_norm,
      Quaternion.normSq_def', Complex.normSq_apply]
    simp [pow_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

def circleInQuat : Circle →* UnitQuat where
  toFun c := ⟨((c : ℂ) : ℍ), mem_sphere_zero_iff_norm.mpr
    ((norm_complex_as_quat (c : ℂ)).trans (Circle.norm_coe c))⟩
  map_one' := Subtype.ext rfl
  map_mul' c d := Subtype.ext (Quaternion.coeComplex_mul (c : ℂ) (d : ℂ))

def actOnSum (g : ExampleGroup) (v : V) : V :=
  WithLp.toLp 2 ((g.1 : ℍ) * v.fst * (circleInQuat g.2⁻¹ : ℍ),
    (↑(g.2 ^ 3) : ℂ) * v.snd)

instance : MulAction ExampleGroup V where
  smul := actOnSum
  one_smul v := by
    rw [WithLp.ext_iff]
    change ((↑(1 : UnitQuat) : ℍ) * v.fst * (circleInQuat (1 : Circle)⁻¹ : ℍ),
      (↑((1 : Circle) ^ 3) : ℂ) * v.snd) = (v.fst, v.snd)
    simp
  mul_smul g h v := by
    rw [WithLp.ext_iff]
    change ((↑(g.1 * h.1) : ℍ) * v.fst * (circleInQuat (g.2 * h.2)⁻¹ : ℍ),
      (↑((g.2 * h.2) ^ 3) : ℂ) * v.snd) =
      ((g.1 : ℍ) * ((h.1 : ℍ) * v.fst * (circleInQuat h.2⁻¹ : ℍ)) *
        (circleInQuat g.2⁻¹ : ℍ),
        (↑(g.2 ^ 3) : ℂ) * ((↑(h.2 ^ 3) : ℂ) * v.snd))
    simp [mul_inv_rev, mul_pow, mul_assoc]

theorem actionContinuous : Continuous (fun p : ExampleGroup × V => p.1 • p.2) := by
  have cQuat : Continuous (fun c : Circle => (circleInQuat c : ℍ)) :=
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  have cComplex : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  change Continuous (fun p : ExampleGroup × V => actOnSum p.1 p.2)
  have fstV : Continuous (fun p : ExampleGroup × V => p.2.fst) :=
    (WithLp.continuous_fst (p := 2) (α := ℍ) (β := ℂ)).comp continuous_snd
  have sndV : Continuous (fun p : ExampleGroup × V => p.2.snd) :=
    (WithLp.continuous_snd (p := 2) (α := ℍ) (β := ℂ)).comp continuous_snd
  apply (WithLp.prod_continuous_toLp 2 ℍ ℂ).comp
  apply Continuous.prodMk
  · exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      fstV).mul
        (cQuat.comp (continuous_snd.comp continuous_fst).inv)
  · exact (cComplex.comp ((continuous_snd.comp continuous_fst).pow 3)).mul
      sndV

def actionIsometry (g : ExampleGroup) : V ≃ₗᵢ[ℝ] V where
  toFun v := g • v
  invFun v := g⁻¹ • v
  left_inv v := by
    change g⁻¹ • (g • v) = v
    rw [← mul_smul g⁻¹ g v, inv_mul_cancel, one_smul]
  right_inv v := by
    change g • (g⁻¹ • v) = v
    rw [← mul_smul g g⁻¹ v, mul_inv_cancel, one_smul]
  map_add' v w := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    change (g.1 : ℍ) * (v.fst + w.fst) * (circleInQuat g.2⁻¹ : ℍ) =
      (g.1 : ℍ) * v.fst * (circleInQuat g.2⁻¹ : ℍ) +
        (g.1 : ℍ) * w.fst * (circleInQuat g.2⁻¹ : ℍ) ∧
      (↑(g.2 ^ 3) : ℂ) * (v.snd + w.snd) =
        (↑(g.2 ^ 3) : ℂ) * v.snd + (↑(g.2 ^ 3) : ℂ) * w.snd
    simp only [mul_add, add_mul, and_self]
  map_smul' r v := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    change (g.1 : ℍ) * (r • v.fst) * (circleInQuat g.2⁻¹ : ℍ) =
      r • ((g.1 : ℍ) * v.fst * (circleInQuat g.2⁻¹ : ℍ)) ∧
      (↑(g.2 ^ 3) : ℂ) * (r • v.snd) = r • ((↑(g.2 ^ 3) : ℂ) * v.snd)
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, and_self]
  norm_map' v := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(g.1 : ℍ) * v.fst * (circleInQuat g.2⁻¹ : ℍ)‖ ^ 2 +
      ‖(↑(g.2 ^ 3) : ℂ) * v.snd‖ ^ 2) = _
    simp [norm_mul, Circle.norm_coe]

abbrev principalStabilizer := MulAction.stabilizer ExampleGroup (WithLp.toLp 2 (1, 1) : V)

-- Scaling either coordinate by a nonzero scalar leaves the stabilizer of the base point.
theorem mem_stabilizer_scaled (r : ℝ) (hr : r ≠ 0) (z : ℂ) (hz : z ≠ 0)
    (g : ExampleGroup) :
    g ∈ MulAction.stabilizer ExampleGroup (WithLp.toLp 2 (r • 1, z) : V) ↔
      g.1 = circleInQuat g.2 ∧ g.2 ^ 3 = 1 := by
  rw [MulAction.mem_stabilizer_iff, WithLp.ext_iff, Prod.ext_iff]
  change ((g.1 : ℍ) * (r • (1 : ℍ)) * (circleInQuat g.2⁻¹ : ℍ) = r • (1 : ℍ) ∧
    (↑(g.2 ^ 3) : ℂ) * z = z) ↔ _
  have hq :
      (g.1 : ℍ) * (r • (1 : ℍ)) * (circleInQuat g.2⁻¹ : ℍ) = r • (1 : ℍ) ↔
        g.1 = circleInQuat g.2 := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      (smul_right_injective (M := ℍ) hr).eq_iff, map_inv]
    change (↑(g.1 * (circleInQuat g.2)⁻¹) : ℍ) = ↑(1 : UnitQuat) ↔ _
    rw [Subtype.coe_inj, mul_inv_eq_one]
  have hc : (↑(g.2 ^ 3) : ℂ) * z = z ↔ g.2 ^ 3 = 1 := by
    calc
      (↑(g.2 ^ 3) : ℂ) * z = z ↔ (↑(g.2 ^ 3) : ℂ) * z = 1 * z := by rw [one_mul]
      _ ↔ g.2 ^ 3 = 1 := (mul_left_inj' hz).trans Circle.coe_eq_one
  rw [hq, hc]

theorem mem_principalStabilizer (g : ExampleGroup) :
    g ∈ principalStabilizer ↔ g.1 = circleInQuat g.2 ∧ g.2 ^ 3 = 1 := by
  simpa only [one_smul] using mem_stabilizer_scaled 1 one_ne_zero 1 one_ne_zero g

theorem stabilizer_generic (v : V) (hq : v.fst ≠ 0) (hz : v.snd ≠ 0) :
    ∃ g : ExampleGroup,
      MulAction.stabilizer ExampleGroup v = principalStabilizer.map (MulAut.conj g).toMonoidHom := by
  have hr : ‖v.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  let u : UnitQuat := ⟨‖v.fst‖⁻¹ • v.fst, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v.fst), inv_mul_cancel₀ hr])⟩
  let w : V := WithLp.toLp 2 (‖v.fst‖ • 1, v.snd)
  have hw : MulAction.stabilizer ExampleGroup w = principalStabilizer := by
    ext g
    exact (mem_stabilizer_scaled _ hr _ hz g).trans (mem_principalStabilizer g).symm
  have hact : (u, (1 : Circle)) • w = v := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    change (u : ℍ) * (‖v.fst‖ • (1 : ℍ)) * (circleInQuat ((1 : Circle)⁻¹) : ℍ) = v.fst ∧
      (↑((1 : Circle) ^ 3) : ℂ) * v.snd = v.snd
    constructor
    · rw [inv_one, map_one, Metric.unitSphere.coe_one, mul_one, Algebra.mul_smul_comm, mul_one]
      change ‖v.fst‖ • (‖v.fst‖⁻¹ • v.fst) = v.fst
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    · simp
  refine ⟨(u, 1), ?_⟩
  rw [← hact, MulAction.stabilizer_smul_eq_stabilizer_map_conj, hw]

theorem principal_open_dense :
    ∃ S : Set V, IsOpen S ∧ Dense S ∧
      ∀ v ∈ S, ∃ g : ExampleGroup,
        MulAction.stabilizer ExampleGroup v = principalStabilizer.map (MulAut.conj g).toMonoidHom := by
  let e := WithLp.homeomorphProd 2 ℍ ℂ
  let S : Set (ℍ × ℂ) := ({0}ᶜ : Set ℍ) ×ˢ ({0}ᶜ : Set ℂ)
  have hs : IsOpen S := isOpen_compl_singleton.prod isOpen_compl_singleton
  have hd : Dense S := (dense_compl_singleton (0 : ℍ)).prod (dense_compl_singleton (0 : ℂ))
  refine ⟨e ⁻¹' S, hs.preimage e.continuous, hd.preimage e.isOpenMap, ?_⟩
  intro v hv
  change v.fst ≠ 0 ∧ v.snd ≠ 0 at hv
  exact stabilizer_generic v hv.1 hv.2

def cubeRootComplex : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem cubeRootComplex_norm : ‖cubeRootComplex‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change Real.sqrt ((-1 / 2) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2)) = 1
  rw [show (-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 by
    nlinarith, Real.sqrt_one]

theorem cubeRootComplex_pow : cubeRootComplex ^ 3 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : cubeRootComplex ^ 2 + cubeRootComplex + 1 = 0 := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, cubeRootComplex] <;>
      nlinarith
  calc
    cubeRootComplex ^ 3 = (cubeRootComplex - 1) * (cubeRootComplex ^ 2 + cubeRootComplex + 1) + 1 :=
      by ring
    _ = 1 := by rw [h, mul_zero, zero_add]

def cubeRootCircle : Circle := ⟨cubeRootComplex, mem_sphere_zero_iff_norm.mpr cubeRootComplex_norm⟩

def stabilizerElement : ExampleGroup := (circleInQuat cubeRootCircle, cubeRootCircle)

theorem stabilizerElement_mem : stabilizerElement ∈ principalStabilizer :=
  (mem_principalStabilizer _).mpr ⟨rfl, Circle.coe_injective cubeRootComplex_pow⟩

def testVector : V := WithLp.toLp 2 (⟨0, 0, 1, 0⟩, 0)

theorem stabilizerElement_moves : stabilizerElement • testVector ≠ testVector := by
  intro h
  let q : ℍ := (circleInQuat cubeRootCircle : ℍ)
  let j : ℍ := ⟨0, 0, 1, 0⟩
  have hj : q * j * q⁻¹ = j := by
    have hf := congrArg (fun v : V => v.fst) h
    change q * j * (circleInQuat cubeRootCircle⁻¹ : ℍ) = j at hf
    rw [map_inv, Metric.unitSphere.coe_inv] at hf
    exact hf
  have hq : q ≠ 0 := by
    intro h0
    have hn : ‖q‖ = 1 := unitQuat_norm _
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hcommute : q * j = j * q := (mul_inv_eq_iff_eq_mul₀ hq).mp hj
  have hi := congrArg (fun a : ℍ => a.imK) hcommute
  change (q * j).imK = (j * q).imK at hi
  have hqIm : q.imI = Real.sqrt 3 / 2 := rfl
  rw [Quaternion.imK_mul q j, Quaternion.imK_mul j q] at hi
  simp only [j, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add, sub_zero, zero_sub, hqIm] at hi
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem principal_nontrivial : principalStabilizer ≠ ⊥ := by
  intro h
  have hm : stabilizerElement ∈ (⊥ : Subgroup ExampleGroup) := h ▸ stabilizerElement_mem
  exact stabilizerElement_moves (by rw [Subgroup.mem_bot.mp hm, one_smul])

-- Each element in the intersection has order dividing both three and a power of two.
theorem subgroup_two_elements_eq_one (L : Subgroup ExampleGroup) (hLH : L ≤ principalStabilizer)
    (hL : IsPGroup 2 L) (l : L) : (l : ExampleGroup) = 1 := by
  have hm := (mem_principalStabilizer (l : ExampleGroup)).mp (hLH l.property)
  have h3 : (l : ExampleGroup) ^ 3 = 1 := by
    apply Prod.ext
    · change (l : ExampleGroup).1 ^ 3 = 1
      rw [hm.1, ← map_pow, hm.2, map_one]
    · exact hm.2
  obtain ⟨n, hn⟩ := hL.exists_pow_pow_eq_one l
  have h2 : (l : ExampleGroup) ^ (2 ^ n) = 1 :=
    congrArg (fun a : L => (a : ExampleGroup)) hn
  have hcop : (3 : ℕ).Coprime (2 ^ n) := (by decide : Nat.Coprime 3 2).pow_right n
  have hord : orderOf (l : ExampleGroup) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h2)
  exact orderOf_eq_one_iff.mp hord

theorem different_fixed_points (L : Subgroup ExampleGroup) (hLH : L ≤ principalStabilizer)
    (hL : IsPGroup 2 L) :
    MulAction.fixedPoints L V ≠ MulAction.fixedPoints principalStabilizer V := by
  have hfixed : testVector ∈ MulAction.fixedPoints L V := by
    apply MulAction.mem_fixedPoints.mpr
    intro l
    change (l : ExampleGroup) • testVector = testVector
    rw [subgroup_two_elements_eq_one L hLH hL l, one_smul]
  intro h
  have hf := MulAction.mem_fixedPoints.mp (h ▸ hfixed)
  exact stabilizerElement_moves (hf ⟨stabilizerElement, stabilizerElement_mem⟩)

end

end OMA.S_mo_65899

theorem OMA.solution : type_of% @OMA.S_mo_65899.main := by
  open OMA.S_mo_65899 in
  exact ⟨ExampleGroup, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, actionContinuous,
    fun g => ⟨actionIsometry g, fun _ => rfl⟩,
    principal_nontrivial, principal_open_dense, different_fixed_points⟩
