import OMAStatements.S_mo_492698

open Set OMA.S_mo_492698

namespace OMA.X_mo_492698

private theorem product_one (z : V) : z.1.1 * z.1.2.1 * z.1.2.2 = 1 :=
  sub_eq_zero.mp z.2

private theorem first_ne (z : V) : z.1.1 ≠ 0 := by
  intro h
  have hz := product_one z
  simp [h] at hz

private theorem second_ne (z : V) : z.1.2.1 ≠ 0 := by
  intro h
  have hz := product_one z
  simp [h] at hz

private theorem sign_eq {f : V → ℝ} (hf : Continuous f) (hne : ∀ z, f z ≠ 0)
    {u v : V} (h : connectedComponent u = connectedComponent v) :
    (0 < f u) ↔ (0 < f v) := by
  let U := f ⁻¹' Ioi 0
  have he : Uᶜ = f ⁻¹' Iio 0 := by
    ext x
    change ¬ (0 < f x) ↔ f x < 0
    constructor
    · intro hx
      exact lt_of_le_of_ne (not_lt.mp hx) (hne x)
    · intro hx
      exact hx.not_gt
  have hU : IsClopen U := ⟨isOpen_compl_iff.mp (he ▸ isOpen_Iio.preimage hf),
    isOpen_Ioi.preimage hf⟩
  constructor
  · intro hu
    apply hU.connectedComponent_subset (show u ∈ U from hu)
    rw [h]
    exact mem_connectedComponent
  · intro hv
    apply hU.connectedComponent_subset (show v ∈ U from hv)
    rw [← h]
    exact mem_connectedComponent

private noncomputable def tag (z : V) : Bool × Bool :=
  (decide (0 < z.1.1), decide (0 < z.1.2.1))

private def halfLine (b : Bool) : Set ℝ := if b then Ioi 0 else Iio 0

private theorem mem_halfLine (x : ℝ) (hx : x ≠ 0) (b : Bool) :
    x ∈ halfLine b ↔ decide (0 < x) = b := by
  cases b
  · simp [halfLine, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩
  · simp [halfLine]

private theorem pre_halfLine (b : Bool) : IsPreconnected (halfLine b) := by
  cases b
  · exact (convex_Iio (0 : ℝ)).isPreconnected
  · exact (convex_Ioi (0 : ℝ)).isPreconnected

private theorem ne_halfLine {b : Bool} {x : ℝ} (hx : x ∈ halfLine b) : x ≠ 0 := by
  intro he
  subst x
  cases b <;> simp [halfLine] at hx

private theorem tag_iff (u v : V) :
    tag u = tag v ↔ (u : ConnectedComponents V) = v := by
  constructor
  · intro huv
    let Q := halfLine (tag u).1 ×ˢ halfLine (tag u).2
    haveI : PreconnectedSpace ↥Q :=
      isPreconnected_iff_preconnectedSpace.mp ((pre_halfLine _).prod (pre_halfLine _))
    let lift : ↥Q → V := fun z =>
      ⟨(z.1.1, z.1.2, (z.1.1 * z.1.2)⁻¹), by
        change z.1.1 * z.1.2 * (z.1.1 * z.1.2)⁻¹ - 1 = 0
        rw [mul_inv_cancel₀ (mul_ne_zero (ne_halfLine z.2.1) (ne_halfLine z.2.2)), sub_self]⟩
    have hcon : Continuous lift := by
      have ha : Continuous (fun z : ↥Q => z.1.1) := continuous_fst.comp continuous_subtype_val
      have hb : Continuous (fun z : ↥Q => z.1.2) := continuous_snd.comp continuous_subtype_val
      have hi : Continuous (fun z : ↥Q => (z.1.1 * z.1.2)⁻¹) :=
        (ha.mul hb).inv₀ fun z => mul_ne_zero (ne_halfLine z.2.1) (ne_halfLine z.2.2)
      exact (ha.prodMk (hb.prodMk hi)).subtype_mk _
    have hmem (z : V) (hz : tag z = tag u) : z ∈ range lift := by
      have ha : z.1.1 ∈ halfLine (tag u).1 :=
        (mem_halfLine _ (first_ne _) _).mpr (congrArg Prod.fst hz)
      have hb : z.1.2.1 ∈ halfLine (tag u).2 :=
        (mem_halfLine _ (second_ne _) _).mpr (congrArg Prod.snd hz)
      refine ⟨⟨(z.1.1,z.1.2.1), ha, hb⟩, Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))⟩
      change (z.1.1 * z.1.2.1)⁻¹ = z.1.2.2
      apply mul_left_cancel₀ (mul_ne_zero (first_ne z) (second_ne z))
      rw [mul_inv_cancel₀ (mul_ne_zero (first_ne z) (second_ne z)), product_one]
    exact ConnectedComponents.coe_eq_coe'.mpr
      ((isPreconnected_range hcon).subset_connectedComponent (hmem v huv.symm) (hmem u rfl))
  · intro h
    have hc := ConnectedComponents.coe_eq_coe.mp h
    have h1 := sign_eq (continuous_fst.comp continuous_subtype_val) first_ne hc
    have h2 := sign_eq (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) second_ne hc
    exact Prod.ext (decide_eq_decide.mpr h1) (decide_eq_decide.mpr h2)

end OMA.X_mo_492698

open OMA.X_mo_492698

theorem OMA.solution : type_of% @OMA.S_mo_492698.main := by
  let f : ConnectedComponents V → Bool × Bool :=
    Quotient.lift tag (fun a b h => (tag_iff a b).2 (Quotient.sound h))
  have hf : Function.Injective f := by
    intro a b h
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (tag_iff u v).1 h
  have hs : Function.Surjective f := by
    rintro ⟨a,b⟩
    cases a <;> cases b
    · refine ⟨ConnectedComponents.mk ⟨(-1,-1,1), ?_⟩, ?_⟩
      · norm_num [V]
      · change tag _ = _
        norm_num [tag]
    · refine ⟨ConnectedComponents.mk ⟨(-1,1,-1), ?_⟩, ?_⟩
      · norm_num [V]
      · change tag _ = _
        norm_num [tag]
    · refine ⟨ConnectedComponents.mk ⟨(1,-1,-1), ?_⟩, ?_⟩
      · norm_num [V]
      · change tag _ = _
        norm_num [tag]
    · refine ⟨ConnectedComponents.mk ⟨(1,1,1), ?_⟩, ?_⟩
      · norm_num [V]
      · change tag _ = _
        norm_num [tag]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)).trans (by simp [Nat.card_eq_fintype_card])
