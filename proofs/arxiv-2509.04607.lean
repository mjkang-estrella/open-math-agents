import OMAStatements.S_arxiv_2509_04607

open Filter AddSubgroup
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04607.main := by
  intro Λ Ξ _ _ _ _ _ _ p hp hdim Γ hΓ hfin hInf
  let K := p.ker
  obtain ⟨x,hx⟩ : ∃ x : K, x ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective p := by
      intro a b hab
      have hmem : a - b ∈ K := by
        change p (a-b) = 0
        exact (map_sub p a b).trans (sub_eq_zero.mpr hab)
      exact sub_eq_zero.mp (congrArg Subtype.val (h ⟨a-b,hmem⟩))
    exact hdim.not_ge (p.toIntLinearMap.finrank_le_finrank_of_injective hinj)
  have hx₀ : (x : Λ) ≠ 0 := fun h => hx (Subtype.ext h)
  have heq (n : ℕ) : (Γ n).relIndex K * ((Γ n).map p).index = (Γ n).index := by
    have h := AddSubgroup.relIndex_mul_index (H := Γ n) (K := Γ n ⊔ K) le_sup_left
    rw [AddSubgroup.relIndex_sup_left] at h
    rwa [AddSubgroup.index_map, p.range_eq_top_of_surjective hp, index_top, mul_one]
  have hrel (n : ℕ) : (Γ n).relIndex K ≠ 0 := fun h =>
    (hfin n).index_ne_zero (by simpa [h] using (heq n).symm)
  have hmap (n : ℕ) : ((Γ n).map p).index ≠ 0 := fun h =>
    (hfin n).index_ne_zero (by simpa [h] using (heq n).symm)
  have hat : Tendsto (fun n => (Γ n).relIndex K) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    have hsep (i j : Fin m) : ∀ᶠ n in atTop,
        (((i.val • x - j.val • x : K) : Λ) ∈ Γ n) → i = j := by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ => hij
      · have hz : ((i.val • x - j.val • x : K) : Λ) ≠ 0 := by
          intro he
          change i.val • (x : Λ) - j.val • (x : Λ) = 0 at he
          have h := smul_left_injective ℤ hx₀
            (show (i.val : ℤ) • (x : Λ) = (j.val : ℤ) • (x : Λ) by
              simpa only [natCast_zsmul] using sub_eq_zero.mp he)
          exact hij (Fin.ext (by exact_mod_cast h))
        obtain ⟨r,hr⟩ : ∃ r, ((i.val • x - j.val • x : K) : Λ) ∉ Γ r := by
          by_contra! h
          have hh := AddSubgroup.mem_iInf.mpr h
          rw [hInf] at hh
          exact hz (AddSubgroup.mem_bot.mp hh)
        filter_upwards [eventually_ge_atTop r] with n hn ht
        exact (hr (hΓ hn ht)).elim
    have hsep' : ∀ᶠ n in atTop, ∀ i j : Fin m,
        (((i.val • x - j.val • x : K) : Λ) ∈ Γ n) → i = j := by
      simpa only [eventually_all] using hsep
    filter_upwards [hsep'] with n hn
    let H := (Γ n).addSubgroupOf K
    letI : Finite (K ⧸ H) := AddSubgroup.index_ne_zero_iff_finite.mp (hrel n)
    let q (i : Fin m) : K ⧸ H := QuotientAddGroup.mk (i.val • x)
    have hq : Function.Injective q := by
      intro i j hij
      have hh : i.val • x - j.val • x ∈ H :=
        (QuotientAddGroup.eq_iff_sub_mem (N := H)).mp hij
      exact hn i j hh
    have hh := Nat.card_le_card_of_injective q hq
    rw [Nat.card_fin] at hh
    change m ≤ Nat.card (K ⧸ H)
    exact hh
  have hcast : Tendsto (fun n => ((Γ n).relIndex K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hat
  refine (tendsto_inv_atTop_zero.comp hcast).congr (fun n => ?_)
  change (((Γ n).relIndex K : ℝ))⁻¹ = ((Γ n).map p).index / ((Γ n).index : ℝ)
  have he : ((Γ n).index : ℝ) = ((Γ n).relIndex K : ℝ) * ((Γ n).map p).index := by
    exact_mod_cast (heq n).symm
  have h₁ : ((Γ n).relIndex K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hrel n)
  have h₂ : (((Γ n).map p).index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hmap n)
  rw [he]
  field_simp
