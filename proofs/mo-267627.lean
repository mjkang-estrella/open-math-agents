import OMAStatements.S_mo_267627

open OMA.S_mo_267627 Filter MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace OMA.S_mo_267627

private instance degreeNeZero (m : ℕ) : NeZero (degree m) :=
  ⟨by unfold degree; positivity⟩

private def host (m : ℕ) : Side m → Side m → Prop
  | none, none => False
  | none, some (_, j) => j = 0
  | some (_, j), none => j = 0
  | some (i, j), some (t, u) => i = t ∧ (j ≠ 0 ∨ u ≠ 0)

private theorem host_symm (m : ℕ) (l r : Side m) : host m l r ↔ host m r l := by
  cases l with
  | none =>
    cases r with
    | none => rfl
    | some r => cases r; rfl
  | some l =>
    rcases l with ⟨i, j⟩
    cases r with
    | none => rfl
    | some r =>
      rcases r with ⟨t, u⟩
      simp [host, eq_comm, or_comm]

private def neighbor (m : ℕ) (l : Side m) (u : Fin (degree m)) : Side m :=
  match l with
  | none => some (u, 0)
  | some (i, j) => if j = 0 ∧ u = 0 then none else some (i, u)

private theorem neighbor_spec (m : ℕ) (l : Side m) (u : Fin (degree m)) :
    host m l (neighbor m l u) := by
  classical
  rcases l with _ | ⟨i, j⟩
  · rfl
  · simp only [neighbor]
    split_ifs with h
    · exact h.1
    · exact ⟨rfl, not_and_or.mp h⟩

private theorem neighbor_inj (m : ℕ) (l : Side m) : Function.Injective (neighbor m l) := by
  classical
  intro u v h
  rcases l with _ | ⟨i, j⟩
  · simpa [neighbor] using h
  · simp only [neighbor] at h
    split_ifs at h with hu hv hv <;> simp_all

private theorem left_card (m : ℕ) (l : Side m) : Nat.card {r // host m l r} = degree m := by
  classical
  let f : Fin (degree m) → {r // host m l r} := fun u ↦ ⟨neighbor m l u, neighbor_spec m l u⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      exact neighbor_inj m l (congrArg Subtype.val h)
    · rintro ⟨r, hr⟩
      rcases l with _ | ⟨i, j⟩ <;> rcases r with _ | ⟨t, u⟩
      · exact False.elim hr
      · change u = 0 at hr
        subst u
        exact ⟨t, rfl⟩
      · change j = 0 at hr
        subst j
        exact ⟨0, Subtype.ext (by simp [f, neighbor])⟩
      · change i = t ∧ (j ≠ 0 ∨ u ≠ 0) at hr
        obtain ⟨rfl, hr⟩ := hr
        refine ⟨u, Subtype.ext ?_⟩
        have h : ¬ (j = 0 ∧ u = 0) := not_and_or.mpr hr
        simp [f, neighbor, h]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

private theorem right_card (m : ℕ) (r : Side m) : Nat.card {l // host m l r} = degree m := by
  let e : {l // host m l r} ≃ {l // host m r l} :=
    Equiv.subtypeEquivRight (fun l ↦ host_symm m l r)
  rw [Nat.card_congr e, left_card]

private theorem matching_uses_pair (m : ℕ) (ω : Coin m)
    (h : hasPerfectMatching (retained (host m) ω)) :
    ∃ i : Fin (degree m), ω (none, some (i, 0)) = true ∧
      ω (some (i, 0), none) = true := by
  classical
  obtain ⟨f, hf⟩ := h
  cases hnone : f none with
  | none => simpa [hnone, host] using (hf none).1
  | some v =>
    rcases v with ⟨i, u⟩
    have hu : u = 0 := by simpa [hnone, host] using (hf none).1
    subst u
    refine ⟨i, by simpa [hnone] using (hf none).2, ?_⟩
    by_contra hcross
    have hmoves : ∀ j : Fin (degree m), ∃ u : Fin (degree m),
        f (some (i, j)) = some (i, u) := by
      intro j
      have hleft := hf (some (i, j))
      cases hj : f (some (i, j)) with
      | none =>
        have hj0 : j = 0 := by simpa [host, hj] using hleft.1
        subst j
        exact False.elim (hcross (by simpa [hj] using hleft.2))
      | some r =>
        rcases r with ⟨t, a⟩
        have ht : i = t := ((show host m (some (i, j)) (some (t, a)) from hj ▸ hleft.1)).1
        subst t
        exact ⟨a, rfl⟩
    choose g hg using hmoves
    have hginj : Function.Injective g := by
      intro a b hab
      have hh : f (some (i, a)) = f (some (i, b)) := by rw [hg, hg, hab]
      simpa using f.injective hh
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hginj (0 : Fin (degree m))
    have hz : f (some (i, j)) = f none := by rw [hg, hj, hnone]
    have he := f.injective hz
    cases he


private instance sampling_prob (m : ℕ) : IsProbabilityMeasure (sampling m) := by
  unfold sampling
  infer_instance

private theorem coordinate_event (m : ℕ) {β : Type} [Fintype β]
    (a : β ↪ Side m × Side m) (b : Bool) :
    (sampling m).real {ω | ∀ j, ω (a j) = b} =
      (if b then (keepProbability m : ℝ) else 1 - (keepProbability m : ℝ)) ^
        Fintype.card β := by
  classical
  let s : Finset (Side m × Side m) := Finset.univ.map a
  have hs : {ω : Coin m | ∀ j, ω (a j) = b} = (s : Set (Side m × Side m)).pi (fun _ ↦ {b}) := by
    ext ω
    simp [s, Set.mem_pi]
  rw [hs, measureReal_def, sampling, Measure.pi_pi_finset]
  have hb : (bernoulliMeasure true false (keepProbability m)).real {b} =
      if b then (keepProbability m : ℝ) else 1 - (keepProbability m : ℝ) := by
    cases b
    · exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)
  rw [Finset.prod_const, ENNReal.toReal_pow, ← measureReal_def, hb]
  simp [s]

private def endPair (m : ℕ) (i : Fin (degree m)) : Bool ↪ Side m × Side m where
  toFun b := if b then (none, some (i, 0)) else (some (i, 0), none)
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

private def incident (m : ℕ) (v : Side m ⊕ Side m) : Fin (degree m) ↪ Side m × Side m where
  toFun j :=
    match v with
    | .inl l => (l, neighbor m l j)
    | .inr r => (neighbor m r j, r)
  inj' := by
    intro a b h
    cases v with
    | inl l => exact neighbor_inj m l (congrArg Prod.snd h)
    | inr r => exact neighbor_inj m r (congrArg Prod.fst h)

private theorem noIsolated_or_isolated (m : ℕ) (ω : Coin m)
    (h : ¬ noIsolated (retained (host m) ω)) :
    ∃ v, ∀ j, ω (incident m v j) = false := by
  simp only [noIsolated, not_and_or, not_forall, not_exists] at h
  rcases h with ⟨l, h⟩ | ⟨r, h⟩
  · refine ⟨.inl l, fun j ↦ ?_⟩
    change ω (l, neighbor m l j) = false
    simpa [retained, neighbor_spec] using h (neighbor m l j)
  · refine ⟨.inr r, fun j ↦ ?_⟩
    have hr := (host_symm m r (neighbor m r j)).1 (neighbor_spec m r j)
    change ω (neighbor m r j, r) = false
    simpa [retained, hr] using h (neighbor m r j)

private theorem matching_probability (m : ℕ) :
    (sampling m).real {ω | hasPerfectMatching (retained (host m) ω)} ≤
      (degree m : ℝ) * (keepProbability m : ℝ) ^ 2 := by
  let events (i : Fin (degree m)) : Set (Coin m) := {ω | ∀ b, ω (endPair m i b) = true}
  calc
    _ ≤ (sampling m).real (⋃ i, events i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω h
      obtain ⟨i, hleft, hright⟩ := matching_uses_pair m ω h
      exact Set.mem_iUnion.mpr ⟨i, fun b ↦ by cases b; exact hright; exact hleft⟩
    _ ≤ ∑ i, (sampling m).real (events i) := measureReal_iUnion_fintype_le events
    _ = _ := by
      have he (i : Fin (degree m)) : (sampling m).real (events i) =
          (keepProbability m : ℝ) ^ 2 := by
        simpa only [Fintype.card_bool, Bool.true_eq, if_true] using coordinate_event m (endPair m i) true
      simp [he, Finset.sum_const]

private theorem isolated_probability (m : ℕ) :
    (sampling m).real {ω | ¬ noIsolated (retained (host m) ω)} ≤
      (2 * Fintype.card (Side m) : ℝ) * (1 - (keepProbability m : ℝ)) ^ degree m := by
  let events (v : Side m ⊕ Side m) : Set (Coin m) := {ω | ∀ j, ω (incident m v j) = false}
  calc
    _ ≤ (sampling m).real (⋃ v, events v) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω h
      obtain ⟨v, hv⟩ := noIsolated_or_isolated m ω h
      exact Set.mem_iUnion.mpr ⟨v, hv⟩
    _ ≤ ∑ v, (sampling m).real (events v) := measureReal_iUnion_fintype_le events
    _ = _ := by simp [events, coordinate_event, Finset.sum_const, two_mul]

private def scale (m : ℕ) : ℝ := (m : ℝ) + 1

private theorem scale_one_le (m : ℕ) : 1 ≤ scale m := by
  change 1 ≤ (m : ℝ) + 1
  exact le_add_of_nonneg_left (Nat.cast_nonneg m)

private theorem scale_pos (m : ℕ) : 0 < scale m := zero_lt_one.trans_le (scale_one_le m)

private theorem scale_tendsto : Tendsto scale atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private theorem degree_cast (m : ℕ) : (degree m : ℝ) = scale m ^ 4 := by
  simp [degree, scale]

private theorem side_cast (m : ℕ) : (Fintype.card (Side m) : ℝ) = scale m ^ 8 + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, degree_cast]
  ring

private theorem prob_degree (m : ℕ) : (keepProbability m : ℝ) * degree m = scale m := by
  rw [degree_cast]
  change (1 / scale m) ^ 3 * scale m ^ 4 = scale m
  field_simp [(scale_pos m).ne']

private theorem matching_bound_simplify (m : ℕ) :
    (degree m : ℝ) * (keepProbability m : ℝ) ^ 2 = (scale m ^ 2)⁻¹ := by
  rw [degree_cast]
  change scale m ^ 4 * ((1 / scale m) ^ 3) ^ 2 = (scale m ^ 2)⁻¹
  field_simp [(scale_pos m).ne']

private theorem above_threshold :
    ∀ᶠ m in atTop, 2 * Real.log (Fintype.card (Side m) : ℝ) / (degree m : ℝ) ≤
      (keepProbability m : ℝ) := by
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < (1 / 18 : ℝ) by norm_num)
  filter_upwards [scale_tendsto.eventually_ge_atTop 2, scale_tendsto.eventually hlog] with m hm hl
  have hx := scale_pos m
  rw [div_le_iff₀ (by rw [degree_cast]; positivity), prob_degree, side_cast]
  have hcard : scale m ^ 8 + 1 ≤ scale m ^ 9 := by
    have hp : 1 ≤ scale m ^ 8 := one_le_pow₀ (scale_one_le m)
    rw [pow_succ]
    nlinarith only [hp, mul_le_mul_of_nonneg_left hm (show 0 ≤ scale m ^ 8 by positivity)]
  have hg := Real.log_le_log (by positivity : 0 < scale m ^ 8 + 1) hcard
  rw [Real.log_pow] at hg
  norm_num at hg
  have habs : Real.log (scale m) ≤ (1 / 18 : ℝ) * scale m := by
    simpa [Real.norm_eq_abs, abs_of_pos hx, abs_of_nonneg (Real.log_nonneg (scale_one_le m))] using hl
  linarith

private theorem absent_incident_bound (m : ℕ) :
    (1 - (keepProbability m : ℝ)) ^ degree m ≤ Real.exp (-scale m) := by
  have h := Real.add_one_le_exp (-(keepProbability m : ℝ))
  calc
    _ ≤ Real.exp (-(keepProbability m : ℝ)) ^ degree m :=
      pow_le_pow_left₀ (sub_nonneg.mpr (keepProbability m).2.2) (by linarith) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_neg, mul_comm ((degree m : ℝ)), prob_degree]

private def good (m : ℕ) : Set (Coin m) :=
  {ω | noIsolated (retained (host m) ω) ∧ ¬ hasPerfectMatching (retained (host m) ω)}

private theorem bad_probability_bound (m : ℕ) :
    (sampling m).real (good m)ᶜ ≤
      2 * (scale m ^ 8 + 1) * Real.exp (-scale m) + (scale m ^ 2)⁻¹ := by
  have he : (good m)ᶜ =
      {ω | ¬ noIsolated (retained (host m) ω)} ∪
      {ω | hasPerfectMatching (retained (host m) ω)} := by
    ext ω
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  rw [he]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (isolated_probability m).trans ?_
    rw [side_cast]
    exact mul_le_mul_of_nonneg_left (absent_incident_bound m) (by positivity)
  · simpa only [matching_bound_simplify] using matching_probability m

private theorem good_tendsto : Tendsto (fun m ↦ (sampling m).real (good m)) atTop (nhds 1) := by
  have he : Tendsto (fun x : ℝ ↦ 2 * (x ^ 8 + 1) * Real.exp (-x)) atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).add
      Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2
    rw [add_zero, mul_zero] at h
    exact h.congr (fun x ↦ by ring)
  have hi : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hb : Tendsto (fun m ↦ (sampling m).real (good m)ᶜ) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) bad_probability_bound ?_
    simpa only [zero_add, Function.comp_def] using (he.add hi).comp scale_tendsto
  have hg : Tendsto (fun m ↦ 1 - (sampling m).real (good m)ᶜ) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hb
  refine hg.congr (fun m ↦ ?_)
  rw [measureReal_compl (μ := sampling m) (MeasurableSet.of_discrete : MeasurableSet (good m))]
  simp

end OMA.S_mo_267627

theorem OMA.solution : type_of% @OMA.S_mo_267627.main :=
  ⟨host, fun m ↦ ⟨left_card m, right_card m⟩, above_threshold, good_tendsto⟩
