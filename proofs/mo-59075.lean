import OMAStatements.S_mo_59075

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_59075.main := by
  classical
  let z : ℝ → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, by norm_num⟩
  change IsClosed {z} ∧ ¬ MeasurableSet {z}
  refine ⟨isClosed_singleton, fun hs => ?_⟩
  obtain ⟨J, t, hJ, he⟩ := hs.eq_preimage_restrict_countable
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ J := by
    by_contra! hall
    exact Cardinal.not_countable_real (by simpa [Set.eq_univ_of_forall hall] using hJ)
  let f := Function.update z r ⟨1, by norm_num⟩
  have hrestrict : J.domRestrict f = J.domRestrict z := by
    funext j
    have hne : (j : ℝ) ≠ r := fun e => hr (e ▸ j.2)
    simp [f, Set.domRestrict_apply, Function.update_of_ne hne]
  have hz : J.domRestrict z ∈ t := by
    rw [← Set.mem_preimage, ← he]
    simp
  have hf : f ∈ ({z} : Set _) := by simpa [he, hrestrict] using hz
  have h := congrArg Subtype.val (congrFun (Set.mem_singleton_iff.mp hf) r)
  norm_num [f, z] at h
