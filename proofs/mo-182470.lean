import OMAStatements.S_mo_182470

open OMA.S_mo_182470 Filter Set
open scoped Topology

namespace OMA.X_mo_182470

private noncomputable def jump (b t : unitInterval) : ℝ :=
  if b ≤ t then 1 else 0

private lemma jump_cadlag (b : unitInterval) : Cadlag (jump b) := by
  refine ⟨?_, ?_⟩
  · intro t
    by_cases ht : b ≤ t
    · show Tendsto (jump b) (𝓝[≥] t) (𝓝 (jump b t))
      rw [show jump b t = 1 by simp [jump, ht]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [jump, ht.trans (show t ≤ s from hs)]
    · show Tendsto (jump b) (𝓝[≥] t) (𝓝 (jump b t))
      rw [show jump b t = 0 by simp [jump, ht]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge ht))]
        with s (hs : s < b)
      simp [jump, hs.not_ge]
  · intro t _
    by_cases ht : t ≤ b
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [jump, ((show s < t from hs).trans_le ht).not_ge]
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge ht))]
        with s (hs : b < s)
      simp [jump, hs.le]

private lemma jump_dist_le (a b s t : unitInterval) :
    |jump a s - jump b t| ≤ 1 := by
  unfold jump
  split <;> split <;> norm_num

private def perturb (e t : ℝ) := t + e*t*(1-t)

private lemma perturb_strict {e : ℝ} (he : 0 < e) (he' : e < 1) :
    StrictMonoOn (perturb e) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases hx with ⟨hx, hx'⟩
  rcases hy with ⟨hy, hy'⟩
  have h : 0 < 1 + e*(1-x-y) := by
    have hbound := mul_le_mul_of_nonneg_left (show -1 ≤ 1-x-y by linarith) he.le
    linarith
  have hdiff := mul_pos (sub_pos.mpr hxy) h
  unfold perturb
  nlinarith

private lemma perturb_map {e : ℝ} (he : 0 < e) (he' : e < 1)
    (t : unitInterval) : perturb e t.val ∈ Icc (0 : ℝ) 1 := by
  have hlo : perturb e 0 ≤ perturb e t.val :=
    (perturb_strict he he').monotoneOn (by norm_num) t.property t.property.1
  have hhi : perturb e t.val ≤ perturb e 1 :=
    (perturb_strict he he').monotoneOn t.property (by norm_num) t.property.2
  exact ⟨by simpa [perturb] using hlo, by simpa [perturb] using hhi⟩

private def perturbInterval (e : ℝ) (he : 0 < e) (he' : e < 1)
    (t : unitInterval) : unitInterval := ⟨perturb e t.val, perturb_map he he' t⟩

private lemma perturb_timeChange (e : ℝ) (he : 0 < e) (he' : e < 1) :
    IsTimeChange (perturbInterval e he he') := by
  have hstr : StrictMono (perturbInterval e he he') := fun a b hab =>
    perturb_strict he he' a.property b.property hab
  have hc : Continuous (perturb e) := by unfold perturb; fun_prop
  refine ⟨hstr, (hc.comp continuous_subtype_val).subtype_mk _, ⟨hstr.injective, ?_⟩, ?_, ?_⟩
  · intro b
    have hh : b.val ∈ Icc (perturb e 0) (perturb e 1) := by simpa [perturb] using b.property
    obtain ⟨a,ha,hab⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn hh
    exact ⟨⟨a,ha⟩, Subtype.ext hab⟩
  · apply Subtype.ext
    norm_num [perturbInterval, perturb]
  · apply Subtype.ext
    norm_num [perturbInterval, perturb]

end OMA.X_mo_182470

open OMA.X_mo_182470

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182470.main) := by
  rintro ⟨c,C,hc,_,h⟩
  let e := min (c/2) (1/2)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hec : e < c := (min_le_left _ _).trans_lt (by linarith)
  let l := perturbInterval e he he1
  have hl : IsTimeChange l := perturb_timeChange e he he1
  obtain ⟨a,ha⟩ := hl.2.2.1.2 half
  have hlt : a < half := by
    apply hl.1.lt_iff_lt.mp
    rw [ha]
    change (1/2 : ℝ) < perturb e (1/2)
    unfold perturb
    linarith
  have hcomp : jump half ∘ l = jump a := by
    funext x
    simp [jump, Function.comp_def, ← ha, hl.1.le_iff_le]
  have hρ : rho (jump half) (jump a) ≤ e := by
    unfold rho
    refine ciInf_le_of_le ?_ ⟨l,hl⟩ ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨t,rfl⟩
      apply le_max_of_le_left
      unfold unifDist
      exact (abs_nonneg _).trans (le_ciSup (f := fun x : unitInterval => |(jump half ∘ t.val) x - jump a x|)
        ⟨1, fun y ⟨s,hs⟩ => hs ▸ jump_dist_le _ _ _ _⟩ 0)
    · rw [hcomp]
      refine max_le (le_trans ?_ he.le) ?_
      · simp [unifDist]
      · apply ciSup_le
        intro t
        change |perturb e t.val - t.val| ≤ e
        have ht : 0 ≤ t.val := t.property.1
        have ht' : t.val ≤ 1 := t.property.2
        rw [show perturb e t.val - t.val = e * (t.val*(1-t.val)) by unfold perturb; ring,
          abs_of_nonneg (mul_nonneg he.le (mul_nonneg ht (by linarith)))]
        have hh := mul_le_mul_of_nonneg_left (show 1-t.val ≤ 1 by linarith) ht
        exact mul_le_of_le_one_right he.le (by linarith)
  have hρ₁ : rho1 (jump half) (jump a) ≤ e := by
    simpa [rho1, jump, hlt.le] using hρ
  have hρ₂ : 1 ≤ rho2 (jump half) (jump a) := by
    letI : Nonempty {k : unitInterval → unitInterval // IsTimeChange k ∧ k half = half} :=
      ⟨⟨id, ⟨fun _ _ hh => hh, continuous_id, Function.bijective_id, rfl, rfl⟩, rfl⟩⟩
    unfold rho2
    apply le_ciInf
    intro t
    apply le_max_of_le_left
    unfold unifDist
    have hta : t.val a < half := by simpa only [t.property.2] using t.property.1.1 hlt
    have hb := le_ciSup (f := fun x => |(jump half ∘ t.val) x - jump a x|)
      ⟨1, fun y ⟨s,hs⟩ => hs ▸ jump_dist_le _ _ _ _⟩ a
    simpa [jump, Function.comp_def, hta.not_ge] using hb
  have hh := (h _ _ (jump_cadlag half) (jump_cadlag a)).1
  have hle := mul_le_mul_of_nonneg_left hρ₂ hc.le
  linarith
