import OMAStatements.S_mo_475033

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal

namespace OMA.X_mo_475033

theorem select_near_sup {X : Type*} [MeasurableSpace X] (F : ℕ → X → ℝ)
    (hF : ∀ n, Measurable (F n)) (hFn : ∀ n x, 0 ≤ F n x) :
    ∃ k : X → ℕ, Measurable k ∧ ∀ x, (⨆ n, F n x) ≤ 2 * F (k x) x := by
  classical
  let S (x : X) := ⨆ n, F n x
  have hS : Measurable S := Measurable.iSup hF
  have hchoose (x : X) : ∃ n, S x ≤ 2 * F n x := by
    by_cases hb : BddAbove (range fun n => F n x)
    · have hs : 0 ≤ S x := (hFn 0 x).trans (le_ciSup hb 0)
      by_cases hzero : S x = 0
      · exact ⟨0, by rw [hzero]; exact mul_nonneg (by norm_num) (hFn 0 x)⟩
      · by_contra! h
        have hbound : S x ≤ S x / 2 := ciSup_le fun n => by linarith [h n]
        exact hzero (by linarith)
    · have hzero : S x = 0 := Real.sSup_of_not_bddAbove hb
      exact ⟨0, by rw [hzero]; exact mul_nonneg (by norm_num) (hFn 0 x)⟩
  refine ⟨fun x => Nat.find (hchoose x), measurable_find hchoose ?_, fun x => Nat.find_spec (hchoose x)⟩
  intro n
  exact measurableSet_le hS (measurable_const.mul (hF n))

theorem sup_dense_eq (q : ℕ → Icc (0 : ℝ) 1) (hq : DenseRange q)
    (g : ℝ → ℝ) (hg : Continuous g) (hn : ∀ t, 0 ≤ g t) :
    (⨆ t ∈ Icc (0 : ℝ) 1, g t) = ⨆ n, g (q n) := by
  let _ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hb : BddAbove (g '' Icc (0 : ℝ) 1) := (isCompact_Icc.image hg).bddAbove
  have hsub : BddAbove (range fun t : Icc (0 : ℝ) 1 => g t) :=
    hb.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, t.property, rfl⟩)
  have hnat : BddAbove (range fun n => g (q n)) :=
    hb.mono (by rintro _ ⟨n, rfl⟩; exact ⟨q n, (q n).property, rfl⟩)
  have hzero : sSup (∅ : Set ℝ) ≤ ⨆ t : Icc (0 : ℝ) 1, g t := by
    rw [Real.sSup_empty]
    exact (hn (q 0)).trans (le_ciSup hsub (q 0))
  rw [cbiSup_eq_ciSup_subtype hsub hzero]
  apply le_antisymm
  · apply ciSup_le
    intro t
    have hc : Continuous (fun t : Icc (0 : ℝ) 1 => g t) := hg.comp continuous_subtype_val
    exact hq.induction_on t (isClosed_Iic.preimage hc) (fun n => le_ciSup hnat n)
  · exact ciSup_le fun n => le_ciSup hsub (q n)

theorem memLp_segment {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {u v : X → ℝ} (hu : MemLp u p μ) (hv : MemLp v p μ)
    (t : X → ℝ) (ht : Measurable t) (ht0 : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1) :
    MemLp (fun x => u x + t x * v x) p μ := by
  apply hu.add
  refine hv.of_le (ht.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs (t x), abs_of_nonneg (ht0 x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ht1 x)

end OMA.X_mo_475033

open OMA.X_mo_475033

theorem OMA.solution : type_of% @OMA.S_mo_475033.main := by
  intro N Ω _ _ p _ _ f hf _ hop u v hu hv
  classical
  let X := EuclideanSpace ℝ (Fin N)
  let μ : Measure X := volume.restrict Ω
  let _ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨q, hq⟩ := exists_dense_seq (Icc (0 : ℝ) 1)
  let G (n : ℕ) (x : X) := f x (u x + (q n : ℝ) * v x)
  have hG (n : ℕ) : AEMeasurable (G n) μ :=
    (hop _ (memLp_segment hu hv _ measurable_const
      (fun _ => (q n).property.1) (fun _ => (q n).property.2))).aemeasurable
  let F (n : ℕ) (x : X) := |(hG n).mk (G n) x|
  have hFm (n : ℕ) : Measurable (F n) := (hG n).measurable_mk.abs
  have hFG : ∀ᵐ x ∂μ, ∀ n, F n x = |G n x| := by
    rw [ae_all_iff]
    intro n
    filter_upwards [(hG n).ae_eq_mk] with x hx
    exact congrArg abs hx.symm
  obtain ⟨k, hkm, hk⟩ := select_near_sup F hFm (fun _ _ => abs_nonneg _)
  let t (x : X) : ℝ := q (k x)
  have htm : Measurable t := (measurable_of_countable fun n : ℕ => (q n : ℝ)).comp hkm
  have hsel := hop (fun x => u x + t x * v x) (memLp_segment hu hv t htm
    (fun x => (q (k x)).property.1) (fun x => (q (k x)).property.2))
  let H (x : X) := ⨆ t ∈ Icc (0 : ℝ) 1, |f x (u x + t * v x)|
  have hHeq : H =ᵐ[μ] fun x => ⨆ n, F n x := by
    filter_upwards [hf, hFG] with x hxc hx
    have hcont : Continuous (fun r : ℝ => |f x (u x + r * v x)|) :=
      (hxc.comp (continuous_const.add (continuous_id.mul continuous_const))).abs
    rw [show H x = ⨆ r ∈ Icc (0 : ℝ) 1, |f x (u x + r * v x)| from rfl,
      sup_dense_eq q hq _ hcont (fun _ => abs_nonneg _)]
    simp only [hx, G]
  have hHmeas : AEStronglyMeasurable H μ :=
    (Measurable.iSup hFm).aestronglyMeasurable.congr hHeq.symm
  refine (hsel.abs.const_mul (2 : ℝ)).mono' hHmeas ?_
  filter_upwards [hHeq, hFG] with x he hf'
  have hnonneg : 0 ≤ H x := by
    rw [he]
    by_cases hb : BddAbove (range fun n => F n x)
    · exact (abs_nonneg _).trans (le_ciSup hb 0)
    · exact (Real.sSup_of_not_bddAbove hb).ge
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, he]
  have hchosen := hk x
  rw [hf' (k x)] at hchosen
  exact hchosen
