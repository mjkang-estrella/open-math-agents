import OMAStatements.S_mo_214596

open Filter Set OMA.S_mo_214596
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_214596.main := by
  intro n m K H G Hn Gn x xl hK hconv hH _ hG hcG hsl hHu hGu hx hmin hlim
  obtain ⟨y,hy,hsl⟩ := hsl
  obtain ⟨φ,hφ,hxlim⟩ := hlim
  have hmk (N : ℕ) : x N ∈ K := (hx N).1
  have hlimK : xl ∈ K := hK.isClosed.mem_of_tendsto hxlim (Eventually.of_forall fun N => hmk (φ N))
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hxw : Tendsto (x ∘ φ) atTop (𝓝[K] xl) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxlim,Eventually.of_forall (fun N => hmk (φ N))⟩
  have hReindex {f : E n → ℝ} {F : ℕ → E n → ℝ}
      (h : TendstoUniformlyOn F f atTop K) :
      TendstoUniformlyOn (fun N => F (φ N)) f atTop K := fun U hU => hφt.eventually (h U hU)
  have hHg : Tendsto (fun N => Hn (φ N) (x (φ N))) atTop (𝓝 (H xl)) :=
    (hReindex hHu).tendsto_comp (hH xl hlimK) hxw
  refine ⟨hlimK,fun i => ?_,?_⟩
  · have h := (hReindex (hGu i)).tendsto_comp (hG i xl hlimK) hxw
    exact le_of_tendsto h (Eventually.of_forall (fun N => mem_iInter.mp (hx (φ N)).2 i))
  · intro z hz hzG
    have hstrict (w : E n) (hw : w ∈ K) (hG' : ∀ i, G i w < 0) : H xl ≤ H w := by
      have hc (i : Fin m) : ∀ᶠ N in atTop, Gn (φ N) i w ≤ 0 := by
        have h := (((hGu i).tendsto_at hw).comp hφt)
        exact (h.eventually (gt_mem_nhds (hG' i))).mono fun _ hn => hn.le
      have hall : ∀ᶠ N in atTop, ∀ i, Gn (φ N) i w ≤ 0 :=
        Filter.eventually_all.mpr hc
      have hfeas : ∀ᶠ N in atTop, w ∈ FeasN Gn K (φ N) :=
        hall.mono fun N h => ⟨hw,mem_iInter.mpr h⟩
      exact le_of_tendsto_of_tendsto hHg (((hHu.tendsto_at hw).comp hφt))
        (hfeas.mono (fun N h => hmin (φ N) w h))
    let w (t : ℝ) := (1-t) • z+t • y
    have hwK {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : w t ∈ K :=
      hconv hz hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hwG {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (i : Fin m) : G i (w t) < 0 := by
      apply (hcG i).2 hz hy (sub_nonneg.mpr ht.2) ht.1.le (by ring) |>.trans_lt
      change (1-t)*G i z+t*G i y < 0
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hzG i))
        (mul_neg_of_pos_of_neg ht.1 (hsl i))
    have hw0 : w 0 = z := by simp [w]
    have hwt : Tendsto w (𝓝[>] (0:ℝ)) (𝓝[K] z) := by
      have hw : Continuous w := by dsimp [w]; fun_prop
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      have hh : Tendsto w (𝓝 (0:ℝ)) (𝓝 (w 0)) := hw.continuousAt
      rw [hw0] at hh
      exact hh.mono_left nhdsWithin_le_nhds
      have hI : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
        mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)))) (fun t ht => ⟨ht.1,ht.2.le⟩)
      exact Filter.Eventually.mono (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 1 from hI)
        (fun t ht => hwK ⟨ht.1.le,ht.2⟩)
    have hI : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
      mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)))) (fun t ht => ⟨ht.1,ht.2.le⟩)
    exact ge_of_tendsto ((hH z hz).tendsto.comp hwt)
      (Filter.Eventually.mono (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 1 from hI)
        (fun t ht => hstrict _ (hwK ⟨ht.1.le,ht.2⟩) (hwG ht)))
