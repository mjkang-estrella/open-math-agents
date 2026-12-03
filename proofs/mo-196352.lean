import OMAStatements.S_mo_196352

namespace OMA.X_mo_196352

open OMA.S_mo_196352 MeasureTheory Set Filter
open scoped ENNReal Topology Classical

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem rect_mem {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    s ×ˢ t ∈ steps X Y := ⟨.rect s t hs ht,rfl⟩

theorem univ_step : (univ : Set (X × Y)) ∈ steps X Y := by
  simpa using rect_mem (X := X) (Y := Y) MeasurableSet.univ MeasurableSet.univ

theorem ring_steps : IsSetRing (steps X Y) where
  empty_mem := by simpa using rect_mem (X := X) (Y := Y) MeasurableSet.empty MeasurableSet.univ
  union_mem := by rintro s t ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a.union b,rfl⟩
  sdiff_mem := by rintro s t ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a.diff b,rfl⟩

theorem expr_meas (e : Expr X Y) : MeasurableSet e.eval := by
  induction e with
  | rect s t hs ht => exact hs.prod ht
  | union a b ha hb => exact ha.union hb
  | diff a b ha hb => exact ha.diff hb

theorem generates : (inferInstance : MeasurableSpace (X × Y)) = MeasurableSpace.generateFrom (steps X Y) := by
  apply le_antisymm
  · rw [← generateFrom_prod]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨s,hs,t,ht,rfl⟩
    exact rect_mem hs ht
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨e,rfl⟩
    exact expr_meas e

def coords {Z : Type*} (f : Set X → Set Y → Set Z) : Expr X Y → Finset (Set Z)
  | .rect s t _ _ => {f s t}
  | .union a b => coords f a ∪ coords f b
  | .diff a b => coords f a ∪ coords f b

theorem coords_meas {Z : Type*} [MeasurableSpace Z] (f : Set X → Set Y → Set Z)
    (hf : ∀ s t, MeasurableSet s → MeasurableSet t → MeasurableSet (f s t))
    (e : Expr X Y) : ∀ s ∈ coords f e, MeasurableSet s := by
  induction e with
  | rect s t hs ht => simpa [coords] using hf s t hs ht
  | union a b ha hb | diff a b ha hb =>
    intro s h
    exact (Finset.mem_union.mp h).elim (ha s) (hb s)

theorem refine_topology {Z ι : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Countable ι]
    (s : ι → Set Z) (hs : ∀ i, MeasurableSet (s i)) :
    ∃ _ : TopologicalSpace Z, BorelSpace Z ∧ PolishSpace Z ∧ ∀ i, IsClopen (s i) := by
  letI := upgradeStandardBorel Z
  let t : TopologicalSpace Z := inferInstance
  have hp0 : @PolishSpace Z t := inferInstance
  have hb0 : ‹MeasurableSpace Z› = @borel Z t := eq_borel_upgradeStandardBorel Z
  have h (i : ι) : ∃ t' : TopologicalSpace Z, t' ≤ t ∧ @PolishSpace Z t' ∧
      IsClosed[t'] (s i) ∧ IsOpen[t'] (s i) := (hs i).isClopenable
  choose T hle hPol hcl hop using h
  obtain ⟨w, hw, hwt, hwp⟩ := PolishSpace.exists_polishSpace_forall_le (t := t) T hle hPol
  refine ⟨w, ⟨?_⟩, hwp, fun i => ⟨?_,?_⟩⟩
  · exact hb0.trans (borel_eq_borel_of_le hwp hp0 hwt).symm
  · exact ⟨hw i _ (hcl i).isOpen_compl⟩
  · exact hw i _ (hop i)

theorem clopen_eval [TopologicalSpace X] [TopologicalSpace Y] (e : Expr X Y)
    (hx : ∀ s ∈ coords (fun s _ => s) e, IsClopen s)
    (hy : ∀ t ∈ coords (fun _ t => t) e, IsClopen t) : IsClopen e.eval := by
  induction e with
  | rect s t hs ht =>
    have h1 := hx s (by simp [coords])
    have h2 := hy t (by simp [coords])
    exact ⟨h1.1.prod h2.1,h1.2.prod h2.2⟩
  | union a b ha hb =>
    exact (ha (fun s h => hx s (Finset.mem_union_left _ h)) (fun t h => hy t (Finset.mem_union_left _ h))).union
      (hb (fun s h => hx s (Finset.mem_union_right _ h)) (fun t h => hy t (Finset.mem_union_right _ h)))
  | diff a b ha hb =>
    exact (ha (fun s h => hx s (Finset.mem_union_left _ h)) (fun t h => hy t (Finset.mem_union_left _ h))).diff
      (hb (fun s h => hx s (Finset.mem_union_right _ h)) (fun t h => hy t (Finset.mem_union_right _ h)))

theorem eventually_misses {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {K : Set Z} (hK : IsCompact K) {s : ℕ → Set Z} (hs : ∀ n, IsClosed (s n))
    (hm : Antitone s) (he : (⋂ n, s n) = ∅) : ∃ N, Disjoint K (s N) := by
  by_contra! h
  have hn (n) : (K ∩ s n).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp (h n)
  have hi := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => K ∩ s n) (fun n => inter_subset_inter_right _ (hm (Nat.le_succ n))) hn
    (hK.inter_right (hs 0)) (fun n => hK.isClosed.inter (hs n))
  obtain ⟨z,hz⟩ := hi
  have hm' : z ∈ ⋂ n, s n := mem_iInter.mpr (fun n => (mem_iInter.mp hz n).2)
  simpa [he] using hm'

theorem rectangle_escape [TopologicalSpace X] [TopologicalSpace Y] [PolishSpace X] [PolishSpace Y]
    [BorelSpace X] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (m : AddContent ℝ≥0∞ (steps X Y))
    (hx : ∀ s : Set X, MeasurableSet s → m (s ×ˢ (univ : Set Y)) = μ s)
    (hy : ∀ t : Set Y, MeasurableSet t → m ((univ : Set X) ×ˢ t) = ν t)
    {s : ℕ → Set (X × Y)} (hs : ∀ n, s n ∈ steps X Y) (hcl : ∀ n, IsClosed (s n))
    (hm : Antitone s) (he : (⋂ n, s n) = ∅) :
    Tendsto (fun n => m (s n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hhalf : 0 < ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := μ)) (ε/2) hhalf
  obtain ⟨L,hL,hν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν)) (ε/2) hhalf
  obtain ⟨N,hN⟩ := eventually_misses (hK.prod hL) hcl hm he
  have hK' := hK.isClosed.measurableSet.compl
  have hL' := hL.isClosed.measurableSet.compl
  have hX := rect_mem (Y := Y) hK' MeasurableSet.univ
  have hY := rect_mem (X := X) MeasurableSet.univ hL'
  have hsub : s N ⊆ (Kᶜ ×ˢ (univ : Set Y)) ∪ ((univ : Set X) ×ˢ Lᶜ) := by
    rintro ⟨x,y⟩ hh
    by_cases hx' : x ∈ K
    · exact Or.inr ⟨trivial,fun hy' => Set.disjoint_left.mp hN ⟨hx',hy'⟩ hh⟩
    · exact Or.inl ⟨hx',trivial⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  calc
    m (s n) ≤ m ((Kᶜ ×ˢ (univ : Set Y)) ∪ ((univ : Set X) ×ˢ Lᶜ)) :=
      addContent_mono ring_steps.isSetSemiring (hs n) (ring_steps.union_mem hX hY) ((hm hn).trans hsub)
    _ ≤ m (Kᶜ ×ˢ (univ : Set Y)) + m ((univ : Set X) ×ˢ Lᶜ) :=
      addContent_union_le ring_steps hX hY
    _ = μ Kᶜ + ν Lᶜ := by rw [hx _ hK',hy _ hL']
    _ ≤ ε/2+ε/2 := add_le_add (hμ μ rfl) (hν ν rfl)
    _ = ε := ENNReal.add_halves _

theorem continuity_at_empty [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : AddContent ℝ≥0∞ (steps X Y))
    (hx : ∀ s : Set X, MeasurableSet s → m (s ×ˢ (univ : Set Y)) = μ s)
    (hy : ∀ t : Set Y, MeasurableSet t → m ((univ : Set X) ×ˢ t) = ν t)
    {s : ℕ → Set (X × Y)} (hs : ∀ n, s n ∈ steps X Y)
    (hm : Antitone s) (he : (⋂ n, s n) = ∅) :
    Tendsto (fun n => m (s n)) atTop (𝓝 0) := by
  have hsteps := hs
  choose e hE using hs
  let xs := fun n => coords (fun a _ => a) (e n)
  let ys := fun n => coords (fun _ b => b) (e n)
  let f := fun i : Σ n, ↥(xs n) => i.2.val
  let g := fun i : Σ n, ↥(ys n) => i.2.val
  have hf (i) : MeasurableSet (f i) :=
    coords_meas _ (fun _ _ h _ => h) (e i.1) _ i.2.property
  have hg (i) : MeasurableSet (g i) :=
    coords_meas _ (fun _ _ _ h => h) (e i.1) _ i.2.property
  obtain ⟨tx,bx,px,hfx⟩ := refine_topology f hf
  obtain ⟨ty,by',py,hgy⟩ := refine_topology g hg
  apply rectangle_escape μ ν m hx hy hsteps _ hm he
  intro n
  rw [← hE n]
  exact (clopen_eval (e n) (fun a ha => hfx ⟨n,a,ha⟩) (fun b hb => hgy ⟨n,b,hb⟩)).1

end
end OMA.X_mo_196352

open OMA.S_mo_196352 OMA.X_mo_196352 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_196352.main := by
  intro X Y _ _ _ _ μ ν _ _ m hx hy
  have h1 : m univ = 1 := by simpa using hx univ MeasurableSet.univ
  have hfin (s) (hs : s ∈ steps X Y) : m s ≠ ⊤ := by
    have h := addContent_mono ring_steps.isSetSemiring hs univ_step (subset_univ s) (m := m)
    exact ne_top_of_le_ne_top (by simp [h1]) h
  have hσ := isSigmaSubadditive_of_addContent_iUnion_eq_tsum (m := m) ring_steps
    (fun f hf hu hd => addContent_iUnion_eq_sum_of_tendsto_zero ring_steps m hfin
      (fun {_} hs hm he => continuity_at_empty μ ν m hx hy hs hm he) hf hu hd)
  let γ := m.measure ring_steps.isSetSemiring generates.le hσ
  have hγ (s) (hs : s ∈ steps X Y) : γ s = m s :=
    m.measure_eq ring_steps.isSetSemiring generates hσ hs
  haveI : IsFiniteMeasure γ := ⟨by rw [hγ _ univ_step,h1]; simp⟩
  refine ⟨γ,hγ,?_⟩
  intro γ' hγ'
  exact (Measure.ext_prod (fun hs ht => (hγ _ (rect_mem hs ht)).trans
    (hγ' _ (rect_mem hs ht)).symm)).symm

