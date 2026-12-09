import OMAStatements.S_mo_227709

namespace OMA.S_mo_227709

open Filter Cardinal Set

universe u

variable {α β : Type u} [LinearOrder α]

private lemma bounded_not_mem (U : NormalMeasure α) {s : Set α} {a : α}
    (h : s ⊆ Iic a) : s ∉ U.ultrafilter := by
  intro hs
  have hi : s ∩ Ioi a ∈ U.ultrafilter := Filter.inter_mem hs (U.tails a)
  have he : s ∩ Ioi a = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun b hb ↦ (not_lt_of_ge (h hb.1)) hb.2)
  rw [he] at hi
  exact Filter.empty_notMem (U.ultrafilter : Filter α) hi

-- Diagonal intersection refines a family of size at most that of the measure space.
private lemma diagonal_refine (U : NormalMeasure α) (e : β ↪ α)
    (f : β → Set α) (hf : ∀ j, f j ∈ U.ultrafilter) :
    ∃ y ∈ U.ultrafilter, ∀ j, ∃ a : α, y ∩ (f j)ᶜ ⊆ Iic a := by
  classical
  let F : α → Set α := Function.extend e f (fun _ ↦ Set.univ)
  have hext (j : β) : F (e j) = f j := e.injective.extend_apply _ _ _
  have hF (a : α) : F a ∈ U.ultrafilter := by
    by_cases h : ∃ j, e j = a
    · obtain ⟨j, rfl⟩ := h
      exact hext j ▸ hf j
    · have he : F a = Set.univ := Function.extend_apply' _ _ _ h
      rw [he]
      exact Filter.univ_mem
  refine ⟨{b | ∀ a < b, b ∈ F a}, U.diagonal F hF, fun j ↦ ⟨e j, ?_⟩⟩
  intro b hb
  apply le_of_not_gt
  intro hlt
  exact hb.2 (hext j ▸ hb.1 (e j) hlt)

private lemma bounded_of_predecessors [LinearOrder β] (x : β → Set α)
    (h : ∀ i j, j < i → ∃ a : α, x i ∩ x j ⊆ Iic a) :
    BoundedIntersections x := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simpa only [inter_comm] using h j i hlt
  · exact h i j hgt

private lemma separates (e : β → NormalMeasure α) (x : β → Set α)
    (hm : ∀ i, x i ∈ (e i).ultrafilter) (hb : BoundedIntersections x) :
    ∀ i j, j ≠ i → x i ∉ (e j).ultrafilter := by
  intro i j hne h
  obtain ⟨a, ha⟩ := hb i j hne.symm
  exact bounded_not_mem (e j) ha (Filter.inter_mem h (hm j))

private lemma refine_discrete [LinearOrder β]
    (hprior : ∀ i : β, Nonempty (Iio i ↪ α))
    (e : β ↪ NormalMeasure α) (x : β → Set α) (hx : Discretizes e x) :
    ∃ y : β → Set α, Discretizes e y ∧ BoundedIntersections y := by
  classical
  have he (i : β) :
      ∃ y ∈ (e i).ultrafilter, ∀ j : Iio i, ∃ a : α, y ∩ (x j.val) ⊆ Iic a := by
    obtain ⟨b⟩ := hprior i
    simpa only [compl_compl] using diagonal_refine (e i) b (fun j ↦ (x j.val)ᶜ)
      (fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr ((hx j.val).2 i (ne_of_gt j.prop)))
  choose y hmem hy using he
  let z (i : β) := x i ∩ y i
  have hz (i : β) : z i ∈ (e i).ultrafilter := Filter.inter_mem (hx i).1 (hmem i)
  have hb : BoundedIntersections z := by
    apply bounded_of_predecessors
    intro i j hj
    obtain ⟨a, ha⟩ := hy i ⟨j, hj⟩
    exact ⟨a, fun b hb ↦ ha ⟨hb.1.2, hb.2.1⟩⟩
  exact ⟨z, fun i ↦ ⟨hz i, separates e z hz hb i⟩, hb⟩

private lemma measure_eq_of_ultrafilter_eq {U V : NormalMeasure α}
    (h : U.ultrafilter = V.ultrafilter) : U = V := by
  cases U
  cases V
  congr

private lemma distinguishing_set {U V : NormalMeasure α} (hne : V ≠ U) :
    ∃ s ∈ V.ultrafilter, s ∉ U.ultrafilter := by
  by_contra! h
  apply hne
  apply measure_eq_of_ultrafilter_eq
  exact (Ultrafilter.eq_of_le (Filter.le_def.mpr h)).symm

private structure Witness (U : NormalMeasure α) where
  measure : NormalMeasure α
  carrier : Set α
  mem_measure : carrier ∈ measure.ultrafilter
  notMem_base : carrier ∉ U.ultrafilter

private lemma extend_witness (U : NormalMeasure α)
    (hnon : ∀ y ∈ U.ultrafilter, ∃ V : NormalMeasure α, V ≠ U ∧ y ∈ V.ultrafilter)
    (e : β ↪ α) (previous : β → Witness U) :
    ∃ w : Witness U, ∀ j, ∃ a : α, w.carrier ∩ (previous j).carrier ⊆ Iic a := by
  have hc (j : β) : (previous j).carrierᶜ ∈ U.ultrafilter :=
    Ultrafilter.compl_mem_iff_notMem.mpr (previous j).notMem_base
  obtain ⟨y, hy, hb⟩ := diagonal_refine U e _ hc
  obtain ⟨V, hne, hyv⟩ := hnon y hy
  obtain ⟨s, hs, hsu⟩ := distinguishing_set hne
  refine ⟨⟨V, y ∩ s, Filter.inter_mem hyv hs, ?_⟩, ?_⟩
  · intro h
    exact hsu (Filter.mem_of_superset h inter_subset_right)
  · intro j
    obtain ⟨a, ha⟩ := hb j
    refine ⟨a, fun b hb ↦ ha ⟨hb.1.1, ?_⟩⟩
    simpa only [compl_compl] using hb.2

-- At each stage, the previous witnesses are excluded modulo bounded sets.
private lemma witnesses_of_nonisolated [LinearOrder β] [WellFoundedLT β]
    (hprior : ∀ i : β, Nonempty (Iio i ↪ α))
    (U : NormalMeasure α)
    (hnon : ∀ y ∈ U.ultrafilter, ∃ V : NormalMeasure α, V ≠ U ∧ y ∈ V.ultrafilter) :
    ∃ (e : β ↪ NormalMeasure α) (x : β → Set α),
      Discretizes e x ∧ BoundedIntersections x := by
  classical
  let step (i : β) (previous : ∀ j, j < i → Witness U) : Witness U :=
    (extend_witness U hnon (hprior i).some (fun j : Iio i ↦ previous j.val j.prop)).choose
  let w : β → Witness U := WellFoundedLT.fix step
  let x (i : β) := (w i).carrier
  have hb : BoundedIntersections x := by
    apply bounded_of_predecessors
    intro i j hj
    change ∃ a : α, (w i).carrier ∩ (w j).carrier ⊆ Iic a
    have hstep : w i = step i (fun j _ ↦ w j) := WellFoundedLT.fix_eq step i
    rw [hstep]
    exact (extend_witness U hnon (hprior i).some (fun j : Iio i ↦ w j.val)).choose_spec ⟨j, hj⟩
  let f (i : β) := (w i).measure
  have hf (i : β) : x i ∈ (f i).ultrafilter := (w i).mem_measure
  have hsep := separates f x hf hb
  let e : β ↪ NormalMeasure α := ⟨f, fun i j h ↦ by
    by_contra hne
    exact hsep i j (Ne.symm hne) (h ▸ hf i)⟩
  exact ⟨e, x, fun i ↦ ⟨hf i, hsep i⟩, hb⟩

private lemma exists_family [LinearOrder β] [WellFoundedLT β]
    (hprior : ∀ i : β, Nonempty (Iio i ↪ α))
    (hcard : #β ≤ #(NormalMeasure α)) :
    ∃ (e : β ↪ NormalMeasure α) (x : β → Set α),
      Discretizes e x ∧ BoundedIntersections x := by
  classical
  by_cases h : ∀ U : NormalMeasure α, ∃ y ∈ U.ultrafilter,
      ∀ V : NormalMeasure α, V ≠ U → y ∉ V.ultrafilter
  · obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
    choose x hmem hsep using h
    refine ⟨e, refine_discrete hprior e (fun i ↦ x (e i)) (fun i ↦ ⟨hmem (e i), ?_⟩)⟩
    exact fun j hne ↦ hsep (e i) (e j) (fun heq ↦ hne (e.injective heq))
  · push_neg at h
    obtain ⟨U, hU⟩ := h
    exact witnesses_of_nonisolated hprior U hU

private theorem prove_both : type_of% @OMA.S_mo_227709.main := by
  intro κ _
  dsimp
  have hprior (i : (Order.succ κ).ord.ToType) : Nonempty (Iio i ↪ κ.ord.ToType) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_ord_toType]
    apply (Order.lt_succ_iff).mp
    simpa [Ordinal.type_toType] using Cardinal.mk_Iio_lt i
  exact ⟨refine_discrete hprior, fun h ↦ exists_family hprior (by simpa using h)⟩

end OMA.S_mo_227709

theorem OMA.solution : type_of% @OMA.S_mo_227709.main :=
  OMA.S_mo_227709.prove_both
