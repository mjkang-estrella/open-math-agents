import OMAStatements.S_mo_466169

open Finset OMA.S_mo_466169

theorem OMA.solution : type_of% @OMA.S_mo_466169.main := by
  classical
  intro n hn
  let j : Fin n := ⟨0, hn⟩
  let cube : Finset (Fin n) := univ
  let base := (cube.erase j).powerset
  have hbase : base.card = 2 ^ (n - 1) := by
    simp [base, cube, card_powerset, card_erase_of_mem]
  have lower (S : Finset (Finset (Fin n))) (hS : 2 ^ (n - 1) < S.card) :
      1 ≤ min (maxInDeg S) (maxOutDeg S) := by
    have hedge : ∃ u ∈ S, ∃ v ∈ S, dirEdge u v := by
      by_contra hnone
      have hmaps : Set.MapsTo (fun u : Finset (Fin n) => u.erase j) ↑S ↑base := by
        intro u hu
        apply mem_powerset.mpr
        exact erase_subset_erase _ (subset_univ _)
      have hinj : Set.InjOn (fun u : Finset (Fin n) => u.erase j) ↑S := by
        intro u hu v hv heq
        change u.erase j = v.erase j at heq
        by_cases hU : j ∈ u <;> by_cases hV : j ∈ v
        · simpa only [insert_erase hU, insert_erase hV] using congrArg (insert j) heq
        · have huv : u = insert j v := by
            rw [← erase_eq_of_notMem hV, ← heq, insert_erase hU]
          exact False.elim (hnone ⟨v, hv, u, hu, j, hV, huv⟩)
        · have huv : v = insert j u := by
            rw [← erase_eq_of_notMem hU, heq, insert_erase hV]
          exact False.elim (hnone ⟨u, hu, v, hv, j, hU, huv⟩)
        · simpa only [erase_eq_of_notMem hU, erase_eq_of_notMem hV] using heq
      exact (not_le_of_gt (hbase.symm ▸ hS)) (card_le_card_of_injOn _ hmaps hinj)
    obtain ⟨u, hu, v, hv, huv⟩ := hedge
    apply le_min
    · exact le_sup_of_le hv (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huv⟩⟩)
    · exact le_sup_of_le hu (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, huv⟩⟩)
  refine ⟨lower, ?_⟩

  let adjust (u : Finset (Fin n)) := if u.card % 2 = n % 2 then insert j u else u
  have hno (u : Finset (Fin n)) (hu : u ∈ base) : j ∉ u := by
    exact (subset_erase.mp (mem_powerset.mp hu)).2
  have herase (u : Finset (Fin n)) (hu : u ∈ base) : (adjust u).erase j = u := by
    by_cases hp : u.card % 2 = n % 2
    · simp only [adjust, if_pos hp, erase_insert (hno u hu)]
    · simp only [adjust, if_neg hp, erase_eq_of_notMem (hno u hu)]
  let other := base.image adjust
  have hcard : other.card = 2 ^ (n - 1) := by
    refine (card_image_of_injOn ?_).trans hbase
    intro u hu v hv h
    simpa only [herase u hu, herase v hv] using congrArg (fun s => s.erase j) h
  have hparity (s : Finset (Fin n)) (hs : s ∈ other) : s.card % 2 ≠ n % 2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    by_cases hp : u.card % 2 = n % 2
    · simp only [adjust, if_pos hp, card_insert_of_notMem (hno u hu)]
      omega
    · simpa only [adjust, if_neg hp] using hp
  have hcother : cube ∉ other := by
    intro hc
    exact hparity cube hc (by simp [cube])
  let S := insert cube other
  have hS : S.card = 2 ^ (n - 1) + 1 := by
    change (insert cube other).card = _
    rw [card_insert_of_notMem hcother, hcard]
  refine ⟨S, hS, le_antisymm ?_ (lower S (hS.symm ▸ Nat.lt_succ_self _))⟩
  refine (min_le_right _ _).trans ?_
  change S.sup (outDeg S) ≤ 1
  apply Finset.sup_le_iff.mpr
  intro v hv
  have hedges (w : Finset (Fin n)) (hw : w ∈ S) (edge : dirEdge v w) : w = cube := by
    obtain ⟨i, hi, rfl⟩ := edge
    have hv' : v ∈ other :=
      (mem_insert.mp hv).resolve_left (fun h => hi (h.symm ▸ mem_univ i))
    by_contra hNE
    have hw' : insert i v ∈ other := (mem_insert.mp hw).resolve_left hNE
    have hpv := hparity v hv'
    have hpw := hparity (insert i v) hw'
    rw [card_insert_of_notMem hi] at hpw
    omega
  unfold outDeg
  apply card_le_one.mpr
  intro u hu w hw
  exact (hedges u (mem_filter.mp hu).1 (mem_filter.mp hu).2).trans
    (hedges w (mem_filter.mp hw).1 (mem_filter.mp hw).2).symm
