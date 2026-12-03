import OMAStatements.S_mo_455928

open OMA.S_mo_455928 Finset

namespace OMA.X_mo_455928

theorem sum_fibers {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (s : Finset (α × β)) :
    (∑ i : α, ((univ : Finset β).filter (fun j => (i,j) ∈ s)).card) = s.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  refine card_bij (fun j _ => (i,j)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
  · intro x _ y _ h
    exact congrArg Prod.snd h
  · rintro ⟨x,y⟩ hz
    obtain ⟨hm,hx⟩ := mem_filter.mp hz
    change x = i at hx
    subst x
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

theorem count_active {α : Type} [Fintype α] (d : α → ℕ) (r : ℕ) (hr : 0 < r)
    (h : ∀ i, d i = 0 ∨ d i = r) :
    (∑ i, d i) = (univ.filter (fun i => 0 < d i)).card * r := by
  have he (i : α) : d i = if 0 < d i then r else 0 := by
    rcases h i with hi|hi <;> simp [hi,hr]
  rw [sum_congr rfl (fun i _ => he i), ← sum_filter]
  simp

end OMA.X_mo_455928

open OMA.X_mo_455928

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨by simp [pow_two, mul_assoc, mul_left_comm, mul_comm],?_⟩
  intro s hl hr'
  have eL : ∑ i, leftDeg s i = s.card := sum_fibers s
  have eR : ∑ j, rightDeg s j = s.card := by
    let e := (Equiv.prodComm (Fin m) (Fin (k*m))).toEmbedding
    have h := sum_fibers (s.map e)
    simpa [rightDeg,e] using h
  rw [count_active _ _ hr hl] at eL
  rw [count_active _ _ hr hr'] at eR
  have he := Nat.eq_of_mul_eq_mul_right hr (eL.trans eR.symm)
  rw [← he]
  have hcard : (univ.filter (fun i => 0 < leftDeg s i)).card ≤ m := by
    simpa using card_filter_le (s := (univ : Finset (Fin m))) (p := fun i => 0 < leftDeg s i)
  omega
