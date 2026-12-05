import OMAStatements.S_mo_480418

open OMA.S_mo_480418

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_mo_480418.main := by
  constructor
  · have h : ∀ n : Fin 6, (Tset n.val).card = (Dset n.val).card := by decide +kernel
    exact fun n hn => h ⟨n, by omega⟩
  · intro n
    have hm {f : Fin n → Fin n} :
        f ∈ Dset n ↔ (∀ i, i ≤ f i) ∧ Monotone f := by
      simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hf, hm⟩
        refine ⟨hf, ?_⟩
        intro i j hij
        by_cases h : j ≤ f i
        · exact hm i j hij h
        · exact (le_of_lt (lt_of_not_ge h)).trans (hf j)
      · rintro ⟨hf,hmono⟩
        exact ⟨hf, fun i j hij _ => hmono hij⟩
    let d : DistribLattice {f : Fin n → Fin n // f ∈ Dset n} :=
      Subtype.distribLattice
        (fun {_ _} hf hg => hm.mpr ⟨fun i => (hm.mp hf).1 i |>.trans le_sup_left,
          (hm.mp hf).2.sup (hm.mp hg).2⟩)
        (fun {_ _} hf hg => hm.mpr ⟨fun i => le_inf ((hm.mp hf).1 i) ((hm.mp hg).1 i),
          (hm.mp hf).2.inf (hm.mp hg).2⟩)
    exact ⟨d, fun _ _ => Iff.rfl⟩
