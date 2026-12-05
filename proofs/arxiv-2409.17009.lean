import OMAStatements.S_arxiv_2409_17009

open OMA.S_arxiv_2409_17009 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17009.main := by
  intro I hfin hupper hstable
  classical
  have hz (m : Exponent) : zPower m 0 = m := by simp [zPower]
  have hinj (m : Exponent) : Function.Injective (zPower m) := by
    intro a b h
    have hh := congrFun h (2 : Fin 3)
    simpa [zPower] using hh
  have hnext (m : Exponent) (γ : ℕ) :
      zPower m (γ+1) = mulVar (zPower m γ) 2 := by
    ext i
    by_cases h : i = 2
    · subst i; simp [zPower, mulVar, add_assoc]
    · simp [zPower, mulVar, Pi.single_eq_of_ne h]
  constructor
  · intro m hm
    have hset : {γ : ℕ | zPower m γ ∉ I}.Finite := hfin.preimage (hinj m).injOn
    let s := hset.toFinset
    have hS : s.Nonempty := ⟨0, hset.mem_toFinset.mpr (by simpa only [mem_setOf_eq, hz] using hm)⟩
    exact ⟨s.max' hS, hset.mem_toFinset.mp (Finset.max'_mem _ _),
      fun δ hd => Finset.le_max' _ _ (hset.mem_toFinset.mpr hd)⟩
  · intro m
    constructor
    · rintro ⟨hm, hmul⟩
      refine ⟨m, 0, hm, hz m, hm, ?_⟩
      intro δ hδ
      by_contra! hd
      have hle : mulVar m 2 ≤ zPower m δ := by
        intro i
        by_cases h : i = 2
        · subst i
          simpa [mulVar, zPower] using (Nat.add_le_add_left hd (m 2))
        · simp [mulVar, zPower, Pi.single_eq_of_ne h]
      exact hδ (hupper hle (hmul 2))
    · rintro ⟨m',γ,_,he,hm,hmax⟩
      refine ⟨hm, fun i => ?_⟩
      have h2 : mulVar m 2 ∈ I := by
        rw [← he, ← hnext]
        by_contra h
        have hf := hmax (γ+1) h
        omega
      by_cases hi : i = 2
      · simpa [hi] using h2
      · have hlt : i < (2 : Fin 3) := by fin_cases i <;> first | decide | contradiction
        exact hstable m i 2 hlt h2
