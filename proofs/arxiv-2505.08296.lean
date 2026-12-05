import OMAStatements.S_arxiv_2505_08296

open OMA.S_arxiv_2505_08296 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08296.main := by
  classical
  intro P A h ⟨lo,hi,hlo,hhi,elo,ehi,hbounds⟩
  have parity (p : ℤ × ℤ) : Even (p.1+p.2) → Even (weight p) := by
    rintro ⟨k,hk⟩
    exact ⟨k-p.2,by unfold weight; omega⟩
  have extreme (p : ℤ × ℤ) (hp : P p = 1) (he : Even (weight p))
      (hu : ∀ q ∈ P.support, weight q = weight p → q = p) :
      (A (weight p / 2)).natAbs = 1 := by
    have e : P.support.filter (fun q => weight q = weight p) = {p} := by
      ext q
      simp only [mem_filter,mem_singleton]
      constructor
      · exact fun ⟨hq,hq'⟩ => hu q hq hq'
      · rintro rfl
        simp [Finsupp.mem_support_iff,hp]
    have hp' := h (weight p)
    simp only [he,if_true,specializeCoeff,e,sum_singleton,hp,one_mul] at hp'
    rw [← hp']
    split <;> decide
  refine ⟨weight lo/2,weight hi/2,extreme lo hlo (parity _ elo) ?_,
    extreme hi hhi (parity _ ehi) ?_,?_⟩
  · intro q hq he
    by_contra hn
    exact (hbounds q hq).1 hn |>.ne he.symm
  · intro q hq he
    by_contra hn
    exact (hbounds q hq).2 hn |>.ne he
  · intro j hj
    have e := h (2*j)
    have he : Even (2*j) := ⟨j,by omega⟩
    rw [if_pos he,show 2*j/2=j by omega] at e
    have hne : specializeCoeff P (2*j) ≠ 0 := e.symm ▸ Finsupp.mem_support_iff.mp hj
    have hF : (P.support.filter (fun p => weight p = 2*j)).Nonempty := by
      by_contra hn
      exact hne (by simp [specializeCoeff,Finset.not_nonempty_iff_eq_empty.mp hn])
    obtain ⟨q,hq⟩ := hF
    obtain ⟨hqs,hqw⟩ := mem_filter.mp hq
    constructor
    · by_cases k : q = lo
      · subst q; omega
      · have := (hbounds q hqs).1 k
        omega
    · by_cases k : q = hi
      · subst q; omega
      · have := (hbounds q hqs).2 k
        omega
