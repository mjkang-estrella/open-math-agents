import OMAStatements.S_arxiv_2611_19322

open OMA.S_arxiv_2611_19322 Matrix Finset Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19322.main := by
  classical
  intro p d Y hy
  have sym (i j) : Y j i = Y i j := congrFun (congrFun hy i) j
  let r (E : Finset (Sym2 (Fin p))) := frob (Y-proj Y E)
  let F (E : Finset (Sym2 (Fin p))) (i j : Fin p) := if i<j ∧ s(i,j) ∉ E then Y i j^2 else 0
  have norm (E) : (r E)^2 = ∑ i, ∑ j, (Y i j - proj Y E i j)^2 := by
    unfold r frob
    exact Real.sq_sqrt (by positivity)
  have inE (E) : proj Y E ∈ Omega E := by
    constructor
    · ext i j
      by_cases h : i=j
      · subst j; rfl
      simp [proj,Matrix.transpose_apply,h,Ne.symm h,show s(j,i)=s(i,j) from Sym2.eq_swap,sym i j]
    · intro i j h h'; simp [proj,h,h']
  have minE (E) (Z) (hz : Z ∈ Omega E) : r E ≤ frob (Y-Z) := by
    apply Real.sqrt_le_sqrt
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases h : i=j ∨ s(i,j) ∈ E
    · simp [proj,Matrix.sub_apply,h,sq_nonneg]
    · push_neg at h
      simp [proj,Matrix.sub_apply,h.1,h.2,hz.2 i j h.1 h.2]
  have distE (E) : dF Y (Omega E) = r E :=
    (show IsLeast ((fun Z => frob (Y-Z)) '' Omega E) (r E) from
      ⟨⟨proj Y E,inE E,rfl⟩,fun _ ⟨Z,hZ,eq⟩ => eq ▸ minE E Z hZ⟩).csInf_eq
  have split (E) : (r E)^2 = 2*∑ i, ∑ j, F E i j := by
    rw [norm]
    have entries (i j) : (Y i j-proj Y E i j)^2 = F E i j + F E j i := by
      rcases lt_trichotomy i j with h|h|h
      · by_cases he : s(i,j) ∈ E <;> simp [F,proj,h.ne,h,h.not_gt,he,show s(j,i)=s(i,j) from Sym2.eq_swap]
      · subst j; simp [F,proj]
      · by_cases he : s(i,j) ∈ E <;> simp [F,proj,h.ne.symm,h,h.not_gt,he,show s(j,i)=s(i,j) from Sym2.eq_swap,sym i j]
    simp_rw [entries,sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => F E j i)]; ring
  have weight (E) : wt Y E + (r E)^2 = W Y := by
    rw [split]
    unfold wt W
    simp_rw [mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hij : i<j <;> by_cases he : s(i,j)∈E <;> simp [F,hij,he]
  refine ⟨fun E => ⟨inE E,(distE E).symm,by rw [distE]; exact split E⟩,?_⟩
  have ne : (B p d).Nonempty := ⟨∅,by simp [B]⟩
  obtain ⟨E,he,hm⟩ := Set.exists_min_image (B p d) r (Set.toFinite _) ne
  have de : dF Y (Sd p d) = r E := by
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨proj Y E,Set.mem_iUnion.mpr ⟨E,Set.mem_iUnion.mpr ⟨he,inE _⟩⟩,rfl⟩
    · rintro _ ⟨Z,hZ,rfl⟩
      obtain ⟨F,hF⟩ := Set.mem_iUnion.mp hZ
      obtain ⟨hb,hz⟩ := Set.mem_iUnion.mp hF
      exact (hm F hb).trans (minE F Z hz)
  rw [de]
  constructor
  · exact ⟨E,he,by linarith [weight E]⟩
  · rintro _ ⟨G,hG,rfl⟩
    have nr : 0 ≤ r E := Real.sqrt_nonneg _
    have ng := hm G hG
    nlinarith [weight G,mul_nonneg (sub_nonneg.mpr ng) (add_nonneg (nr.trans ng) nr)]
