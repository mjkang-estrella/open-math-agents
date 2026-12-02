import OMAStatements.S_mo_262258

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_262258

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  classical
  intro Ω _ μ _ n x hx
  constructor
  · intro k _ h
    exact variance_fun_sum h
  · intro hL hI
    let P := Fin n × Fin n
    let S := (univ : Finset P).filter (fun p => p.1 ≤ p.2)
    let T := (univ : Finset P).filter (fun p => p.1 < p.2)
    let W (p : P) : ℝ := if p.1 = p.2 then 1 else 2
    let f (p : P) (ω : Ω) := W p * square x p ω
    have hsymm (p : P) (ω : Ω) : square x p.swap ω = square x p ω := by
      change Complex.normSq (x p.2 p.1 ω) = Complex.normSq (x p.1 p.2 ω)
      rw [hx, Complex.star_def, Complex.normSq_conj]
    have hsum (ω : Ω) :
        (∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
          ∑ p ∈ S, f p ω := by
      have hval (i j : Fin n) : (x i j ω * x j i ω).re = square x (i,j) ω := by
        rw [hx i j ω, Complex.star_def, Complex.mul_conj]
        rfl
      simp only [hval]
      rw [← Fintype.sum_prod_type (fun p : P => square x p ω)]
      rw [← sum_filter_add_sum_filter_not (univ : Finset P) (fun p => p.1 ≤ p.2)]
      have hflip : (∑ p ∈ (univ : Finset P).filter (fun p => ¬ p.1 ≤ p.2), square x p ω) =
          ∑ p ∈ T, square x p ω := by
        apply sum_nbij' Prod.swap Prod.swap
        · intro p hp
          simpa [T, not_le] using hp
        · intro p hp
          simpa [not_le] using (mem_filter.mp hp).2
        · exact fun _ _ => rfl
        · exact fun _ _ => rfl
        · exact fun p _ => (hsymm p ω).symm
      rw [hflip]
      change (∑ p ∈ S, square x p ω) + (∑ p ∈ T, square x p ω) = _
      have hST : S.filter (fun p => p.1 < p.2) = T := by
        ext p
        simp only [S,T,mem_filter,mem_univ,true_and]
        exact ⟨And.right, fun h => ⟨h.le,h⟩⟩
      rw [← hST, sum_filter (s := S), ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      have hp' := (mem_filter.mp hp).2
      by_cases he : p.1 = p.2
      · simp [f,W,he]
      · have ht : p.1 < p.2 := lt_of_le_of_ne hp' he
        simp [f,W,he,ht,two_mul]
    simp_rw [hsum]
    have hf (p : P) (_ : p ∈ S) : MemLp (f p) 2 μ := (hL p).const_mul _
    have hi : Set.Pairwise (↑S : Set P) (fun p q => IndepFun (f p) (f q) μ) := by
      intro p hp q hq hpq
      have h := hI p q (mem_filter.mp hp).2 (mem_filter.mp hq).2 hpq
      exact h.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    have hv := IndepFun.variance_sum hf hi
    have he : (fun ω => ∑ p ∈ S, f p ω) = ∑ p ∈ S, f p := by
      funext ω
      rw [Finset.sum_apply]
    rw [he,hv]
    apply sum_congr rfl
    intro p _
    change variance (fun ω => W p * square x p ω) μ = _
    rw [variance_const_mul]
    by_cases he : p.1 = p.2 <;> norm_num [W,he]
