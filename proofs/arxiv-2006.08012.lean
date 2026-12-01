import OMAStatements.S_arxiv_2006_08012

open OMA.S_arxiv_2006_08012

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  classical
  intro n k
  cases n with
  | zero =>
    intro μ P hP
    have hsub : Subsingleton (Fin k → Fin 0) :=
      ⟨fun f g => funext fun j => Fin.elim0 (f j)⟩
    have h := (Finset.card_le_univ (Finset.univ.filter fun j => P j ≠ 0)).trans
      (Fintype.card_le_one_iff_subsingleton.mpr hsub)
    simpa using h
  | succ n =>
    intro μ P hP
    let T := Fin k → Fin (n+1)
    let S : Finset T := Finset.univ.filter (fun j => P j ≠ 0)
    change S.card ≤ (n+1)*k-k+1
    rw [Nat.succ_mul, Nat.add_sub_cancel, Nat.mul_comm n k]
    by_contra! hcard
    let extf (v : S → ℝ) (j : T) : ℝ := if h : j ∈ S then v ⟨j,h⟩ else 0
    have exadd (f g : S → ℝ) (j : T) :
        extf (f+g) j = extf f j + extf g j := by
      by_cases h : j ∈ S <;> simp [extf,h]
    have exsmul (c : ℝ) (f : S → ℝ) (j : T) :
        extf (c • f) j = c * extf f j := by
      by_cases h : j ∈ S <;> simp [extf,h,smul_eq_mul]
    let L : (S → ℝ) →ₗ[ℝ] (Option (Fin k × Fin n) → ℝ) :=
      { toFun := fun v o => match o with
          | none => ∑ j : T, extf v j
          | some (i,l) => marginal (extf v) i l.castSucc
        map_add' := by
          intro f g
          funext o
          cases o <;> simp [marginal, exadd, Finset.sum_add_distrib]
        map_smul' := by
          intro c f
          funext o
          cases o <;> simp [marginal, exsmul, Finset.mul_sum, smul_eq_mul] }
    have hker : LinearMap.ker L ≠ ⊥ := by
      intro h
      have hx := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
        Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at hx
      omega
    obtain ⟨v,hv,hv₀⟩ : ∃ v ∈ LinearMap.ker L, v ≠ 0 := by
      by_contra! h
      exact hker (le_antisymm (fun v hv => (by simpa only [Submodule.mem_bot] using h v hv)) bot_le)
    let D := extf v
    obtain ⟨j,hj⟩ : ∃ j : S, v j ≠ 0 := by
      by_contra! h
      exact hv₀ (funext h)
    have hL := LinearMap.mem_ker.mp hv
    have ht : (∑ j : T, D j) = 0 := congrFun hL none
    have hm (i : Fin k) (l : Fin n) : marginal D i l.castSucc = 0 :=
      congrFun hL (some (i,l))
    have hmarg (i : Fin k) (l : Fin (n+1)) : marginal D i l = 0 := by
      have htotal : (∑ l : Fin (n+1), marginal D i l) = 0 := by
        simp_rw [marginal, Finset.sum_filter]
        rw [Finset.sum_comm]
        simpa using ht
      have hlast : marginal D i (Fin.last n) = 0 := by
        rw [Fin.sum_univ_castSucc] at htotal
        simpa [hm] using htotal
      exact Fin.lastCases hlast (hm i) l
    have hPpos (j : S) : 0 < P j :=
      lt_of_le_of_ne (hP.1.1 j) (Finset.mem_filter.mp j.property).2.symm
    let B (j : S) := P j/(1+|D j|)
    let ε := Finset.univ.inf' ⟨j,Finset.mem_univ j⟩ B
    have hε : 0 < ε := by
      obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset S))
        ⟨j,Finset.mem_univ j⟩ B
      change 0 < Finset.univ.inf' ⟨j,Finset.mem_univ j⟩ B
      rw [hx]
      exact div_pos (hPpos x) (by positivity)
    have hbound (i : T) : ε * |D i| ≤ P i := by
      by_cases hi : i ∈ S
      · have hle : ε ≤ B ⟨i,hi⟩ := Finset.inf'_le B (Finset.mem_univ ⟨i,hi⟩)
        have h := (le_div_iff₀ (by positivity : 0 < 1+|D i|)).mp hle
        nlinarith only [h,hε]
      · simp [D,extf,hi,hP.1.1 i]
    have hfeas (c : ℝ) (hc : |c| ≤ ε) : P + c • D ∈ transportPolytope μ := by
      constructor
      · intro i
        have hle : |c * D i| ≤ P i := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (hbound i)
        change 0 ≤ P i + c * D i
        linarith [(abs_le.mp hle).1]
      · intro i l
        change (∑ j ∈ Finset.univ.filter (fun j : T => j i = l), (P j+c*D j)) = μ i l
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        change marginal P i l + c * marginal D i l = μ i l
        rw [hmarg, mul_zero, add_zero, hP.1.2 i l]
    have hseg : P ∈ openSegment ℝ (P + ε • D) (P + (-ε) • D) := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      funext i
      change (1/2:ℝ)*(P i+ε*D i) + (1/2:ℝ)*(P i+(-ε)*D i) = P i
      ring
    have he := hP.2 (hfeas ε (by rw [abs_of_pos hε])) (hfeas (-ε) (by rw [abs_neg,abs_of_pos hε])) hseg
    have hz := congrFun he (j : T)
    change P j + ε * D j = P j at hz
    have hmul : ε * D j = 0 := by linarith
    exact hj (by simpa [D,extf,j.property] using (mul_eq_zero.mp hmul).resolve_left hε.ne')
