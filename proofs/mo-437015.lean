import OMAStatements.S_mo_437015

namespace OMA.P_mo_437015
open OMA.S_mo_437015 Set

private lemma generators {d s} (e : Fin s → Character d)
    (P : AddSubmonoid (Character d)) (hP : P = AddSubmonoid.closure (range e))
    (w : Weight d) (hw : w ∈ cone P) (a : Character d) :
    a ∈ centre P w ↔ ∃ i, 0 < w (e i) ∧ ∃ p ∈ P, a = e i+p := by
  have he (i : Fin s) : e i ∈ P := hP ▸ AddSubmonoid.subset_closure (mem_range_self i)
  constructor
  · rintro ⟨ha,hpos⟩
    rw [hP] at ha
    induction ha using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact ⟨i,hpos,0,P.zero_mem,(add_zero _).symm⟩
    | zero => simp at hpos
    | add x y hx hy ihx ihy =>
      rw [map_add] at hpos
      by_cases h : 0 < w x
      · obtain ⟨i,hi,p,hp,rfl⟩ := ihx h
        exact ⟨i,hi,p+y,P.add_mem hp (hP ▸ hy),add_assoc _ _ _⟩
      · obtain ⟨i,hi,p,hp,rfl⟩ := ihy (by linarith)
        exact ⟨i,hi,x+p,P.add_mem (hP ▸ hx) hp,by abel⟩
  · rintro ⟨i,hi,p,hp,rfl⟩
    exact ⟨P.add_mem (he i) hp, by rw [map_add]; exact add_pos_of_pos_of_nonneg hi (hw _ hp)⟩

private lemma regions {d s} (e : Fin s → Character d) (P : AddSubmonoid (Character d))
    (hP : P = AddSubmonoid.closure (range e)) (w : Weight d) (hw : w ∈ cone P)
    (i : Fin s) (hi : 0 < w (e i)) :
    chartCone P w (e i) = {v ∈ cone P | ∀ j, 0 < w (e j) → v (e i) ≤ v (e j)} := by
  classical
  have he (j : Fin s) : e j ∈ P := hP ▸ AddSubmonoid.subset_closure (mem_range_self j)
  ext v
  constructor
  · intro hv
    constructor
    · intro a ha
      apply hv a
      use 0
      simp only [zero_smul,add_zero,Nat.cast_zero]
      exact AddSubmonoid.subset_closure (Or.inl ⟨a,ha,rfl⟩)
    · intro j hj
      have hmem : e j - e i ∈ chart P w (e i) := by
        use 1
        simp only [one_smul,sub_add_cancel,Nat.cast_one]
        exact AddSubmonoid.subset_closure (Or.inr ⟨e j,⟨he j,hj⟩,rfl⟩)
      simpa [map_sub] using hv _ hmem
  · rintro ⟨hcone,hmin⟩ m ⟨n,hn⟩
    let F (p : Character d × ℤ) := v p.1 - (p.2 : ℝ) * v (e i)
    have hF {p : Character d × ℤ} (hp : p ∈ rees P w) : 0 ≤ F p := by
      induction hp using AddSubmonoid.closure_induction with
      | mem q hq =>
        rcases hq with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
        · simpa [F] using hcone a ha
        · obtain ⟨j,hj,b,hb,rfl⟩ := (generators e P hP w hw a).mp ha
          simp [F]
          linarith [hmin j hj, hcone b hb]
      | zero => simp [F]
      | add p q hp hq ihp ihq =>
        simp [F] at ihp ihq ⊢
        linarith only [ihp,ihq]
    have hn' := hF hn
    change 0 ≤ v (m+n • e i) - (n : ℝ) * v (e i) at hn'
    rw [map_add,map_nsmul,nsmul_eq_mul] at hn'
    linarith

end OMA.P_mo_437015

open OMA.S_mo_437015 OMA.P_mo_437015 Set in
theorem OMA.solution : type_of% @OMA.S_mo_437015.main := by
  classical
  intro d s e P hP _ w hw hne
  have hr := regions e P hP w hw
  refine ⟨generators e P hP w hw,hr,?_,?_⟩
  · ext v
    simp only [mem_iUnion]
    constructor
    · intro hv
      let J := Finset.univ.filter (fun i => 0 < w (e i))
      obtain ⟨j,hj⟩ := hne
      obtain ⟨i,hi,hm⟩ := J.exists_min_image (fun z => v (e z))
        ⟨j,by simpa [J] using hj⟩
      have hwi : 0 < w (e i) := (Finset.mem_filter.mp hi).2
      exact ⟨i,hwi,hr i hwi ▸ ⟨hv,fun z hz => hm z (by simpa [J] using hz)⟩⟩
    · rintro ⟨i,hi,hv⟩
      rw [hr i hi] at hv
      exact hv.1
  · intro i j hi hj
    rw [hr i hi,hr j hj]
    ext v
    change ((_ ∧ _) ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ v (e j - e i) = 0)
    rw [map_sub,sub_eq_zero]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁,le_antisymm (h₂.2 i hi) (h₁.2 j hj)⟩
    · rintro ⟨h,hji⟩
      exact ⟨h,h.1,fun z hz => hji ▸ h.2 z hz⟩
