import OMAStatements.S_arxiv_2203_15079

open Finset OMA.S_arxiv_2203_15079

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  classical
  intro V _ _ G hG D hD
  let r : V := Classical.choice hG.nonempty
  let e (v : V) := vertexDivisor v
  let term (a : V × V) := e a.1-e a.2
  let H : AddSubgroup (V → ℤ) :=
    { carrier := {D | ∃ l : List (V × V), (∀ a ∈ l, G.Adj a.1 a.2) ∧ (l.map term).sum = D}
      zero_mem' := ⟨[],by simp,by simp⟩
      add_mem' := by
        rintro a b ⟨l,hl,he⟩ ⟨m,hm,hf⟩
        refine ⟨l++m,fun x hx => (List.mem_append.mp hx).elim (hl x) (hm x),?_⟩
        rw [List.map_append,List.sum_append,he,hf]
      neg_mem' := by
        rintro a ⟨l,hl,he⟩
        refine ⟨l.map Prod.swap,?_,?_⟩
        · rintro _ hx
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
          exact (hl _ hq).symm
        · rw [← he,List.map_map]
          clear he hl a
          induction l with
          | nil => simp
          | cons q l ih =>
            simp only [List.map_cons,List.sum_cons] at ih ⊢
            rw [ih]
            dsimp [term]
            abel }
  have hstep {a b : V} (h : G.Adj a b) : e a-e b ∈ H :=
    ⟨[(a,b)],fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h,by simp [term]⟩
  have hpath {a b : V} (w : G.Walk a b) : e a-e b ∈ H := by
    induction w with
    | nil => simpa using H.zero_mem
    | @cons a b c hab w ih =>
      rw [show e a-e c = (e a-e b)+(e b-e c) by abel]
      exact H.add_mem (hstep hab) ih
  have hmem (v : V) : e v-e r ∈ H := hpath ((hG v r).some)
  have hEq : (∑ v, D v • (e v-e r)) = D := by
    simp only [smul_sub,Finset.sum_sub_distrib,← sum_smul,hD,zero_smul,sub_zero]
    ext v
    simp [e,vertexDivisor,Pi.single_apply,Pi.smul_apply,mul_ite,zsmul_eq_mul]
  have hsum : (∑ v, D v • (e v-e r)) ∈ H := H.sum_mem (fun v _ => H.zsmul_mem (hmem v) _)
  rwa [hEq] at hsum
