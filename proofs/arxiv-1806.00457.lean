import OMAStatements.S_arxiv_1806_00457

open Finset OMA.S_arxiv_1806_00457

namespace OMA.X_arxiv_1806_00457

private theorem row_rename {c n i : ℕ} (k : Fin c)
    (f : Fin n ↪o Fin (n+1)) (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val)
    (u : Exponents c n) :
    rowWeight i k (rename f u) ≤ rowWeight i k u := by
  unfold rowWeight rename
  apply Finset.sup_le
  intro e he
  rw [Finsupp.support_embDomain, mem_map] at he
  obtain ⟨a,ha,rfl⟩ := he
  rw [Finsupp.embDomain_apply_self]
  change (if a.1 = k ∧ i ≤ (f a.2).val then u a else 0) ≤ _
  by_cases h : a.1 = k ∧ i ≤ (f a.2).val
  · rw [if_pos h]
    have h' : i ≤ a.2.val := by
      by_contra! hlt
      exact (not_le_of_gt hlt) ((hf _ hlt) ▸ h.2)
    have hb := Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then u e else 0) ha
    simpa only [h.1,h',and_self,if_true] using hb
  · rw [if_neg h]
    exact Nat.zero_le _

private theorem weight_rename {c n i : ℕ}
    (f : Fin n ↪o Fin (n+1)) (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val)
    (u : Exponents c n) : weight i (rename f u) ≤ weight i u := by
  unfold weight
  apply Finset.sup_le
  intro k hk
  exact (row_rename k f hf u).trans (Finset.le_sup (f := fun k => rowWeight i k u) hk)

private theorem rename_positive {c n i : ℕ}
    (f : Fin n ↪o Fin (n+1)) (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val)
    {u : Exponents c n} (hu : ∀ e ∈ u.support, i ≤ e.2.val) :
    ∀ e ∈ (rename f u).support, i ≤ e.2.val := by
  intro e he
  rw [rename, Finsupp.support_embDomain, mem_map] at he
  obtain ⟨a,ha,rfl⟩ := he
  have hai := hu a ha
  change i ≤ (f a.2).val
  by_contra! h
  let j : Fin n := ⟨(f a.2).val, by omega⟩
  have hh : f j = f a.2 := Fin.ext (hf j h)
  have hja : j = a.2 := f.injective hh
  have hval := congrArg Fin.val hja
  change (f a.2).val = a.2.val at hval
  omega

end OMA.X_arxiv_1806_00457

open OMA.X_arxiv_1806_00457

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457.main := by
  classical
  intro c n i G H hG hga hha hstep
  have hrep (v : Exponents c (n+1)) (hv : v ∈ H) :
      ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n+1),
        (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ v = rename f u := by
    obtain ⟨u,hu,f,hf,hle⟩ := (hstep v).mp ⟨v,hv,le_rfl⟩
    obtain ⟨w,hw,hwu⟩ := (hstep (rename f u)).mpr ⟨u,hu,f,hf,le_rfl⟩
    have h := hha w hw v hv (hwu.trans hle)
    exact ⟨u,hu,f,hf,le_antisymm (h ▸ hwu) hle⟩
  constructor
  · intro k
    apply Finset.sup_le
    intro v hv
    obtain ⟨u,hu,f,hf,rfl⟩ := hrep v hv
    exact (row_rename k f hf u).trans (Finset.le_sup hu)
  let P := G.filter (fun u => u ≠ 0 ∧ ∀ e ∈ u.support, i ≤ e.2.val)
  let Q := H.filter (fun u => u ≠ 0 ∧ ∀ e ∈ u.support, i ≤ e.2.val)
  change (if h : Q.Nonempty then Q.inf' h (weight i) else H.sup (weight i)) ≤
    (if h : P.Nonempty then P.inf' h (weight i) else G.sup (weight i))
  by_cases hP : P.Nonempty
  · rw [dif_pos hP]
    obtain ⟨u,hu,he⟩ := exists_mem_eq_inf' hP (weight i)
    obtain ⟨huG,hu0,hup⟩ := mem_filter.mp hu
    let f : Fin n ↪o Fin (n+1) := Fin.castLEOrderEmb (Nat.le_succ n)
    have hf (j : Fin n) (_ : j.val < i) : (f j).val = j.val := rfl
    obtain ⟨v,hv,hvu⟩ := (hstep (rename f u)).mpr ⟨u,huG,f,hf,le_rfl⟩
    have hv0 : v ≠ 0 := by
      intro hv0
      obtain ⟨w,hw,g,hg,heq⟩ := hrep v hv
      have hw0 : w = 0 := by
        apply Finsupp.embDomain_injective
          ((Function.Embedding.refl (Fin c)).prodMap g.toEmbedding)
        simpa only [rename, Finsupp.embDomain_zero] using heq.symm.trans hv0
      exact hu0 ((hga w hw u huG (hw0 ▸ bot_le)).symm.trans hw0)
    have hvs : ∀ e ∈ v.support, i ≤ e.2.val := by
      intro e he
      have he' : e ∈ (rename f u).support :=
        Finsupp.support_mono hvu he
      exact rename_positive f hf hup e he'
    have hvQ : v ∈ Q := mem_filter.mpr ⟨hv,hv0,hvs⟩
    rw [dif_pos (show Q.Nonempty from ⟨v,hvQ⟩), he]
    refine (Finset.inf'_le _ hvQ).trans ?_
    have hmono : weight i v ≤ weight i (rename f u) := by
      unfold weight
      apply Finset.sup_le
      intro k hk
      refine le_trans ?_ (Finset.le_sup hk)
      unfold rowWeight
      apply Finset.sup_le
      intro e he'
      by_cases hc : e.1 = k ∧ i ≤ e.2.val
      · rw [if_pos hc]
        have hce := (Finsupp.le_def.mp hvu) e
        have hh := Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then rename f u e else 0)
          (Finsupp.support_mono hvu he')
        rw [if_pos hc] at hh
        exact hce.trans hh
      · rw [if_neg hc]
        exact Nat.zero_le _
    exact hmono.trans (weight_rename f hf u)
  · rw [dif_neg hP]
    have hsup : H.sup (weight i) ≤ G.sup (weight i) := by
      apply Finset.sup_le
      intro v hv
      obtain ⟨u,hu,f,hf,rfl⟩ := hrep v hv
      exact (weight_rename f hf u).trans (Finset.le_sup hu)
    split
    · rename_i hQ
      obtain ⟨v,hv⟩ := hQ
      exact (Finset.inf'_le _ hv).trans ((Finset.le_sup (mem_filter.mp hv).1).trans hsup)
    · exact hsup
