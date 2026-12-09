import OMAStatements.S_mo_381990

namespace OMA.S_mo_381990

private theorem adj_symm {a b : Vertex} (h : Adj a b) : Adj b a :=
  h.symm

private theorem inner_on_spine :
    ∀ a b c : Vertex, Adj a b → Adj b c → a ≠ c → b.val < 8 := by
  decide

private theorem spine_ancestor :
    ∀ a b : Vertex, b.val < 8 → a.val < b.val → Anc a b := by
  change ∀ a b : Vertex, b.val < 8 → a.val < b.val → b ≠ 0 ∧ a.val ≤ (parent b).val
  decide

private theorem degree_bound (v : Vertex) :
    (Finset.univ.filter (Adj v)).card ≤ 3 := by
  revert v
  decide

private theorem first_steps (p : Path) (hp : Admissible p) :
    ∃ (i j : Fin p.length) (a b c : Vertex),
      i.succ.val = 1 ∧ 1 < p.length ∧
      p.vertex i.succ = b ∧ Adj b a ∧ Adj b c ∧ a ≠ c ∧
      edge p i = max b a ∧ edge p j = max b c := by
  have hlen : 1 < p.length := by
    obtain ⟨i, j, hij, -⟩ := hp
    by_contra! hshort
    apply hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  let i : Fin p.length := ⟨0, by omega⟩
  let j : Fin p.length := ⟨1, hlen⟩
  have hib : i.succ = j.castSucc := Fin.ext rfl
  have hne : p.vertex i.castSucc ≠ p.vertex j.succ := by
    intro heq
    have hn := congrArg Fin.val (p.injective heq)
    change 0 = 2 at hn
    omega
  refine ⟨i, j, p.vertex i.castSucc, p.vertex i.succ, p.vertex j.succ,
    rfl, hlen, rfl, adj_symm (p.adjacent i), ?_, hne, max_comm _ _, ?_⟩
  · rw [hib]
    exact p.adjacent j
  · simp only [edge, hib]

private theorem incompatible (p q : Path) (hp : Admissible p) (hq : Admissible q) :
    ¬ Compatible p q := by
  rintro ⟨hedge, hpq, hqp⟩
  obtain ⟨i, j, a, b, c, hi, hplen, hb, hab, hbc, hac, hpi, hpj⟩ := first_steps p hp
  obtain ⟨u, v, d, e, f, hu, hqlen, he, hde, hef, hdf, hqu, hqv⟩ := first_steps q hq
  have hbsp := inner_on_spine a b c (adj_symm hab) hbc hac
  have hesp := inner_on_spine d e f (adj_symm hde) hef hdf
  rcases lt_trichotomy b.val e.val with hlt | heq | hgt
  · apply hpq
    refine ⟨i.succ, u.succ, by omega, by omega, ?_⟩
    rw [hb, he]
    exact spine_ancestor b e hesp hlt
  · have hsame : b = e := Fin.ext heq
    rw [← hsame] at hde hef hqu hqv
    have had : a ≠ d := by
      intro h
      exact hedge i u (by rw [hpi, hqu, h])
    have haf : a ≠ f := by
      intro h
      exact hedge i v (by rw [hpi, hqv, h])
    have hcd : c ≠ d := by
      intro h
      exact hedge j u (by rw [hpj, hqu, h])
    have hcf : c ≠ f := by
      intro h
      exact hedge j v (by rw [hpj, hqv, h])
    have hsub : ({a, c, d, f} : Finset Vertex) ⊆ Finset.univ.filter (Adj b) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl | rfl
      · exact hab
      · exact hbc
      · exact hde
      · exact hef
    have hcard : ({a, c, d, f} : Finset Vertex).card = 4 := by
      simp [Finset.card_insert_of_notMem, hac, had, haf, hcd, hcf, hdf]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    have hdeg := degree_bound b
    omega
  · apply hqp
    refine ⟨u.succ, i.succ, by omega, by omega, ?_⟩
    rw [he, hb]
    exact spine_ancestor e b hbsp hgt

private theorem family_bound (F : Finset Path) (h : Family F) : F.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra hne
  exact incompatible p q (h.1 p hp) (h.1 q hq) (h.2 p hp q hq hne)

private def examplePath : Path where
  length := 2
  vertex := ![0, 1, 8]
  injective := by
    change ∀ a b : Fin 3, ![(0 : Vertex), 1, 8] a = ![0, 1, 8] b → a = b
    decide
  adjacent := by decide

private theorem example_family : ∃ F : Finset Path, Family F ∧ F.card = 1 := by
  refine ⟨{examplePath}, ⟨?_, ?_⟩, by simp⟩
  · intro p hp
    rw [Finset.mem_singleton.mp hp]
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
    decide
  · intro p hp q hq hne
    exact (hne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim

private theorem leaves :
    ∀ v : Vertex, IsLeaf v ↔ 8 ≤ v.val := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem zero_coordinates :
    ∀ (v : Vertex) (i : Letter), 8 ≤ v.val → leafSum v i = 0 := by
  decide +kernel

private theorem leaf_span_zero : leafSpan = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro w ⟨v, hv, rfl⟩
  change leafSum v ∈ (⊥ : Submodule ℚ (Letter → ℚ))
  simp only [Submodule.mem_bot]
  funext i
  exact zero_coordinates v i ((leaves v).mp hv)

end OMA.S_mo_381990

open OMA.S_mo_381990 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_381990.main := by
  refine ⟨by decide, by decide, family_bound, example_family, ?_⟩
  rw [leaf_span_zero]
  norm_num
