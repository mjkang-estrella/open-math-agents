import OMAStatements.S_arxiv_1907_09338
import Mathlib

-- Problem: A Cantor-Bernstein-type theorem for spanning trees in infinite graphs
-- Credit: @mjkang-estrella

open Set

namespace OMA.S_arxiv_1907_09338

universe u v w

variable {V : Type u} {E : Type v} {I : Type w}
variable {src dst : E → V} {S T : Set E} {a b c : V}

theorem Reaches.refl (a : V) : Reaches src dst S a a :=
  Relation.EqvGen.refl a

theorem Reaches.symm (h : Reaches src dst S a b) : Reaches src dst S b a :=
  Relation.EqvGen.symm _ _ h

theorem Reaches.trans (h₁ : Reaches src dst S a b) (h₂ : Reaches src dst S b c) :
    Reaches src dst S a c :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

theorem Reaches.edge {e : E} (he : e ∈ S) : Reaches src dst S (src e) (dst e) :=
  Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩

theorem Reaches.replace (h : Reaches src dst S a b)
    (hST : ∀ e ∈ S, Reaches src dst T (src e) (dst e)) : Reaches src dst T a b := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact hST e he
  | refl x => exact Reaches.refl x
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Reaches.mono (h : Reaches src dst S a b) (hST : S ⊆ T) : Reaches src dst T a b :=
  h.replace fun _ he => Reaches.edge (hST he)

theorem Reaches.finite (h : Reaches src dst S a b) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ Reaches src dst (F : Set E) a b := by
  classical
  induction h with
  | rel _ _ h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact ⟨{e}, by simpa, Reaches.edge (Finset.mem_singleton_self e)⟩
  | refl x => exact ⟨∅, by simp, Reaches.refl x⟩
  | symm _ _ _ ih =>
    obtain ⟨F, hF, hr⟩ := ih
    exact ⟨F, hF, hr.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨F, hF, hrF⟩ := ih₁
    obtain ⟨G, hG, hrG⟩ := ih₂
    refine ⟨F ∪ G, ?_, (hrF.mono ?_).trans (hrG.mono ?_)⟩
    · simpa using union_subset hF hG
    · exact fun _ hx => Finset.mem_union_left _ hx
    · exact fun _ hx => Finset.mem_union_right _ hx

theorem Acyclic.mono (h : Acyclic src dst T) (hST : S ⊆ T) : Acyclic src dst S :=
  fun _ he hr => h _ (hST he) (hr.mono (sdiff_subset_sdiff_left hST))

-- A walk after inserting an edge either stays within an old component, or
-- connects two old components through that edge.
theorem reaches_insert {e : E} :
    Reaches src dst (insert e S) a b ↔
      Reaches src dst S a b ∨
      (Reaches src dst S a (src e) ∧ Reaches src dst S (dst e) b) ∨
      (Reaches src dst S a (dst e) ∧ Reaches src dst S (src e) b) := by
  constructor
  · intro h
    induction h with
    | rel _ _ h =>
      obtain ⟨f, hf, rfl, rfl⟩ := h
      rcases mem_insert_iff.mp hf with rfl | hf
      · exact Or.inr (Or.inl ⟨Reaches.refl _, Reaches.refl _⟩)
      · exact Or.inl (Reaches.edge hf)
    | refl x => exact Or.inl (Reaches.refl x)
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h₂.symm, h₁.symm⟩)
      · exact Or.inr (Or.inl ⟨h₂.symm, h₁.symm⟩)
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases ih₂ with k | ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
      · exact Or.inl (h.trans k)
      · exact Or.inr (Or.inl ⟨h.trans k₁, k₂⟩)
      · exact Or.inr (Or.inr ⟨h.trans k₁, k₂⟩)
      · exact Or.inr (Or.inl ⟨h₁, h₂.trans k⟩)
      · exact Or.inr (Or.inl ⟨h₁, k₂⟩)
      · exact Or.inl (h₁.trans k₂)
      · exact Or.inr (Or.inr ⟨h₁, h₂.trans k⟩)
      · exact Or.inl (h₁.trans k₂)
      · exact Or.inr (Or.inr ⟨h₁, k₂⟩)
  · have hm {x y : V} (h : Reaches src dst S x y) : Reaches src dst (insert e S) x y :=
      h.mono (subset_insert e S)
    have he : Reaches src dst (insert e S) (src e) (dst e) :=
      Reaches.edge (mem_insert e S)
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hm h
    · exact (hm h₁).trans (he.trans (hm h₂))
    · exact (hm h₁).trans (he.symm.trans (hm h₂))

theorem Acyclic.insert_of_not_reaches (hS : Acyclic src dst S) {e : E}
    (he : ¬ Reaches src dst S (src e) (dst e)) : Acyclic src dst (insert e S) := by
  intro f hf hr
  rcases mem_insert_iff.mp hf with rfl | hf
  · apply he
    exact hr.mono fun x hx => (mem_insert_iff.mp hx.1).resolve_left hx.2
  · have hsub : insert e S \ {f} ⊆ insert e (S \ {f}) := by
      intro x hx
      rcases mem_insert_iff.mp hx.1 with hxe | hxS
      · exact mem_insert_iff.mpr (Or.inl hxe)
      · exact mem_insert_iff.mpr (Or.inr ⟨hxS, hx.2⟩)
    have hfedge : Reaches src dst S (src f) (dst f) := Reaches.edge hf
    have hm {x y : V} (h : Reaches src dst (S \ {f}) x y) : Reaches src dst S x y :=
      h.mono sdiff_subset
    rcases reaches_insert.mp (hr.mono hsub) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hS _ hf h
    · exact he ((hm h₁).symm.trans (hfedge.trans (hm h₂).symm))
    · exact he ((hm h₂).trans (hfedge.symm.trans (hm h₁)))

-- When f is needed by the witness F for the endpoints of e, replacing f by
-- e in F gives a witness for the endpoints of f.
theorem exchange_witness {F : Finset E} {e f : E}
    (hF : Reaches src dst (F : Set E) (src e) (dst e))
    (hf : ¬ Reaches src dst ((F : Set E) \ {f}) (src e) (dst e)) :
    Reaches src dst (insert e ((F : Set E) \ {f})) (src f) (dst f) := by
  classical
  have hsub : (F : Set E) ⊆ insert f ((F : Set E) \ {f}) := by
    intro x hx
    by_cases h : x = f
    · exact mem_insert_iff.mpr (Or.inl h)
    · exact mem_insert_iff.mpr (Or.inr ⟨hx, h⟩)
  have hm {x y : V} (h : Reaches src dst ((F : Set E) \ {f}) x y) :
      Reaches src dst (insert e ((F : Set E) \ {f})) x y :=
    h.mono (subset_insert _ _)
  have he : Reaches src dst (insert e ((F : Set E) \ {f})) (src e) (dst e) :=
    Reaches.edge (mem_insert _ _)
  rcases reaches_insert.mp (hF.mono hsub) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (hf h).elim
  · exact (hm h₁).symm.trans (he.trans (hm h₂).symm)
  · exact (hm h₂).trans (he.symm.trans (hm h₁))

theorem exists_minimal_witness (h : Reaches src dst S a b) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ Reaches src dst (F : Set E) a b ∧
      ∀ f ∈ F, ¬ Reaches src dst ((F : Set E) \ {f}) a b := by
  classical
  let W : Set (Finset E) := {F | (F : Set E) ⊆ S ∧ Reaches src dst (F : Set E) a b}
  obtain ⟨F, hF, hmin⟩ := (InvImage.wf Finset.card Nat.lt_wfRel.wf).has_min W h.finite
  refine ⟨F, hF.1, hF.2, fun f hf h => hmin (F.erase f) ?_ ?_⟩
  · exact ⟨fun _ hx => hF.1 (Finset.mem_of_mem_erase hx), by simpa using h⟩
  · exact Finset.card_erase_lt_of_mem hf


noncomputable def edgeRank (R : Set E) (e : E) : ℕ ×ₗ Cardinal.{v} := by
  classical
  exact toLex ((if e ∈ R then 0 else 1), embeddingToCardinal e)

theorem edgeRank_injective (R : Set E) : Function.Injective (edgeRank R) := by
  intro x y h
  exact embeddingToCardinal.injective (congrArg (fun p => (ofLex p).2) h)

theorem edgeRank_lt_of_mem {R : Set E} {e f : E} (he : e ∈ R) (hf : f ∉ R) :
    edgeRank R e < edgeRank R f := by
  classical
  apply Prod.Lex.lt_iff.mpr
  left
  simp [edgeRank, he, hf]

noncomputable def witnessRank (R : Set E) (F : Finset E) :
    Colex ((ℕ ×ₗ Cardinal.{v}) →₀ ℕ) := by
  classical
  exact toColex (Finsupp.indicator (F.image (edgeRank R)) fun _ _ => 1)

theorem witnessRank_apply (R : Set E) (F : Finset E) (x : ℕ ×ₗ Cardinal.{v}) :
    (ofColex (witnessRank R F)) x = if x ∈ F.image (edgeRank R) then 1 else 0 := by
  classical
  simp [witnessRank, Finsupp.indicator_apply]

theorem mem_edgeRank_image {R : Set E} {F : Finset E} {x : E} [DecidableEq (ℕ ×ₗ Cardinal.{v})] :
    edgeRank R x ∈ F.image (edgeRank R) ↔ x ∈ F := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => (edgeRank_injective R h) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem witnessRank_injective (R : Set E) : Function.Injective (witnessRank R) := by
  classical
  intro F G h
  ext x
  have hx := congrArg (fun y => (ofColex y) (edgeRank R x)) h
  simp only [witnessRank_apply, mem_edgeRank_image] at hx
  by_cases hF : x ∈ F <;> by_cases hG : x ∈ G <;> simp_all

-- The greatest changed edge is lost, so the indicator decreases in colex.
theorem witnessRank_lt {R : Set E} {F G : Finset E} {f : E}
    (hf : f ∈ F) (hf' : f ∉ G)
    (hkeep : ∀ x ∈ F, x ≠ f → x ∈ G)
    (hnew : ∀ x ∈ G, x ∉ F → edgeRank R x < edgeRank R f) :
    witnessRank R G < witnessRank R F := by
  classical
  refine Finsupp.Colex.lt_iff.mpr ⟨edgeRank R f, ?_, ?_⟩
  · intro y hy
    rw [witnessRank_apply, witnessRank_apply]
    congr 1
    apply propext
    constructor
    · intro hyG
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyG
      by_contra hn
      exact (not_lt_of_gt hy) (hnew x hx fun hxF => hn (Finset.mem_image_of_mem _ hxF))
    · intro hyF
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyF
      exact Finset.mem_image_of_mem _ (hkeep x hx (fun h => (ne_of_gt hy) (congrArg _ h)))
  · simp only [witnessRank_apply, mem_edgeRank_image, if_pos hf, if_neg hf', zero_lt_one]

-- The owner sets parameterize the preorder below.
structure PackingState (src dst : E → V) (P _R : I → Set E) where
  edges : I → Set E
  disjoint : (Set.univ : Set I).PairwiseDisjoint edges
  forest : ∀ i, Acyclic src dst (edges i)
  witness : ∀ i, P i → Finset E
  witness_subset : ∀ i g, (witness i g : Set E) ⊆ edges i
  witness_reaches : ∀ i (g : P i),
    Reaches src dst (witness i g : Set E) (src g) (dst g)

instance {P R : I → Set E} : Preorder (PackingState src dst P R) where
  le S T :=
    (∀ i, S.edges i ∩ R i ⊆ T.edges i) ∧
    (∀ i, T.edges i \ R i ⊆ S.edges i) ∧
    (∀ i g, witnessRank (R i) (T.witness i g) ≤ witnessRank (R i) (S.witness i g))
  le_refl _ := ⟨fun _ _ hx => hx.1, fun _ _ hx => hx.1, fun _ _ => le_rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨fun i _ hx => h₂.1 i ⟨h₁.1 i hx, hx.2⟩,
      fun i _ hx => h₁.2.1 i ⟨h₂.2.1 i hx, hx.2⟩,
      fun i g => (h₂.2.2 i g).trans (h₁.2.2 i g)⟩

-- A predicate holds at every chain member above some member.
def HoldsLater {X : Type*} [Preorder X] (C : Set X) (p : X → Prop) : Prop :=
  ∃ s ∈ C, ∀ t ∈ C, s ≤ t → p t

theorem HoldsLater.mono {X : Type*} [Preorder X] {C : Set X} {p q : X → Prop}
    (h : HoldsLater C p) (hpq : ∀ t, p t → q t) : HoldsLater C q := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun t ht hst => hpq t (h t ht hst)⟩

theorem HoldsLater.and {X : Type*} [Preorder X] {C : Set X} {p q : X → Prop}
    (hc : IsChain (· ≤ ·) C) (hp : HoldsLater C p) (hq : HoldsLater C q) :
    HoldsLater C (fun t => p t ∧ q t) := by
  obtain ⟨s, hs, hp⟩ := hp
  obtain ⟨t, ht, hq⟩ := hq
  rcases hc.total hs ht with hst | hts
  · exact ⟨t, ht, fun u hu htu => ⟨hp u hu (hst.trans htu), hq u hu htu⟩⟩
  · exact ⟨s, hs, fun u hu hsu => ⟨hp u hu hsu, hq u hu (hts.trans hsu)⟩⟩

theorem HoldsLater.finset {X Y : Type*} [Preorder X] {C : Set X} {p : Y → X → Prop}
    (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) (F : Finset Y)
    (h : ∀ x ∈ F, HoldsLater C (p x)) :
    HoldsLater C (fun t => ∀ x ∈ F, p x t) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨hn.choose, hn.choose_spec, by simp⟩
  | insert x F _ ih =>
    have hx := h x (Finset.mem_insert_self x F)
    have hF := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    exact (HoldsLater.and hc hx hF).mono fun _ h => by simpa using h


section ChainLimit

variable {P R : I → Set E} {C : Set (PackingState src dst P R)}

/-- The owned part is a union and the other part is an intersection. -/
noncomputable def limitEdges (C : Set (PackingState src dst P R)) (i : I) : Set E := by
  classical
  exact {e | if e ∈ R i then ∃ s ∈ C, e ∈ s.edges i else ∀ s ∈ C, e ∈ s.edges i}

theorem holdsLater_mem_of_limit (hn : C.Nonempty) {i : I} {e : E}
    (he : e ∈ limitEdges C i) : HoldsLater C (fun t => e ∈ t.edges i) := by
  classical
  by_cases hr : e ∈ R i
  · obtain ⟨s, hs, he⟩ : ∃ s ∈ C, e ∈ s.edges i := by simpa [limitEdges, hr] using he
    exact ⟨s, hs, fun _ _ hst => hst.1 i ⟨he, hr⟩⟩
  · have he' : ∀ s ∈ C, e ∈ s.edges i := by simpa [limitEdges, hr] using he
    exact ⟨hn.choose, hn.choose_spec, fun t ht _ => he' t ht⟩

theorem limit_disjoint (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) :
    (Set.univ : Set I).PairwiseDisjoint (limitEdges C) := by
  intro i _ j _ hij
  change Disjoint (limitEdges C i) (limitEdges C j)
  rw [Set.disjoint_left]
  intro e hi hj
  obtain ⟨s, hs, h⟩ :=
    HoldsLater.and hc (holdsLater_mem_of_limit hn hi) (holdsLater_mem_of_limit hn hj)
  exact Set.disjoint_left.mp (s.disjoint (mem_univ i) (mem_univ j) hij)
    (h s hs le_rfl).1 (h s hs le_rfl).2

theorem limit_acyclic (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) (i : I) :
    Acyclic src dst (limitEdges C i) := by
  intro e he h
  obtain ⟨F, hF, hr⟩ := h.finite
  have hF' := HoldsLater.finset hc hn F (p := fun x t => x ∈ t.edges i)
    (fun _ hx => holdsLater_mem_of_limit hn (hF hx).1)
  obtain ⟨s, hs, h⟩ := HoldsLater.and hc (holdsLater_mem_of_limit hn he) hF'
  obtain ⟨hes, hFs⟩ := h s hs le_rfl
  exact s.forest i e hes (hr.mono fun x hx => ⟨hFs x hx, (hF hx).2⟩)

theorem exists_limit_witness (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty)
    (i : I) (g : P i) :
    ∃ F : Finset E, (F : Set E) ⊆ limitEdges C i ∧
      Reaches src dst (F : Set E) (src g) (dst g) ∧
      ∀ t ∈ C, witnessRank (R i) F ≤ witnessRank (R i) (t.witness i g) := by
  classical
  let rank (s : PackingState src dst P R) := witnessRank (R i) (s.witness i g)
  obtain ⟨s, hs, hmin⟩ := (InvImage.wf rank wellFounded_lt).has_min C hn
  have hleast (t : PackingState src dst P R) (ht : t ∈ C) : rank s ≤ rank t :=
    le_of_not_gt (hmin t ht)
  have stable (t : PackingState src dst P R) (ht : t ∈ C) (hst : s ≤ t) :
      t.witness i g = s.witness i g :=
    witnessRank_injective _ ((hst.2.2 i g).antisymm (hleast t ht))
  refine ⟨s.witness i g, ?_, s.witness_reaches i g, hleast⟩
  intro e he
  by_cases hmem : e ∈ R i
  · simpa [limitEdges, hmem] using
      (show ∃ t ∈ C, e ∈ t.edges i from ⟨s, hs, s.witness_subset i g he⟩)
  · simp only [limitEdges, mem_ofPred_eq, if_neg hmem]
    intro t ht
    rcases hc.total hs ht with hst | hts
    · apply t.witness_subset i g
      rw [stable t ht hst]
      exact he
    · exact hts.2.1 i ⟨s.witness_subset i g he, hmem⟩

theorem packing_upper_bound (hc : IsChain (· ≤ ·) C) (hn : C.Nonempty) : BddAbove C := by
  classical
  choose F hF hreach hle using exists_limit_witness hc hn
  let U : PackingState src dst P R :=
    ⟨limitEdges C, limit_disjoint hc hn, limit_acyclic hc hn, F, hF, hreach⟩
  refine ⟨U, fun s hs => ⟨?_, ?_, fun i g => hle i g s hs⟩⟩
  · intro i e he
    change e ∈ limitEdges C i
    simpa [limitEdges, he.2] using (show ∃ t ∈ C, e ∈ t.edges i from ⟨s, hs, he.1⟩)
  · intro i e he
    have he' : ∀ t ∈ C, e ∈ t.edges i := by
      simpa [U, limitEdges, he.2] using he.1
    exact he' s hs

end ChainLimit


section Exchange

variable {R : Set E} {e f : E}

theorem exists_exchange_edge (hS : Acyclic src dst S) (hR : Acyclic src dst R)
    (heR : e ∈ R) (heS : e ∉ S) (he : Reaches src dst S (src e) (dst e)) :
    ∃ (A : Finset E) (f : E), (A : Set E) ⊆ S ∧ f ∉ R ∧
      (∀ x ∈ A, edgeRank R x ≤ edgeRank R f) ∧
      Reaches src dst (insert e ((A : Set E) \ {f})) (src f) (dst f) ∧
      Acyclic src dst (insert e (S \ {f})) := by
  classical
  obtain ⟨A, hAS, hAe, hmin⟩ := exists_minimal_witness he
  have hnon : ∃ x ∈ A, x ∉ R := by
    by_contra! h
    apply hR e heR
    exact hAe.mono fun x hx => ⟨h x hx, fun hxe => heS (hxe ▸ hAS hx)⟩
  obtain ⟨x, hx, hxR⟩ := hnon
  have hnon' : (A.image (edgeRank R)).Nonempty :=
    ⟨edgeRank R x, Finset.mem_image_of_mem _ hx⟩
  obtain ⟨f, hf, hfm⟩ := Finset.mem_image.mp (Finset.max'_mem _ hnon')
  have hle (y : E) (hy : y ∈ A) : edgeRank R y ≤ edgeRank R f := by
    rw [hfm]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hy)
  have hfR : f ∉ R := fun h => (not_lt_of_ge (hle x hx)) (edgeRank_lt_of_mem h hxR)
  have hreplace := exchange_witness hAe (hmin f hf)
  refine ⟨A, f, hAS, hfR, hle, hreplace, ?_⟩
  apply (hS.mono (show S \ {f} ⊆ S from sdiff_subset)).insert_of_not_reaches
  intro hr
  apply hS f (hAS hf)
  apply hreplace.replace
  intro y hy
  rcases mem_insert_iff.mp hy with rfl | hy
  · exact hr
  · exact Reaches.edge ⟨hAS hy.1, hy.2⟩

theorem exists_exchanged_witness {A F : Finset E}
    (hA : (A : Set E) ⊆ S) (hF : (F : Set E) ⊆ S)
    (heR : e ∈ R) (hfR : f ∉ R)
    (hle : ∀ x ∈ A, edgeRank R x ≤ edgeRank R f)
    (hreplace : Reaches src dst (insert e ((A : Set E) \ {f})) (src f) (dst f))
    (hr : Reaches src dst (F : Set E) a b) :
    ∃ G : Finset E, (G : Set E) ⊆ insert e (S \ {f}) ∧
      Reaches src dst (G : Set E) a b ∧ witnessRank R G ≤ witnessRank R F := by
  classical
  by_cases hf : f ∈ F
  · let G := insert e (F.erase f ∪ A.erase f)
    have hef : e ≠ f := ne_of_mem_of_not_mem heR hfR
    refine ⟨G, ?_, ?_, (witnessRank_lt hf ?_ ?_ ?_).le⟩
    · intro x hx
      simp only [G, Finset.coe_insert, Finset.coe_union, Finset.coe_erase,
        mem_insert_iff, mem_union, mem_sdiff, mem_singleton_iff] at hx
      rcases hx with rfl | ⟨hx, hne⟩ | ⟨hx, hne⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hF hx, hne⟩
      · exact mem_insert_of_mem _ ⟨hA hx, hne⟩
    · apply hr.replace
      intro x hx
      by_cases hxf : x = f
      · subst x
        exact hreplace.mono fun y hy => by
          rcases mem_insert_iff.mp hy with rfl | hy
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy.2, hy.1⟩))
      · exact Reaches.edge (show x ∈ G from Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxf, hx⟩)))
    · simp [G, hef.symm]
    · intro x hx hxf
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxf, hx⟩))
    · intro x hx hxF
      simp only [G, Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, hx⟩ | ⟨hn, hx⟩
      · exact edgeRank_lt_of_mem heR hfR
      · exact (hxF hx).elim
      · exact (hle x hx).lt_of_ne fun h => hn (edgeRank_injective R h)
  · refine ⟨F, ?_, hr, le_rfl⟩
    exact fun x hx => mem_insert_of_mem _ ⟨hF hx, fun h => hf (h ▸ hx)⟩

end Exchange

section Packing

variable {P R : I → Set E}

theorem packing_connected (s : PackingState src dst P R) (i : I)
    (hp : ∀ a b : V, Reaches src dst (P i) a b) (a b : V) :
    Reaches src dst (s.edges i) a b :=
  (hp a b).replace fun g hg =>
    (s.witness_reaches i ⟨g, hg⟩).mono (s.witness_subset i ⟨g, hg⟩)

theorem packing_extend (s : PackingState src dst P R) {i : I} {e : E}
    (hR : Acyclic src dst (R i)) (heR : e ∈ R i) (he : ∀ j, e ∉ s.edges j)
    (hr : Reaches src dst (s.edges i) (src e) (dst e)) :
    ∃ t : PackingState src dst P R, s ≤ t ∧ ¬ t ≤ s := by
  classical
  obtain ⟨A, f, hA, hfR, hle, hreplace, hforest⟩ :=
    exists_exchange_edge (s.forest i) hR heR (he i) hr
  let B : Set E := insert e (s.edges i \ {f})
  let U : I → Set E := Function.update s.edges i B
  have hUi : U i = B := Function.update_self i B s.edges
  have hUj {j : I} (hj : j ≠ i) : U j = s.edges j := Function.update_of_ne hj B s.edges
  have hadd : e ∈ U i := by rw [hUi]; exact mem_insert _ _
  have hbounds (j : I) : U j ⊆ insert e (s.edges j) := by
    by_cases hj : j = i
    · subst j
      rw [hUi]
      exact insert_subset_insert sdiff_subset
    · rw [hUj hj]
      exact subset_insert _ _
  have hdisj : (Set.univ : Set I).PairwiseDisjoint U := by
    intro j _ l _ hjl
    change Disjoint (U j) (U l)
    rw [Set.disjoint_left]
    intro x hxj hxl
    by_cases hxe : x = e
    · subst x
      have hi_only (k : I) (hk : e ∈ U k) : k = i := by
        by_contra hn
        rw [hUj hn] at hk
        exact he k hk
      exact hjl ((hi_only j hxj).trans (hi_only l hxl).symm)
    · exact Set.disjoint_left.mp (s.disjoint (mem_univ j) (mem_univ l) hjl)
        ((mem_insert_iff.mp (hbounds j hxj)).resolve_left hxe)
        ((mem_insert_iff.mp (hbounds l hxl)).resolve_left hxe)
  have hforest' (j : I) : Acyclic src dst (U j) := by
    by_cases hj : j = i
    · subst j
      rwa [hUi]
    · rw [hUj hj]
      exact s.forest j
  have hw (j : I) (g : P j) :
      ∃ G : Finset E, (G : Set E) ⊆ U j ∧ Reaches src dst (G : Set E) (src g) (dst g) ∧
        witnessRank (R j) G ≤ witnessRank (R j) (s.witness j g) := by
    by_cases hj : j = i
    · subst j
      rw [hUi]
      exact exists_exchanged_witness hA (s.witness_subset i g) heR hfR hle
        hreplace (s.witness_reaches i g)
    · rw [hUj hj]
      exact ⟨s.witness j g, s.witness_subset j g, s.witness_reaches j g, le_rfl⟩
  choose F hF hrF hFle using hw
  let t : PackingState src dst P R := ⟨U, hdisj, hforest', F, hF, hrF⟩
  refine ⟨t, ⟨?_, ?_, hFle⟩, fun hts => he i (hts.1 i ⟨hadd, heR⟩)⟩
  · intro j x hx
    change x ∈ U j
    by_cases hj : j = i
    · subst j
      rw [hUi]
      exact mem_insert_of_mem _ ⟨hx.1, fun h => hfR (h ▸ hx.2)⟩
    · rw [hUj hj]
      exact hx.1
  · intro j x hx
    have hxu : x ∈ U j := hx.1
    rcases mem_insert_iff.mp (hbounds j hx.1) with rfl | hxS
    · by_cases hj : j = i
      · subst j
        exact (hx.2 heR).elim
      · exact (he j (by simpa only [hUj hj] using hxu)).elim
    · exact hxS

end Packing


theorem main_proof (V : Type u) (E : Type v) (src dst : E → V)
    (_loopless : ∀ e, src e ≠ dst e) (k : ℕ)
    (P Q : Fin k → Set E)
    (hP : ∀ i, IsSpanningTree src dst (P i))
    (hQ : ∀ i, IsSpanningTree src dst (Q i))
    (hpack : (Set.univ : Set (Fin k)).PairwiseDisjoint P)
    (hcover : (⋃ i, Q i) = Set.univ) :
    ∃ T : Fin k → Set E, (∀ i, IsSpanningTree src dst (T i)) ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint T ∧
      (⋃ i, T i) = Set.univ := by
  classical
  have hcov (e : E) : ∃ i, e ∈ Q i :=
    mem_iUnion.mp (show e ∈ ⋃ i, Q i by rw [hcover]; exact mem_univ e)
  choose owner howner using hcov
  let R : Fin k → Set E := fun i => {e | owner e = i}
  have hR (i : Fin k) : Acyclic src dst (R i) := by
    apply (hQ i).2.2.mono
    intro e he
    change owner e = i at he
    simpa only [he] using howner e
  let init : PackingState src dst P R :=
    ⟨P, hpack, fun i => (hP i).2.2, fun _ g => {g.val},
      fun _ g => by simp [g.property],
      fun _ g => Reaches.edge (Finset.mem_singleton_self g.val)⟩
  let _ : Nonempty (PackingState src dst P R) := ⟨init⟩
  obtain ⟨s, hs⟩ := zorn_le_nonempty (α := PackingState src dst P R) fun _ hc hn => packing_upper_bound hc hn
  have hconn (i : Fin k) := packing_connected s i (hP i).2.1
  refine ⟨s.edges, fun i => ⟨(hP i).1, hconn i, s.forest i⟩, s.disjoint, ?_⟩
  apply eq_univ_of_forall
  intro e
  by_contra hn
  have he (i : Fin k) : e ∉ s.edges i := fun hi => hn (mem_iUnion_of_mem i hi)
  let i := owner e
  have hr : e ∈ R i := rfl
  obtain ⟨t, ht, hnt⟩ := packing_extend s (hR i) hr he (hconn i (src e) (dst e))
  exact hnt (hs ht)

end OMA.S_arxiv_1907_09338

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09338.main :=
  OMA.S_arxiv_1907_09338.main_proof
