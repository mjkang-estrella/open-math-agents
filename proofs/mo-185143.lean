import OMAStatements.S_mo_185143

namespace OMA.S_mo_185143

open Function

-- Store well-founded, countably branching trees with distinguished leaves.
-- The object language treats each distinguished leaf as its own sole member.
private inductive Raw : Type 1
  | atom (i : ℕ)
  | node (p : ℕ → Prop) (f : ℕ → Raw)

private def Raw.same : Raw → Raw → Prop
  | .atom i, .atom j => i = j
  | .atom _, .node _ _ => False
  | .node _ _, .atom _ => False
  | .node p f, .node q g =>
      (∀ i, p i → ∃ j, q j ∧ (f i).same (g j)) ∧
      (∀ j, q j → ∃ i, p i ∧ (f i).same (g j))

private theorem Raw.same_refl (a : Raw) : a.same a := by
  induction a with
  | atom i => rfl
  | node p f ih =>
      exact ⟨fun i hi => ⟨i, hi, ih i⟩, fun i hi => ⟨i, hi, ih i⟩⟩

private theorem Raw.same_symm {a b : Raw} (h : a.same b) : b.same a := by
  induction a generalizing b with
  | atom i =>
      cases b with
      | atom j => exact Eq.symm h
      | node q g => exact h.elim
  | node p f ih =>
      cases b with
      | atom j => exact h.elim
      | node q g =>
          constructor
          · intro j hj
            obtain ⟨i, hi, hij⟩ := h.2 j hj
            exact ⟨i, hi, ih i hij⟩
          · intro i hi
            obtain ⟨j, hj, hij⟩ := h.1 i hi
            exact ⟨j, hj, ih i hij⟩

private theorem Raw.same_trans {a b c : Raw} (h : a.same b) (k : b.same c) : a.same c := by
  induction a generalizing b c with
  | atom i =>
      cases b with
      | atom j =>
          change i = j at h
          subst j
          exact k
      | node q g => exact h.elim
  | node p f ih =>
      cases b with
      | atom j => exact h.elim
      | node q g =>
          cases c with
          | atom j => exact k.elim
          | node r l =>
              constructor
              · intro i hi
                obtain ⟨j, hj, hij⟩ := h.1 i hi
                obtain ⟨s, hs, hjs⟩ := k.1 j hj
                exact ⟨s, hs, ih i hij hjs⟩
              · intro s hs
                obtain ⟨j, hj, hjs⟩ := k.2 s hs
                obtain ⟨i, hi, hij⟩ := h.2 j hj
                exact ⟨i, hi, ih i hij hjs⟩

private instance : Setoid Raw := ⟨Raw.same, Raw.same_refl, Raw.same_symm, Raw.same_trans⟩

private abbrev Tree := Quotient (inferInstance : Setoid Raw)
private def tree (a : Raw) : Tree := Quotient.mk _ a
private def atom (i : ℕ) : Tree := tree (.atom i)

private theorem tree_eq {a b : Raw} : tree a = tree b ↔ a.same b :=
  Quotient.eq

private theorem atom_injective : Injective atom := fun _ _ h => tree_eq.mp h

private def Raw.children : Raw → Set Tree
  | .atom i => {tree (.atom i)}
  | .node p f => {x | ∃ i, p i ∧ tree (f i) = x}

private theorem Raw.children_eq_of_same {a b : Raw} (h : a.same b) :
    a.children = b.children := by
  cases a with
  | atom i =>
      cases b with
      | atom j =>
          change i = j at h
          subst j
          rfl
      | node q g => exact h.elim
  | node p f =>
      cases b with
      | atom j => exact h.elim
      | node q g =>
          ext x
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨j, hj, hij⟩ := h.1 i hi
            exact ⟨j, hj, (tree_eq.mpr hij).symm⟩
          · rintro ⟨j, hj, rfl⟩
            obtain ⟨i, hi, hij⟩ := h.2 j hj
            exact ⟨i, hi, tree_eq.mpr hij⟩

private def children : Tree → Set Tree :=
  Quotient.lift Raw.children (fun _ _ => Raw.children_eq_of_same)

private theorem children_tree (a : Raw) : children (tree a) = a.children := rfl

private theorem children_atom (i : ℕ) : children (atom i) = {atom i} := rfl

private theorem children_node (p : ℕ → Prop) (f : ℕ → Raw) :
    children (tree (.node p f)) = {x | ∃ i, p i ∧ tree (f i) = x} := rfl

private theorem nodes_eq_of_children_eq {p q : ℕ → Prop} {f g : ℕ → Raw}
    (h : children (tree (.node p f)) = children (tree (.node q g))) :
    tree (.node p f) = tree (.node q g) := by
  refine tree_eq.mpr ⟨?_, ?_⟩
  · intro i hi
    have hx : tree (f i) ∈ children (tree (.node q g)) := h ▸ ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := hx
    exact ⟨j, hj, tree_eq.mp hji.symm⟩
  · intro j hj
    have hx : tree (g j) ∈ children (tree (.node p f)) := h.symm ▸ ⟨j, hj, rfl⟩
    obtain ⟨i, hi, hij⟩ := hx
    exact ⟨i, hi, tree_eq.mp hij⟩

private def Raw.relabel (σ : Equiv.Perm ℕ) : Raw → Raw
  | .atom i => .atom (σ i)
  | .node p f => .node p (fun i => (f i).relabel σ)

private theorem Raw.relabel_same (σ : Equiv.Perm ℕ) {a b : Raw}
    (h : a.same b) : (a.relabel σ).same (b.relabel σ) := by
  induction a generalizing b with
  | atom i =>
      cases b with
      | atom j => exact congrArg σ h
      | node q g => exact h
  | node p f ih =>
      cases b with
      | atom j => exact h
      | node q g =>
          constructor
          · intro i hi
            obtain ⟨j, hj, hij⟩ := h.1 i hi
            exact ⟨j, hj, ih i hij⟩
          · intro j hj
            obtain ⟨i, hi, hij⟩ := h.2 j hj
            exact ⟨i, hi, ih i hij⟩

private def relabelTree (σ : Equiv.Perm ℕ) : Tree → Tree :=
  Quotient.map (Raw.relabel σ) (fun _ _ => Raw.relabel_same σ)

private theorem permute_tree (σ : Equiv.Perm ℕ) (a : Raw) :
    relabelTree σ (tree a) = tree (a.relabel σ) := rfl

private theorem permute_atom (σ : Equiv.Perm ℕ) (i : ℕ) :
    relabelTree σ (atom i) = atom (σ i) := rfl

private theorem Raw.relabel_inv (σ : Equiv.Perm ℕ) (a : Raw) :
    (a.relabel σ).relabel σ.symm = a := by
  induction a with
  | atom i => simp [Raw.relabel]
  | node p f ih => simp [Raw.relabel, ih]

private theorem permute_inv (σ : Equiv.Perm ℕ) (x : Tree) :
    relabelTree σ.symm (relabelTree σ x) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact congrArg tree (Raw.relabel_inv σ a)

private def permEquiv (σ : Equiv.Perm ℕ) : Tree ≃ Tree where
  toFun := relabelTree σ
  invFun := relabelTree σ.symm
  left_inv := permute_inv σ
  right_inv := permute_inv σ.symm

private theorem children_permute (σ : Equiv.Perm ℕ) (x : Tree) :
    children (relabelTree σ x) = relabelTree σ '' children x := by
  refine Quotient.inductionOn x ?_
  intro a
  cases a with
  | atom i =>
      change children (relabelTree σ (atom i)) = relabelTree σ '' children (atom i)
      rw [permute_atom, children_atom, children_atom, Set.image_singleton, permute_atom]
  | node p f =>
      change children (relabelTree σ (tree (.node p f))) = relabelTree σ '' children (tree (.node p f))
      rw [permute_tree, Raw.relabel, children_node, children_node]
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨tree (f i), ⟨i, hi, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩

private theorem mem_permute_iff (σ : Equiv.Perm ℕ) {x y : Tree} :
    relabelTree σ x ∈ children (relabelTree σ y) ↔ x ∈ children y := by
  rw [children_permute]
  constructor
  · rintro ⟨z, hz, hz'⟩
    have : z = x := (permEquiv σ).injective hz'
    rwa [← this]
  · exact fun h => ⟨x, h, rfl⟩

private theorem Raw.relabel_comp (σ τ : Equiv.Perm ℕ) (r : Raw) :
    (r.relabel τ).relabel σ = r.relabel (σ * τ) := by
  induction r with
  | atom i => rfl
  | node p f ih => simp [Raw.relabel, ih]

private theorem permute_comp (σ τ : Equiv.Perm ℕ) (x : Tree) :
    relabelTree σ (relabelTree τ x) = relabelTree (σ * τ) x := by
  refine Quotient.inductionOn x ?_
  intro r
  exact congrArg tree (Raw.relabel_comp σ τ r)

private theorem children_countable (x : Tree) : (children x).Countable := by
  refine Quotient.inductionOn x ?_
  intro a
  cases a with
  | atom i => exact Set.countable_singleton (atom i)
  | node p f =>
      have h : children (tree (.node p f)) = (fun i => tree (f i)) '' {i | p i} := rfl
      change (children (tree (.node p f))).Countable
      rw [h]
      exact (Set.to_countable _).image _

-- Use the atom itself for a singleton whose only member is that atom.
private def Regular (x : Tree) : Prop :=
  ∀ i, children x = {atom i} → x = atom i

private theorem regular_atom (i : ℕ) : Regular (atom i) := by
  intro j h
  rw [children_atom] at h
  exact Set.singleton_injective h

private theorem eq_of_children_eq {x y : Tree} (hx : Regular x) (hy : Regular y)
    (h : children x = children y) : x = y := by
  revert hx hy h
  refine Quotient.inductionOn₂ x y ?_
  intro a b hx hy h
  cases a with
  | atom i => exact (hy i h.symm).symm
  | node p f =>
      cases b with
      | atom i => exact hx i h
      | node q g => exact nodes_eq_of_children_eq h

private theorem regular_permute (σ : Equiv.Perm ℕ) {x : Tree} (hx : Regular x) :
    Regular (relabelTree σ x) := by
  intro i h
  have hh : children x = {atom (σ.symm i)} := by
    ext y
    have hi : atom i = relabelTree σ (atom (σ.symm i)) := by simp [permute_atom]
    rw [← mem_permute_iff σ, h, Set.mem_singleton_iff, Set.mem_singleton_iff, hi]
    constructor
    · intro e
      exact (permEquiv σ).injective e
    · exact congrArg (relabelTree σ)
  rw [hx _ hh, permute_atom, σ.apply_symm_apply]

private theorem exists_regular_children {s : Set Tree} (hs : s.Countable) :
    ∃ x, Regular x ∧ children x = s := by
  classical
  by_cases ha : ∃ i, s = {atom i}
  · obtain ⟨i, rfl⟩ := ha
    exact ⟨atom i, regular_atom i, children_atom i⟩
  · suffices ∃ x, children x = s by
      obtain ⟨x, hx⟩ := this
      exact ⟨x, fun i e => (ha ⟨i, hx.symm.trans e⟩).elim, hx⟩
    by_cases hn : s.Nonempty
    · obtain ⟨f, rfl⟩ := hs.exists_eq_range hn
      refine ⟨tree (.node (fun _ => True) (fun j => (f j).out)), ?_⟩
      rw [children_node]
      have hout (i : ℕ) : tree (f i).out = f i := Quotient.out_eq (f i)
      simp [Set.range, hout]
    · refine ⟨tree (.node (fun _ => False) (fun _ => .atom 0)), ?_⟩
      simp [children_node, Set.not_nonempty_iff_eq_empty.mp hn]

private inductive Below : Tree → Tree → Prop
  | direct {x y} : y ∈ children x → Below x y
  | step {x z y} : z ∈ children x → Below z y → Below x y

private theorem Below.permute (σ : Equiv.Perm ℕ) {x y : Tree} (h : Below x y) :
    Below (relabelTree σ x) (relabelTree σ y) := by
  induction h with
  | direct h => exact .direct ((mem_permute_iff σ).mpr h)
  | step h _ ih => exact .step ((mem_permute_iff σ).mpr h) ih

private def Fixes (s : Finset ℕ) (σ : Equiv.Perm ℕ) : Prop :=
  ∀ i ∈ s, σ i = i

private def Supports (s : Finset ℕ) (x : Tree) : Prop :=
  ∀ σ, Fixes s σ → relabelTree σ x = x

private def Small (s : Finset ℕ) (x : Tree) : Prop :=
  ∃ i, Supports (insert i s) x

private theorem Supports.mono {s t : Finset ℕ} {x : Tree} (h : Supports s x)
    (hst : s ⊆ t) : Supports t x :=
  fun σ hσ => h σ fun i hi => hσ i (hst hi)

private theorem Small.mono {s t : Finset ℕ} {x : Tree} (h : Small s x)
    (hst : s ⊆ t) : Small t x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.mono (Finset.insert_subset_insert _ hst)⟩

private theorem Supports.small {s : Finset ℕ} {x : Tree} (h : Supports s x) : Small s x :=
  ⟨0, h.mono (Finset.subset_insert _ _)⟩

private theorem support_atom (i : ℕ) : Supports {i} (atom i) := by
  intro σ h
  rw [permute_atom, h i (by simp)]

private theorem Supports.permute (σ : Equiv.Perm ℕ) {s : Finset ℕ} {x : Tree}
    (h : Supports s x) : Supports (s.image σ) (relabelTree σ x) := by
  intro τ ht
  let π : Equiv.Perm ℕ := σ.symm * (τ * σ)
  have hπ : Fixes s π := by
    intro i hi
    change σ.symm (τ (σ i)) = i
    rw [ht _ (Finset.mem_image_of_mem _ hi), σ.symm_apply_apply]
  have hact := congrArg (relabelTree σ) (h π hπ)
  have hmul : σ * π = τ * σ := by
    change σ * (σ⁻¹ * (τ * σ)) = τ * σ
    simp
  rw [permute_comp, hmul, ← permute_comp] at hact
  exact hact

private theorem Small.permute (σ : Equiv.Perm ℕ) {s : Finset ℕ} {x : Tree}
    (h : Small s x) : Small (s.image σ) (relabelTree σ x) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨σ i, by simpa only [Finset.image_insert] using hi.permute σ⟩

-- Every proper descendant can use one atom name beyond the common support.
private def Controlled (s : Finset ℕ) (x : Tree) : Prop :=
  Supports s x ∧ Regular x ∧ ∀ y, Below x y → Small s y ∧ Regular y

private def Admissible (x : Tree) : Prop :=
  ∃ s, Controlled s x

private theorem Controlled.mono {s t : Finset ℕ} {x : Tree}
    (h : Controlled s x) (hst : s ⊆ t) : Controlled t x :=
  ⟨h.1.mono hst, h.2.1, fun y hy => ⟨(h.2.2 y hy).1.mono hst, (h.2.2 y hy).2⟩⟩

private theorem Controlled.child {s : Finset ℕ} {x y : Tree} (h : Controlled s x)
    (hy : y ∈ children x) : ∃ i, Controlled (insert i s) y := by
  obtain ⟨i, hi⟩ := (h.2.2 y (.direct hy)).1
  refine ⟨i, hi, (h.2.2 y (.direct hy)).2, fun z hz => ?_⟩
  have hc := h.2.2 z (.step hy hz)
  exact ⟨hc.1.mono (Finset.subset_insert _ _), hc.2⟩

private theorem Admissible.child {x y : Tree} (h : Admissible x)
    (hy : y ∈ children x) : Admissible y := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨i, hi⟩ := hs.child hy
  exact ⟨_, hi⟩

private theorem Admissible.permute (σ : Equiv.Perm ℕ) {x : Tree}
    (h : Admissible x) : Admissible (relabelTree σ x) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.image σ, hs.1.permute σ, regular_permute σ hs.2.1, fun y hy => ?_⟩
  have hback := hy.permute σ.symm
  rw [permute_inv] at hback
  have hz := hs.2.2 _ hback
  have hnew : Small (s.image σ) (relabelTree σ (relabelTree σ.symm y)) ∧
      Regular (relabelTree σ (relabelTree σ.symm y)) :=
    ⟨hz.1.permute σ, regular_permute σ hz.2⟩
  simpa only [show relabelTree σ (relabelTree σ.symm y) = y from permute_inv σ.symm y] using hnew

private theorem assemble {s : Finset ℕ} {u : Set Tree} (hu : u.Countable)
    (hfix : ∀ σ, Fixes s σ → relabelTree σ '' u = u)
    (hchild : ∀ x ∈ u, Small s x ∧ Regular x)
    (hbelow : ∀ x ∈ u, ∀ y, Below x y → Small s y ∧ Regular y) :
    ∃ x, Controlled s x ∧ children x = u := by
  obtain ⟨x, hx, hxu⟩ := exists_regular_children hu
  refine ⟨x, ⟨?_, hx, ?_⟩, hxu⟩
  · intro σ hσ
    apply eq_of_children_eq (regular_permute σ hx) hx
    rw [children_permute, hxu, hfix σ hσ]
  · intro y hy
    cases hy with
    | direct hy => exact hchild _ (hxu ▸ hy)
    | step hz hy => exact hbelow _ (hxu ▸ hz) _ hy

private theorem image_eq_of_invariant (σ : Equiv.Perm ℕ) {s : Set Tree}
    (h : ∀ x, relabelTree σ x ∈ s ↔ x ∈ s) : relabelTree σ '' s = s := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).mpr hz
  · intro hx
    refine ⟨relabelTree σ.symm x, (h _).mp ?_, permute_inv σ.symm x⟩
    rw [show relabelTree σ (relabelTree σ.symm x) = x from permute_inv σ.symm x]
    exact hx

private abbrev Model := {x : Tree // Admissible x}

private def member (x y : Model) : Prop := x.val ∈ children y.val

private theorem model_ext {x y : Model} (h : ∀ z : Model, member z x ↔ member z y) :
    x = y := by
  apply Subtype.ext
  have hx := x.property
  have hy := y.property
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  apply eq_of_children_eq hx.2.1 hy.2.1
  ext z
  constructor
  · intro hz
    exact (h ⟨z, x.property.child hz⟩).mp hz
  · intro hz
    exact (h ⟨z, y.property.child hz⟩).mpr hz

private theorem model_empty : ∃ x : Model, ∀ z : Model, ¬ member z x := by
  obtain ⟨x, hx, he⟩ :=
    assemble (s := ∅) Set.countable_empty (by simp) (by simp) (by simp)
  refine ⟨⟨x, ∅, hx⟩, fun z hz => ?_⟩
  change z.val ∈ children x at hz
  rw [he] at hz
  exact hz

private theorem model_pair (a b : Model) : ∃ x, IsPair member a b x := by
  obtain ⟨sa, ha⟩ := a.property
  obtain ⟨sb, hb⟩ := b.property
  let s := sa ∪ sb
  have hsa : sa ⊆ s := Finset.subset_union_left
  have hsb : sb ⊆ s := Finset.subset_union_right
  let u : Set Tree := {a.val, b.val}
  have hu : u.Countable := (Set.countable_singleton _).insert _
  have hfix : ∀ σ, Fixes s σ → relabelTree σ '' u = u := by
    intro σ hσ
    change relabelTree σ '' insert a.val {b.val} = insert a.val {b.val}
    rw [Set.image_pair, ha.1.mono hsa σ hσ, hb.1.mono hsb σ hσ]
  have hchild : ∀ x ∈ u, Small s x ∧ Regular x := by
    intro x hx
    change x = a.val ∨ x = b.val at hx
    rcases hx with rfl | rfl
    · exact ⟨(ha.1.mono hsa).small, ha.2.1⟩
    · exact ⟨(hb.1.mono hsb).small, hb.2.1⟩
  have hbelow : ∀ x ∈ u, ∀ y, Below x y → Small s y ∧ Regular y := by
    intro x hx y hy
    change x = a.val ∨ x = b.val at hx
    rcases hx with rfl | rfl
    · exact (ha.mono hsa).2.2 y hy
    · exact (hb.mono hsb).2.2 y hy
  obtain ⟨x, hx, hxu⟩ := assemble hu hfix hchild hbelow
  refine ⟨⟨x, s, hx⟩, fun z => ?_⟩
  change z.val ∈ children x ↔ z = a ∨ z = b
  rw [hxu]
  change z.val = a.val ∨ z.val = b.val ↔ _
  simp only [Subtype.val_inj]

private theorem model_union (a : Model) : ∃ u : Model, ∀ z : Model,
    member z u ↔ ∃ v : Model, member v a ∧ member z v := by
  obtain ⟨s, hs⟩ := a.property
  let u : Set Tree := {z | ∃ v ∈ children a.val, z ∈ children v}
  have hu : u.Countable := by
    have h : u = ⋃ v ∈ children a.val, children v := by ext z; simp [u]
    rw [h]
    exact (children_countable a.val).biUnion (fun v _ => children_countable v)
  have hfix : ∀ σ, Fixes s σ → relabelTree σ '' u = u := by
    intro σ hσ
    apply image_eq_of_invariant
    intro x
    have ha := hs.1 σ hσ
    constructor
    · rintro ⟨v, hv, hx⟩
      refine ⟨relabelTree σ.symm v, ?_, ?_⟩
      · have hv' : relabelTree σ (relabelTree σ.symm v) ∈
            children (relabelTree σ a.val) := by
          rwa [show relabelTree σ (relabelTree σ.symm v) = v from permute_inv σ.symm v, ha]
        exact (mem_permute_iff σ).mp hv'
      · have hv' : relabelTree σ x ∈ children (relabelTree σ (relabelTree σ.symm v)) := by
          rwa [show relabelTree σ (relabelTree σ.symm v) = v from permute_inv σ.symm v]
        exact (mem_permute_iff σ).mp hv'
    · rintro ⟨v, hv, hx⟩
      refine ⟨relabelTree σ v, ?_, (mem_permute_iff σ).mpr hx⟩
      rw [← ha]
      exact (mem_permute_iff σ).mpr hv
  have hchild : ∀ x ∈ u, Small s x ∧ Regular x := by
    rintro x ⟨v, hv, hx⟩
    exact hs.2.2 x (.step hv (.direct hx))
  have hbelow : ∀ x ∈ u, ∀ y, Below x y → Small s y ∧ Regular y := by
    rintro x ⟨v, hv, hx⟩ y hy
    exact hs.2.2 y (.step hv (.step hx hy))
  obtain ⟨x, hx, hxu⟩ := assemble hu hfix hchild hbelow
  refine ⟨⟨x, s, hx⟩, fun z => ?_⟩
  change z.val ∈ children x ↔ _
  rw [hxu]
  constructor
  · rintro ⟨v, hv, hz⟩
    exact ⟨⟨v, a.property.child hv⟩, hv, hz⟩
  · rintro ⟨v, hv, hz⟩
    exact ⟨v.val, hv, hz⟩

private local instance : membershipLanguage.Structure Model :=
  membershipStructure Model member

private def modelPerm (σ : Equiv.Perm ℕ) : Model ≃ Model where
  toFun x := ⟨relabelTree σ x.val, x.property.permute σ⟩
  invFun x := ⟨relabelTree σ.symm x.val, x.property.permute σ.symm⟩
  left_inv x := Subtype.ext (permute_inv σ x.val)
  right_inv x := Subtype.ext (permute_inv σ.symm x.val)

private theorem modelPerm_mem (σ : Equiv.Perm ℕ) (x y : Model) :
    member (modelPerm σ x) (modelPerm σ y) ↔ member x y := mem_permute_iff σ

private def modelIso (σ : Equiv.Perm ℕ) :
    FirstOrder.Language.Equiv membershipLanguage Model Model where
  toEquiv := modelPerm σ
  map_fun' f := Empty.elim f
  map_rel' r := by
    cases r
    intro v
    exact modelPerm_mem σ (v 0) (v 1)

private theorem modelPerm_fix (σ : Equiv.Perm ℕ) {x : Model} {s : Finset ℕ}
    (h : Supports s x.val) (hσ : Fixes s σ) : modelPerm σ x = x :=
  Subtype.ext (h σ hσ)

private theorem fixes_symm {s : Finset ℕ} {σ : Equiv.Perm ℕ} (h : Fixes s σ) :
    Fixes s σ.symm := by
  intro i hi
  apply σ.injective
  rw [σ.apply_symm_apply, h i hi]

private theorem model_replacement
    (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 2)))
    (p : Fin n → Model) (a c : Model)
    (h : ∀ x, member x a → ∃! y, φ.Realize (Fin.cons x (Fin.cons y p)) ∧
      ∀ z, member z y → member z c) :
    ∃ b : Model, ∀ y, member y b ↔
      ∃ x, member x a ∧ φ.Realize (Fin.cons x (Fin.cons y p)) ∧
        ∀ z, member z y → member z c := by
  classical
  let R : Model → Model → Prop := fun x y =>
    φ.Realize (Fin.cons x (Fin.cons y p)) ∧ ∀ z, member z y → member z c
  obtain ⟨sa, ha⟩ := a.property
  obtain ⟨sc, hc⟩ := c.property
  choose sp hp using fun i => (p i).property
  let s := (sa ∪ sc) ∪ Finset.univ.biUnion sp
  have hsa : sa ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hsc : sc ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hsp (i : Fin n) : sp i ⊆ s := by
    intro j hj
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
  -- Fixing the parameters and the bound preserves the defining relation.
  have hInvariant (σ : Equiv.Perm ℕ) (hσ : Fixes s σ) (x y : Model) :
      R (modelPerm σ x) (modelPerm σ y) ↔ R x y := by
    have hparams : modelPerm σ ∘ p = p :=
      funext fun i => modelPerm_fix σ ((hp i).1.mono (hsp i)) hσ
    have hf := FirstOrder.Language.StrongHomClass.realize_formula (modelIso σ) φ
      (v := Fin.cons x (Fin.cons y p))
    change φ.Realize (modelPerm σ ∘ Fin.cons x (Fin.cons y p)) ↔ _ at hf
    rw [Fin.comp_cons, Fin.comp_cons, hparams] at hf
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hf]
    have hfixc := modelPerm_fix σ (hc.1.mono hsc) hσ
    constructor
    · rintro ⟨hf', hs'⟩
      refine ⟨hf', fun z hz => ?_⟩
      have ht := hs' (modelPerm σ z) ((modelPerm_mem σ z y).mpr hz)
      rw [← hfixc] at ht
      exact (modelPerm_mem σ z c).mp ht
    · rintro ⟨hf', hs'⟩
      refine ⟨hf', fun z hz => ?_⟩
      obtain ⟨w, rfl⟩ := (modelPerm σ).surjective z
      have ht := (modelPerm_mem σ w c).mpr (hs' w ((modelPerm_mem σ w y).mp hz))
      rwa [hfixc] at ht
  let Inputs := {x : Tree // x ∈ children a.val}
  let input (x : Inputs) : Model := ⟨x.val, a.property.child x.property⟩
  let output (x : Inputs) : Model := (h (input x) x.property).exists.choose
  have houtput (x : Inputs) : R (input x) (output x) :=
    (h (input x) x.property).exists.choose_spec
  let u : Set Tree := Set.range fun x : Inputs => (output x).val
  have hu : u.Countable := by
    have : Countable Inputs := children_countable a.val
    exact Set.countable_range _
  have hu_mem (y : Tree) :
      y ∈ u ↔ ∃ x z : Model, member x a ∧ R x z ∧ z.val = y := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨input x, output x, x.property, houtput x, rfl⟩
    · rintro ⟨x, z, hx, hz, rfl⟩
      let w : Inputs := ⟨x.val, hx⟩
      have heq : output w = z := (h x hx).unique (houtput w) hz
      exact ⟨w, congrArg Subtype.val heq⟩
  have hfix : ∀ σ, Fixes s σ → relabelTree σ '' u = u := by
    intro σ hσ
    apply image_eq_of_invariant
    intro y
    have hafix := modelPerm_fix σ (ha.1.mono hsa) hσ
    have haback := modelPerm_fix σ.symm (ha.1.mono hsa) (fixes_symm hσ)
    constructor
    · intro hy
      obtain ⟨x, z, hx, hr, hz⟩ := (hu_mem _).mp hy
      have hx' := (modelPerm_mem σ.symm x a).mpr hx
      rw [haback] at hx'
      refine (hu_mem _).mpr
        ⟨modelPerm σ.symm x, modelPerm σ.symm z, hx',
          (hInvariant σ.symm (fixes_symm hσ) x z).mpr hr, ?_⟩
      change relabelTree σ.symm z.val = y
      rw [hz, permute_inv]
    · intro hy
      obtain ⟨x, z, hx, hr, hz⟩ := (hu_mem _).mp hy
      have hx' := (modelPerm_mem σ x a).mpr hx
      rw [hafix] at hx'
      exact (hu_mem _).mpr ⟨modelPerm σ x, modelPerm σ z, hx',
        (hInvariant σ hσ x z).mpr hr, congrArg (relabelTree σ) hz⟩
  -- Uniqueness transfers the support of the input to its output.
  have hchild : ∀ y ∈ u, Small s y ∧ Regular y := by
    intro y hy
    obtain ⟨x, z, hx, hr, rfl⟩ := (hu_mem _).mp hy
    obtain ⟨i, hi⟩ := (ha.mono hsa).child hx
    have hs' : s ⊆ insert i s := Finset.subset_insert _ _
    refine ⟨⟨i, fun σ hσ => ?_⟩, ?_⟩
    · have hσ' : Fixes s σ := fun j hj => hσ j (hs' hj)
      have hxfix := modelPerm_fix σ hi.1 hσ
      have hz' := (hInvariant σ hσ' x z).mpr hr
      rw [hxfix] at hz'
      exact congrArg Subtype.val ((h x hx).unique hz' hr)
    · obtain ⟨_, hz⟩ := z.property
      exact hz.2.1
  have hbelow : ∀ x ∈ u, ∀ y, Below x y → Small s y ∧ Regular y := by
    intro x hx y hy
    obtain ⟨w, z, _, hz, rfl⟩ := (hu_mem _).mp hx
    have hsubset : children z.val ⊆ children c.val :=
      fun v hv => hz.2 ⟨v, z.property.child hv⟩ hv
    apply (hc.mono hsc).2.2
    cases hy with
    | direct hy => exact .direct (hsubset hy)
    | step hw hy => exact .step (hsubset hw) hy
  obtain ⟨b, hb, hbu⟩ := assemble hu hfix hchild hbelow
  refine ⟨⟨b, s, hb⟩, fun y => ?_⟩
  change y.val ∈ children b ↔ _
  rw [hbu, hu_mem]
  constructor
  · rintro ⟨x, z, hx, hz, heq⟩
    have hzy : z = y := Subtype.ext heq
    exact ⟨x, hx, hzy ▸ hz⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, y, hx, hy, rfl⟩

private theorem below_atom_eq {i : ℕ} {x : Tree} (h : Below (atom i) x) :
    x = atom i := by
  suffices ∀ {a b : Tree}, Below a b → a = atom i → b = atom i from this h rfl
  intro a b h'
  induction h' with
  | direct h =>
      intro he
      rwa [he, children_atom, Set.mem_singleton_iff] at h
  | step hz _ ih =>
      intro he
      rw [he, children_atom, Set.mem_singleton_iff] at hz
      exact ih hz

private def modelAtom (i : ℕ) : Model :=
  ⟨atom i, {i}, support_atom i, regular_atom i, fun x h => by
    rw [below_atom_eq h]
    exact ⟨(support_atom i).small, regular_atom i⟩⟩

private theorem modelAtom_injective : Injective modelAtom :=
  fun _ _ h => atom_injective (congrArg Subtype.val h)

private theorem modelPerm_atom (σ : Equiv.Perm ℕ) (i : ℕ) :
    modelPerm σ (modelAtom i) = modelAtom (σ i) := Subtype.ext rfl

private theorem model_all_atoms : ∃ a : Model, ∀ i, member (modelAtom i) a := by
  have hfix : ∀ σ, Fixes ∅ σ → relabelTree σ '' Set.range atom = Set.range atom := by
    intro σ _
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨atom (σ.symm i), ⟨_, rfl⟩, ?_⟩
      rw [permute_atom, σ.apply_symm_apply]
  have hchild : ∀ x ∈ Set.range atom, Small ∅ x ∧ Regular x := by
    rintro x ⟨i, rfl⟩
    exact ⟨⟨i, support_atom i⟩, regular_atom i⟩
  have hbelow : ∀ x ∈ Set.range atom, ∀ y, Below x y → Small ∅ y ∧ Regular y := by
    rintro x ⟨i, rfl⟩ y hy
    rw [below_atom_eq hy]
    exact hchild _ ⟨i, rfl⟩
  obtain ⟨a, ha, he⟩ := assemble (Set.countable_range atom) hfix hchild hbelow
  refine ⟨⟨a, ∅, ha⟩, fun i => ?_⟩
  change atom i ∈ children a
  rw [he]
  exact ⟨i, rfl⟩

private theorem isPair_permute (σ : Equiv.Perm ℕ) {a b p : Model} (h : IsPair member a b p) :
    IsPair member (modelPerm σ a) (modelPerm σ b) (modelPerm σ p) := by
  intro z
  obtain ⟨w, rfl⟩ := (modelPerm σ).surjective z
  rw [modelPerm_mem, (modelPerm σ).apply_eq_iff_eq, (modelPerm σ).apply_eq_iff_eq]
  exact h w

private theorem ordered_pair_permute (σ : Equiv.Perm ℕ) {a b p : Model}
    (h : IsOrderedPair member a b p) :
    IsOrderedPair member (modelPerm σ a) (modelPerm σ b) (modelPerm σ p) := by
  obtain ⟨x, y, hx, hy, hp⟩ := h
  exact ⟨modelPerm σ x, modelPerm σ y,
    isPair_permute σ hx, isPair_permute σ hy, isPair_permute σ hp⟩

private theorem ordered_pair_injective {a b c d p : Model}
    (h₁ : IsOrderedPair member a b p) (h₂ : IsOrderedPair member c d p) :
    a = c ∧ b = d := by
  obtain ⟨s, t, hs, ht, hp⟩ := h₁
  obtain ⟨u, v, hu, hv, hq⟩ := h₂
  have ha : ∀ z, member z p → member a z := by
    intro z hz
    rcases (hp z).mp hz with rfl | rfl
    · exact (hs a).mpr (.inl rfl)
    · exact (ht a).mpr (.inl rfl)
  have hac : a = c := ((hu a).mp (ha u ((hq u).mpr (.inl rfl)))).elim id id
  subst c
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    have hbt := (ht b).mpr (.inr rfl)
    rcases (hq t).mp ((hp t).mpr (.inr rfl)) with rfl | rfl
    · exact .inl (((hu b).mp hbt).elim id id)
    · exact (hv b).mp hbt
  have hd : d = a ∨ d = b := by
    have hdv := (hv d).mpr (.inr rfl)
    rcases (hp v).mp ((hq v).mpr (.inr rfl)) with rfl | rfl
    · exact .inl (((hs d).mp hdv).elim id id)
    · exact (ht d).mp hdv
  rcases hb with hba | hbd
  · exact hd.elim (fun hda => hba.trans hda.symm) Eq.symm
  · exact hbd

private theorem fresh_nat (s : Finset ℕ) : ∃ i, i ∉ s := by
  refine ⟨s.sup id + 1, fun hi => ?_⟩
  have hh : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) hi
  omega

private theorem ordered_pair_requires_two_names {s : Finset ℕ} {a b : ℕ}
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) {p : Model}
    (hp : IsOrderedPair member (modelAtom a) (modelAtom b) p) :
    ¬ Small s p.val := by
  rintro ⟨i, hs⟩
  let t := insert i s
  have cannot_swap {k : ℕ} (hk : k ∉ t) :
      ∃ σ : Equiv.Perm ℕ, Fixes t σ ∧ σ k ≠ k := by
    obtain ⟨j, hj⟩ := fresh_nat (insert k t)
    have hjt : j ∉ t := fun h => hj (Finset.mem_insert_of_mem h)
    have hkj : k ≠ j := fun e => hj (e ▸ Finset.mem_insert_self k t)
    refine ⟨Equiv.swap k j, ?_, ?_⟩
    · intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hk)
        (ne_of_mem_of_not_mem hx hjt)
    · rwa [Equiv.swap_apply_left, ne_comm]
  have fixed (σ : Equiv.Perm ℕ) (hf : Fixes t σ) : σ a = a ∧ σ b = b := by
    have hpp := ordered_pair_permute σ hp
    rw [modelPerm_fix σ hs hf, modelPerm_atom, modelPerm_atom] at hpp
    obtain ⟨he, he'⟩ := ordered_pair_injective hpp hp
    exact ⟨modelAtom_injective he, modelAtom_injective he'⟩
  by_cases hai : a = i
  · have hbt : b ∉ t := by
      change b ∉ insert i s
      simp [← hai, hab.symm, hb]
    obtain ⟨σ, hf, hne⟩ := cannot_swap hbt
    exact hne (fixed σ hf).2
  · have hat : a ∉ t := by
      change a ∉ insert i s
      simp [hai, ha]
    obtain ⟨σ, hf, hne⟩ := cannot_swap hat
    exact hne (fixed σ hf).1

private theorem model_no_product : ∃ a b : Model, ¬ ∃ c : Model, ∀ p : Model, member p c ↔
    ∃ x y, member x a ∧ member y b ∧ IsOrderedPair member x y p := by
  obtain ⟨atoms, hatoms⟩ := model_all_atoms
  refine ⟨atoms, atoms, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨s, hs⟩ := c.property
  obtain ⟨a, ha⟩ := fresh_nat s
  obtain ⟨b, hb⟩ := fresh_nat (insert a s)
  have hbs : b ∉ s := fun h => hb (Finset.mem_insert_of_mem h)
  have hab : a ≠ b := fun e => hb (e ▸ Finset.mem_insert_self a s)
  obtain ⟨x, hx⟩ := model_pair (modelAtom a) (modelAtom a)
  obtain ⟨y, hy⟩ := model_pair (modelAtom a) (modelAtom b)
  obtain ⟨p, hp⟩ := model_pair x y
  have hpair : IsOrderedPair member (modelAtom a) (modelAtom b) p := ⟨x, y, hx, hy, hp⟩
  have hmem : member p c := (hc p).mpr
    ⟨modelAtom a, modelAtom b, hatoms a, hatoms b, hpair⟩
  exact ordered_pair_requires_two_names ha hbs hab hpair (hs.2.2 _ (.direct hmem)).1

end OMA.S_mo_185143

open OMA.S_mo_185143 in
theorem OMA.solution : type_of% @OMA.S_mo_185143.main := by
  refine ⟨Model, member, ?_⟩
  exact ⟨fun _ _ => model_ext, model_empty, model_pair, model_union, model_replacement,
    model_no_product⟩
