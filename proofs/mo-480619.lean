import OMAStatements.S_mo_480619
import Mathlib

namespace OMA.S_mo_480619

universe u

open Cardinal Set Function

private abbrev SmallSets (κ : Cardinal.{u}) (A : Type u) :=
  {s : Set A // #s ≤ κ}

private theorem index_card (κ : Cardinal.{u}) : #(Index κ) = κ :=
  Cardinal.mk_ord_toType κ

private theorem index_Iio_card_lt {κ : Cardinal.{u}} (a : Index κ) : #(Iio a) < κ := by
  simpa [Index] using Cardinal.mk_Iio_lt a (by simp [Index])

private theorem index_Iic_card_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (a : Index κ) :
    #(Iic a) < κ := by
  simpa [Index] using Cardinal.mk_Iic_lt a (by simp [Index]) (by simpa [Index] using hκ)

private theorem smallSets_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hpow : (2 : Cardinal.{u}) ^ κ = Order.succ κ) {A : Type u} (hA : #A ≤ Order.succ κ) :
    #(SmallSets κ A) ≤ Order.succ κ := by
  classical
  have he (s : SmallSets κ A) : Nonempty (s.val ↪ Index κ) :=
    (Cardinal.le_def _ _).1 (by rw [index_card]; exact s.property)
  let emb (s : SmallSets κ A) : s.val ↪ Index κ := Classical.choice (he s)
  let enumerate (s : SmallSets κ A) (i : Index κ) : Option A :=
    (Function.partialInv (emb s) i).map Subtype.val
  have hmem (s : SmallSets κ A) (x : A) : x ∈ s.val ↔ ∃ i, enumerate s i = some x := by
    constructor
    · intro hx
      refine ⟨emb s ⟨x, hx⟩, ?_⟩
      dsimp only [enumerate]
      rw [Function.partialInv_left (emb s).injective]
      rfl
    · rintro ⟨i, hi⟩
      cases h : Function.partialInv (emb s) i with
      | none => simp [enumerate, h] at hi
      | some y =>
        have hy : y.val = x := by simpa [enumerate, h] using hi
        exact hy ▸ y.property
  have hinj : Injective enumerate := by
    intro s t h
    apply Subtype.ext
    ext x
    rw [hmem s, hmem t, h]
  have hμ : ℵ₀ ≤ Order.succ κ := hκ.trans (Order.le_succ _)
  have hOption : #(Option A) ≤ Order.succ κ := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_le_of_le hμ hA (Cardinal.one_le_aleph0.trans hμ)
  calc
    #(SmallSets κ A) ≤ #(Index κ → Option A) := Cardinal.mk_le_of_injective hinj
    _ = #(Option A) ^ κ := by rw [← Cardinal.power_def, index_card]
    _ ≤ (Order.succ κ) ^ κ := Cardinal.power_le_power_right hOption
    _ = Order.succ κ := by
      rw [← hpow, ← Cardinal.power_mul, Cardinal.mul_eq_self hκ]

private theorem tree_nodes_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (t : Tree κ) :
    #t.nodes ≤ κ := by
  let f (x : t.nodes) : Iic t.lastLevel × Index κ :=
    (⟨x.val.1, t.levels _ x.property⟩, x.val.2)
  have hf : Injective f := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z => z.1.val) h)
      (congrArg (fun z : Iic t.lastLevel × Index κ => z.2) h)
  have hlevel : #(Iic t.lastLevel) ≤ κ :=
    Order.lt_succ_iff.mp (index_Iic_card_lt (hκ.trans (Order.le_succ _)) _)
  calc
    #t.nodes ≤ #(Iic t.lastLevel × Index κ) := Cardinal.mk_le_of_injective hf
    _ = #(Iic t.lastLevel) * κ := by rw [← Cardinal.mul_def, index_card]
    _ ≤ κ := Cardinal.mul_le_of_le hκ hlevel le_rfl

private theorem tree_below_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (t : Tree κ) :
    #t.below ≤ κ := by
  let f (x : t.below) : t.nodes × t.nodes :=
    (⟨x.val.1, (t.below_levels x.property).1⟩, ⟨x.val.2, (t.below_levels x.property).2.1⟩)
  have hf : Injective f := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)
  calc
    #t.below ≤ #(t.nodes × t.nodes) := Cardinal.mk_le_of_injective hf
    _ = #t.nodes * #t.nodes := (Cardinal.mul_def _ _).symm
    _ ≤ κ := Cardinal.mul_le_of_le hκ (tree_nodes_card hκ t) (tree_nodes_card hκ t)

private theorem tree_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hpow : (2 : Cardinal.{u}) ^ κ = Order.succ κ) :
    #(Tree κ) ≤ Order.succ κ := by
  let μ := Order.succ κ
  have hκμ : κ ≤ μ := Order.le_succ _
  have hμ := hκ.trans hκμ
  have hnode : #(Node κ) ≤ μ := by
    rw [Node, ← Cardinal.mul_def, index_card, index_card]
    exact Cardinal.mul_le_of_le hμ le_rfl hκμ
  have hpair : #(Node κ × Node κ) ≤ μ := by
    rw [← Cardinal.mul_def]
    exact Cardinal.mul_le_of_le hμ hnode hnode
  let f (t : Tree κ) :
      Index μ × SmallSets κ (Node κ) × SmallSets κ (Node κ × Node κ) :=
    (t.lastLevel, ⟨t.nodes, tree_nodes_card hκ t⟩, ⟨t.below, tree_below_card hκ t⟩)
  have hf : Injective f := by
    intro t v hv
    have hlevel : t.lastLevel = v.lastLevel := congrArg Prod.fst hv
    have hnodes : t.nodes = v.nodes := congrArg (fun z => z.2.1.val) hv
    have hbelow : t.below = v.below := congrArg (fun z => z.2.2.val) hv
    cases t
    cases v
    cases hlevel
    cases hnodes
    cases hbelow
    rfl
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [← Cardinal.mul_def, ← Cardinal.mul_def, index_card]
  exact Cardinal.mul_le_of_le hμ le_rfl
    (Cardinal.mul_le_of_le hμ (smallSets_card hκ hpow hnode) (smallSets_card hκ hpow hpair))

private theorem strictly_bounded {A : Type u} [LinearOrder A] (s : Set A)
    (hs : #s < Order.cof A) : ∃ a, ∀ b ∈ s, b < a :=
  not_isCofinal_iff.mp fun h => (Order.cof_le h).not_gt hs

private theorem club_closed_under {τ : Cardinal.{u}} (hτ : τ.IsRegular) (hω : ℵ₀ < τ)
    (s : Index τ → Index τ) : IsClub {j | ∀ i < j, s i < j} := by
  classical
  have hcof : Order.cof (Index τ) = τ := (Ordinal.cof_toType _).trans hτ.cof_ord
  have step_exists (a : Index τ) : ∃ b, a < b ∧ ∀ i ≤ a, s i < b := by
    have hsmall : #(insert a (s '' Iic a) : Set (Index τ)) < τ := by
      refine Cardinal.mk_insert_le.trans_lt (Cardinal.add_one_lt_of_lt hτ.1 ?_)
      exact Cardinal.mk_image_le.trans_lt (index_Iic_card_lt hτ.1 a)
    have hsmall' : #(insert a (s '' Iic a) : Set (Index τ)) < Order.cof (Index τ) := by
      rw [hcof]
      exact hsmall
    obtain ⟨b, hb⟩ := strictly_bounded _ hsmall'
    exact ⟨b, hb _ (mem_insert _ _), fun i hi => hb _ (mem_insert_of_mem _ ⟨i, hi, rfl⟩)⟩
  choose step hstep using step_exists
  refine ⟨?_, ?_⟩
  · intro T hT _ _ j hj i hij
    have hex : ∃ b ∈ T, i < b := by
      by_contra! h
      exact hij.not_ge (hj.2 h)
    obtain ⟨b, hb, hib⟩ := hex
    exact (hT hb i hib).trans_le (hj.1 hb)
  · intro a
    let seq : ℕ → Index τ := Nat.rec a fun _ last => step last
    have hseq : #(range seq) < Order.cof (Index τ) := by
      rw [hcof]
      have hcount : #(range seq) ≤ ℵ₀ := by
        simpa only [Cardinal.lift_id'.{0, u}, Cardinal.mk_nat, Cardinal.lift_aleph0] using
          (Cardinal.mk_range_le_lift (f := seq))
      exact hcount.trans_lt hω
    obtain ⟨b, hb⟩ := strictly_bounded _ hseq
    have hB : (upperBounds (range seq)).Nonempty := ⟨b, fun x hx => (hb x hx).le⟩
    let wf : WellFounded ((· < ·) : Index τ → Index τ → Prop) := wellFounded_lt
    let j := wf.min _ hB
    have hj : IsLUB (range seq) j :=
      ⟨wf.min_mem _ hB, fun _ ht => wf.min_le ht⟩
    have hle (n : ℕ) : seq n ≤ j := hj.1 (mem_range_self n)
    refine ⟨j, ?_, hle 0⟩
    intro i hi
    have hex : ∃ n : ℕ, i < seq n := by
      apply Classical.byContradiction
      intro hn
      apply hi.not_ge
      apply hj.2
      rintro _ ⟨n, rfl⟩
      exact le_of_not_gt (fun h => hn ⟨n, h⟩)
    obtain ⟨n, hn⟩ := hex
    exact ((hstep (seq n)).2 i hn.le).trans_le (hle (n + 1))

private theorem tree_initial_self {κ : Cardinal.{u}} (t : Tree κ) :
    t.IsInitialSegment t := by
  refine ⟨le_rfl, fun x => ⟨fun hx => ⟨hx, t.levels x hx⟩, And.left⟩, fun x y => ?_⟩
  refine ⟨fun h => ?_, And.left⟩
  exact ⟨h, t.levels x (t.below_levels h).1, t.levels y (t.below_levels h).2.1⟩

private theorem extension_same_tree {κ lam : Cardinal.{u}} {p q : Condition κ lam}
    (ht : p.tree = q.tree)
    (h : ∀ x y, y ∈ p.labels x → y ∈ q.labels x) : q ≤ p := by
  refine ⟨ht ▸ tree_initial_self p.tree, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := (p.labels.mem_dom x).1 hx
    exact (q.labels.mem_dom x).2 ⟨y, h x y hy⟩
  · intro x y z hy hz
    rw [if_pos (congrArg Tree.lastLevel ht)]
    exact Part.mem_unique (h x y hy) hz

/-- The union of agreeing labels gives a lower bound with the same tree. -/
private theorem compatible_same_tree {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {p q : Condition κ lam} (ht : p.tree = q.tree)
    (agree : ∀ x y z, y ∈ p.labels x → z ∈ q.labels x → y = z) :
    ∃ r : Condition κ lam, r ≤ p ∧ r ≤ q := by
  classical
  let g : PFun (Index lam) (Index κ) := fun x =>
    if x ∈ p.labels.Dom then p.labels x else q.labels x
  have hg (x : Index lam) (y : Index κ) :
      y ∈ g x ↔ y ∈ p.labels x ∨ y ∈ q.labels x := by
    dsimp only [g]
    split_ifs with hx
    · refine ⟨Or.inl, ?_⟩
      rintro (hy | hy)
      · exact hy
      · obtain ⟨z, hz⟩ := (p.labels.mem_dom x).1 hx
        exact agree x z y hz hy ▸ hz
    · have hy : y ∉ p.labels x := fun hy => hx ((p.labels.mem_dom x).2 ⟨y, hy⟩)
      simp [hy]
  have hd : g.Dom = p.labels.Dom ∪ q.labels.Dom := by
    ext x
    simp only [Set.mem_union, PFun.mem_dom, hg, exists_or]
  have hdκ : #g.Dom = κ := by
    rw [hd]
    apply le_antisymm
    · exact (Cardinal.mk_union_le _ _).trans (by
        rw [p.dom_card, q.dom_card, Cardinal.add_eq_left hκ le_rfl])
    · exact p.dom_card.ge.trans (Cardinal.mk_le_mk_of_subset Set.subset_union_left)
  have hr : g.ran = p.tree.top := by
    have hqr : q.labels.ran = p.tree.top := q.ran_eq_top.trans (congrArg Tree.top ht).symm
    have hrg : g.ran = p.labels.ran ∪ q.labels.ran := by
      ext y
      change (∃ x, y ∈ g x) ↔ (∃ x, y ∈ p.labels x) ∨ (∃ x, y ∈ q.labels x)
      simp only [hg, exists_or]
    rw [hrg, p.ran_eq_top, hqr, union_self]
  refine ⟨⟨p.tree, g, hdκ, hr⟩, extension_same_tree rfl ?_, extension_same_tree ht.symm ?_⟩
  · exact fun x y hy => (hg x y).2 (Or.inl hy)
  · exact fun x y hy => (hg x y).2 (Or.inr hy)

private abbrev SequenceIndex (κ : Cardinal.{u}) := Index (Order.succ (Order.succ κ))

private abbrev CodesAt {κ : Cardinal.{u}} (b : SequenceIndex κ) :=
  Tree κ × SmallSets κ (Iio b × Index κ)

private abbrev Codes (κ : Cardinal.{u}) := Σ b : SequenceIndex κ, CodesAt (κ := κ) b

private theorem codesAt_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hpow : (2 : Cardinal.{u}) ^ κ = Order.succ κ) (b : SequenceIndex κ) :
    #(CodesAt (κ := κ) b) ≤ Order.succ κ := by
  have hκμ : κ ≤ Order.succ κ := Order.le_succ _
  have hμ := hκ.trans hκμ
  have hsmall : #(Iio b × Index κ) ≤ Order.succ κ := by
    rw [← Cardinal.mul_def, index_card]
    exact Cardinal.mul_le_of_le hμ (Order.lt_succ_iff.mp (index_Iio_card_lt b)) hκμ
  rw [CodesAt, ← Cardinal.mul_def]
  exact Cardinal.mul_le_of_le hμ (tree_card hκ hpow) (smallSets_card hκ hpow hsmall)

private theorem codes_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hpow : (2 : Cardinal.{u}) ^ κ = Order.succ κ) :
    #(Codes κ) ≤ Order.succ (Order.succ κ) := by
  let μ := Order.succ κ
  let τ := Order.succ μ
  have hμτ : μ ≤ τ := Order.le_succ _
  have hτ : ℵ₀ ≤ τ := hκ.trans ((Order.le_succ κ).trans hμτ)
  rw [Codes, Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
  rw [index_card]
  exact Cardinal.mul_le_of_le hτ le_rfl (ciSup_le' fun b => (codesAt_card hκ hpow b).trans hμτ)

/-- The graph on the relabelled domain below the cutoff. -/
private def graphAt {κ lam : Cardinal.{u}} (p : Condition κ lam)
    (encode : Index lam → SequenceIndex κ) (b : SequenceIndex κ) :
    SmallSets κ (Iio b × Index κ) :=
  ⟨range (fun x : {x : p.labels.Dom // encode x.val < b} =>
    (⟨encode x.val.val, x.property⟩, p.labels.asSubtype x.val)),
    Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le _).trans_eq p.dom_card)⟩

private theorem code_agreement {κ lam : Cardinal.{u}} {p q : Condition κ lam}
    {encode : Index lam → SequenceIndex κ} {b b' : SequenceIndex κ}
    (hinj : ∀ x ∈ p.labels.Dom, ∀ y ∈ q.labels.Dom, encode x = encode y → x = y)
    (hcodes : (⟨b, p.tree, graphAt p encode b⟩ : Codes κ) = ⟨b', q.tree, graphAt q encode b'⟩)
    (hcut : ∀ x ∈ p.labels.Dom, x ∈ q.labels.Dom → encode x < b') :
    p.tree = q.tree ∧ ∀ x y z, y ∈ p.labels x → z ∈ q.labels x → y = z := by
  have hb : b = b' := congrArg Sigma.fst hcodes
  subst b'
  have hlocal : (p.tree, graphAt p encode b) = (q.tree, graphAt q encode b) :=
    eq_of_heq (Sigma.mk.inj_iff.mp hcodes).2
  refine ⟨congrArg Prod.fst hlocal, ?_⟩
  have hgraphs : (graphAt p encode b).val = (graphAt q encode b).val :=
    congrArg (fun pair => pair.2.val) hlocal
  intro x y z hy hz
  have hx : x ∈ p.labels.Dom := (p.labels.mem_dom x).2 ⟨y, hy⟩
  have hx' : x ∈ q.labels.Dom := (q.labels.mem_dom x).2 ⟨z, hz⟩
  have hxb := hcut x hx hx'
  have hr : ((⟨encode x, hxb⟩ : Iio b), z) ∈ (graphAt q encode b).val :=
    ⟨⟨⟨x, hx'⟩, hxb⟩, Prod.ext rfl (PFun.asSubtype_eq_of_mem hz hx')⟩
  rw [← hgraphs] at hr
  rcases hr with ⟨⟨⟨w, hw⟩, hwb⟩, eqPair⟩
  have hwx : w = x := hinj w hw x hx' (congrArg (fun v => v.1.val) eqPair)
  subst w
  exact (PFun.asSubtype_eq_of_mem hy hx).symm.trans (congrArg Prod.snd eqPair)

private theorem stationarity {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hpow : (2 : Cardinal.{u}) ^ κ = Order.succ κ) :
    StationaryLinked (Order.succ κ) (Condition κ lam) := by
  classical
  let μ := Order.succ κ
  let τ := Order.succ μ
  let I := SequenceIndex κ
  have hκμ : κ < μ := Order.lt_succ _
  have hμτ : μ < τ := Order.lt_succ _
  have hω : ℵ₀ < μ := hκ.trans_lt hκμ
  have hτ : τ.IsRegular := Cardinal.isRegular_succ hω.le
  have hcof : Order.cof I = τ := (Ordinal.cof_toType _).trans hτ.cof_ord
  have hI : #I = τ := index_card τ
  have : Nonempty I := Cardinal.mk_ne_zero_iff.mp (by
    rw [hI]
    exact ((Cardinal.aleph0_pos.trans hω).trans hμτ).ne')
  let : OrderBot I := WellFoundedLT.toOrderBot I
  intro p
  let W : Set (Index lam) := ⋃ i : I, (p i).labels.Dom
  have hW : #W ≤ τ := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    rw [hI]
    exact Cardinal.mul_le_of_le hτ.1 le_rfl (ciSup_le' fun i => ((p i).dom_card).le.trans
      (hκμ.trans hμτ).le)
  have hmemW (i : I) : (p i).labels.Dom ⊆ W :=
    subset_iUnion (fun j : I => (p j).labels.Dom) i
  obtain ⟨e⟩ := (Cardinal.le_def W I).1 (by rwa [hI])
  let encode (x : Index lam) : I := if hx : x ∈ W then e ⟨x, hx⟩ else ⊥
  have hencode : Set.InjOn encode W := by
    intro x hx y hy h
    have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      simpa only [encode, dif_pos hx, dif_pos hy] using h
    exact congrArg (fun z : W => z.val) (e.injective heq)
  let D (i : I) : Set I := encode '' (p i).labels.Dom
  have hD (i : I) : #(D i) ≤ κ := Cardinal.mk_image_le.trans_eq (p i).dom_card
  obtain ⟨E⟩ := (Cardinal.le_def (Codes κ) I).1 (by rw [hI]; exact codes_card hκ hpow)
  let codesAtIndex (b : I) : Set I := range fun c : CodesAt (κ := κ) b => E ⟨b, c⟩
  have bound_exists (i : I) : ∃ j : I, (∀ x ∈ D i, x < j) ∧
      ∀ c : CodesAt (κ := κ) i, E ⟨i, c⟩ < j := by
    have hsmall : #(D i ∪ codesAtIndex i : Set I) < Order.cof I := by
      rw [hcof]
      refine (Cardinal.mk_union_le _ _).trans_lt (?_ : _ < τ)
      exact (Cardinal.add_le_of_le hω.le ((hD i).trans hκμ.le)
        (Cardinal.mk_range_le.trans (codesAt_card hκ hpow i))).trans_lt hμτ
    obtain ⟨j, hj⟩ := strictly_bounded _ hsmall
    exact ⟨j, fun x hx => hj _ (Or.inl hx), fun c => hj _ (Or.inr (mem_range_self c))⟩
  choose bound hbound using bound_exists
  let C : Set I := {j | ∀ i < j, bound i < j}
  have hC : IsClub C := club_closed_under hτ (hω.trans hμτ) bound
  have cutoff_exists (i : I) (hi : Order.cof (Iio i) = μ) :
      ∃ b : Iio i, ∀ x ∈ D i, x < i → x < b.val := by
    let S : Set (Iio i) := {x | x.val ∈ D i}
    have hS : #S ≤ κ := by
      refine (Cardinal.mk_le_of_injective (f := fun x : S => (⟨x.val.val, x.property⟩ : D i))
        ?_).trans (hD i)
      intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : D i => z.val) h))
    obtain ⟨b, hb⟩ := strictly_bounded S (by rw [hi]; exact hS.trans_lt hκμ)
    exact ⟨b, fun x hx hxi => hb ⟨x, hxi⟩ hx⟩
  choose cutoff hcutoff using cutoff_exists
  let code (i : I) (hi : Order.cof (Iio i) = μ) : Codes κ :=
    ⟨(cutoff i hi).val, (p i).tree, graphAt (p i) encode (cutoff i hi).val⟩
  let r (i : I) : I :=
    if hi : i ∈ C ∧ Order.cof (Iio i) = μ then E (code i hi.2) else ⊥
  refine ⟨r, ?_, C, hC, ?_⟩
  · intro i hi
    dsimp only [r]
    by_cases hm : i ∈ C ∧ Order.cof (Iio i) = μ
    · rw [dif_pos hm]
      exact ((hbound (cutoff i hm.2).val).2 (code i hm.2).2).trans
        (hm.1 _ (cutoff i hm.2).property)
    · rw [dif_neg hm]
      obtain ⟨j, hj⟩ := hi
      exact bot_le.trans_lt hj
  · have ordered (i j : I) (hij : i < j) (hi : i ∈ C) (hj : j ∈ C)
        (hci : Order.cof (Iio i) = μ) (hcj : Order.cof (Iio j) = μ) (he : r i = r j) :
        ∃ q : Condition κ lam, q ≤ p i ∧ q ≤ p j := by
      have he' : code i hci = code j hcj := by
        apply E.injective
        simpa only [r, dif_pos (And.intro hi hci), dif_pos (And.intro hj hcj)] using he
      have hshared (x : Index lam) (hx : x ∈ (p i).labels.Dom) (hy : x ∈ (p j).labels.Dom) :
          encode x < (cutoff j hcj).val := by
        have hxi : encode x ∈ D i := ⟨x, hx, rfl⟩
        have hxj : encode x ∈ D j := ⟨x, hy, rfl⟩
        exact hcutoff j hcj _ hxj (((hbound i).1 _ hxi).trans (hj i hij))
      obtain ⟨ht, ha⟩ := code_agreement
        (fun x hx y hy h => hencode (hmemW i hx) (hmemW j hy) h) he' hshared
      exact compatible_same_tree hκ ht ha
    intro i j hi hj hci hcj he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ordered i j hij hi hj hci hcj he
    · exact compatible_same_tree (p := p i) (q := p i) hκ rfl (fun _ _ _ => Part.mem_unique)
    · obtain ⟨q, hqj, hqi⟩ := ordered j i hji hj hi hcj hci he.symm
      exact ⟨q, hqi, hqj⟩

end OMA.S_mo_480619

theorem OMA.solution : type_of% @OMA.S_mo_480619.main := by
  intro α lam _ hpow _ _
  rw [← Cardinal.succ_aleph]
  exact OMA.S_mo_480619.stationarity (Cardinal.aleph0_le_aleph α)
    (hpow.trans (Cardinal.succ_aleph α).symm)
