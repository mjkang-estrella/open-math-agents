import OMAStatements.S_mo_72130

namespace OMA.S_mo_72130

universe u

open Cardinal Set Function

private structure Record {I L : Type u} (f : I → L) where
  index : I
  bit : Bool

section ComparisonTree

variable {I L : Type u} [LinearOrder I] [LinearOrder L] (f : I → L)

/-- A record fixes comparisons before its index, and carries one bit at its index. -/
private def Matches (a : Record f) (x : L) : Prop :=
  (∀ i < a.index, f i < f a.index ↔ f i < x) ∧ (a.bit = true ↔ f a.index < x)

private def Before (a b : Record f) : Prop :=
  a.index < b.index ∧ Matches f a (f b.index)

private theorem extend_matches {a b : Record f} {x : L} (hab : Before f a b)
    (hb : Matches f b x) : Matches f a x :=
  ⟨fun i hi => (hab.2.1 i hi).trans (hb.1 i (hi.trans hab.1)),
    hab.2.2.trans (hb.1 _ hab.1)⟩

private instance recordOrder : PartialOrder (Record f) where
  le a b := a = b ∨ Before f a b
  lt := Before f
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr ⟨hab.1.trans hbc.1, extend_matches f hab hbc.2⟩
  le_antisymm a b hab hba := by
    rcases hab with h | hab
    · exact h
    rcases hba with h | hba
    · exact h.symm
    exact (lt_asymm hab.1 hba.1).elim
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact (lt_irrefl _ h.1)
      · exact lt_asymm h.1 h'.1
    · rintro ⟨h | h, hn⟩
      · exact (hn (Or.inl h.symm)).elim
      · exact h

private theorem matching_before {a b : Record f} {x : L}
    (ha : Matches f a x) (hb : Matches f b x) (h : a.index < b.index) :
    Before f a b :=
  ⟨h, fun i hi => (ha.1 i hi).trans (hb.1 i (hi.trans h)).symm,
    ha.2.trans (hb.1 _ h).symm⟩

private theorem matching_index_injective {a b : Record f} {x : L}
    (ha : Matches f a x) (hb : Matches f b x) (h : a.index = b.index) : a = b := by
  cases a with
  | mk i sa =>
    cases b with
    | mk j sb =>
      change i = j at h
      subst j
      have hbit : sa = true ↔ sb = true := ha.2.trans hb.2.symm
      cases sa <;> cases sb <;> simp_all

private theorem recordWellOrder [WellFoundedLT I] {s : Set (Record f)} {x : L}
    (hs : ∀ a ∈ s, Matches f a x) : IsWellOrder s (· < ·) := by
  let e : (· < · : s → s → Prop) ↪r (· < · : I → I → Prop) :=
    { toFun := fun a => a.val.index
      inj' := fun a b h => Subtype.ext (matching_index_injective f (hs a a.2) (hs b b.2) h)
      map_rel_iff' := fun {a b} => ⟨fun h => matching_before f (hs a a.2) (hs b b.2) h,
        fun h => h.1⟩ }
  exact e.isWellOrder

private theorem recordTree [WellFoundedLT I] : IsOrderTree (Record f) :=
  fun a => recordWellOrder f (x := f a.index) (fun _ hb => hb.2)

private theorem pivot {p a x y : L} (h : ¬ (p < x ↔ p < y)) (ha : a < x ↔ a < y) :
    a < p ↔ a < x := by
  rcases le_total x y with hxy | hyx
  · have hx : x ≤ p := le_of_not_gt fun hx =>
      h ⟨fun _ => hx.trans_le hxy, fun _ => hx⟩
    have hy : p < y := by
      by_contra! hy
      exact h ⟨fun hx => (not_lt_of_ge (hxy.trans hy) hx).elim,
        fun hy' => (not_lt_of_ge hy hy').elim⟩
    exact ⟨fun hap => ha.mpr (hap.trans hy), fun hax => hax.trans_le hx⟩
  · have hy : y ≤ p := le_of_not_gt fun hy =>
      h ⟨fun _ => hy, fun _ => hy.trans_le hyx⟩
    have hx : p < x := by
      by_contra! hx
      exact h ⟨fun hx' => (not_lt_of_ge hx hx').elim,
        fun hy => (not_lt_of_ge (hyx.trans hx) hy).elim⟩
    exact ⟨fun hap => hap.trans hx, fun hax => (ha.mp hax).trans_le hy⟩

private noncomputable def atPoint (i : I) (x : L) : Record f := by
  classical
  exact ⟨i, decide (f i < x)⟩

private theorem atPoint_matches (i : I) (x : L)
    (h : ∀ j < i, f j < f i ↔ f j < x) : Matches f (atPoint f i x) x := by
  classical
  exact ⟨h, by simp [atPoint]⟩

private theorem atPoint_no_match {i : I} {x y : L} (h : ¬ (f i < x ↔ f i < y)) :
    ¬ Matches f (atPoint f i x) y := by
  classical
  intro hm
  exact h (by simpa [atPoint] using hm.2)

private def pointChain (x : L) : Set (Record f) := {a | Matches f a x}

private theorem pointChain_max [WellFoundedLT I] (x : L) :
    IsMaxChain (· ≤ ·) (pointChain f x) := by
  classical
  constructor
  · intro a ha b hb hne
    rcases lt_trichotomy a.index b.index with h | h | h
    · exact Or.inl (Or.inr (matching_before f ha hb h))
    · exact (hne (matching_index_injective f ha hb h)).elim
    · exact Or.inr (Or.inr (matching_before f hb ha h))
  · intro s hs hsub
    refine Set.Subset.antisymm hsub ?_
    intro a ha
    by_contra hna
    change ¬ Matches f a x at hna
    have incomparable {b : Record f} (hb : Matches f b x) (hn : ¬ b ≤ a) : False := by
      have hn' : ¬ a ≤ b := by
        rintro (rfl | h)
        · exact hna hb
        · exact hna (extend_matches f h hb)
      exact (hs ha (hsub hb) (fun h => hn' (Or.inl h))).elim hn' hn
    by_cases hdiff : ∃ i < a.index, ¬ (f i < f a.index ↔ f i < x)
    · obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := I)).has_min
        {i | i < a.index ∧ ¬ (f i < f a.index ↔ f i < x)}
        (by simpa only [Set.Nonempty, mem_ofPred_eq] using hdiff)
      have prefix_agrees (j : I) (hj : j < i) : f j < f a.index ↔ f j < x := by
        by_contra hn
        exact hmin j ⟨hj.trans hi.1, hn⟩ hj
      have hb : Matches f (atPoint f i x) x := atPoint_matches f i x fun j hj =>
        (pivot hi.2 (prefix_agrees j hj)).trans (prefix_agrees j hj)
      refine incomparable hb ?_
      rintro (heq | h)
      · exact (ne_of_lt hi.1) (congrArg Record.index heq)
      · exact atPoint_no_match f (x := x) (y := f a.index) (not_congr Iff.comm |>.mp hi.2) h.2
    · have hb : Matches f (atPoint f a.index x) x := atPoint_matches f a.index x fun j hj =>
        not_not.mp (fun hn => hdiff ⟨j, hj, hn⟩)
      refine incomparable hb ?_
      rintro (heq | h)
      · exact hna (heq ▸ hb)
      · exact lt_irrefl a.index h.1

private theorem same_chain_same_comparisons [WellFoundedLT I] {x y : L}
    (hxy : pointChain f x = pointChain f y) (i : I) : f i < x ↔ f i < y := by
  classical
  by_contra hn
  obtain ⟨j, hj, hmin⟩ := (wellFounded_lt (α := I)).has_min
    {k | ¬ (f k < x ↔ f k < y)} ⟨i, hn⟩
  have hmatch : Matches f (atPoint f j x) x := atPoint_matches f j x fun k hk =>
    pivot hj (not_not.mp (fun hn => hmin k hn hk))
  exact atPoint_no_match f hj (show atPoint f j x ∈ pointChain f y from hxy ▸ hmatch)

private def OrderedBranches (T : Type u) [PartialOrder T] : Type u :=
  {s : Set T // IsMaxChain (· ≤ ·) s ∧ IsWellOrder s (· < ·)}

private def pointBranch [WellFoundedLT I] (x : L) : OrderedBranches (Record f) :=
  ⟨pointChain f x, pointChain_max f x, recordWellOrder f (fun _ h => h)⟩

private theorem points_embed [WellFoundedLT I] [TopologicalSpace L] [OrderTopology L]
    {D : Set L} (hD : Dense D) (hf : Set.range f = D) :
    Nonempty (L ↪ OrderedBranches (Record f) × Bool) := by
  classical
  let hasEarlier (x : L) := ∃ y < x, pointChain f y = pointChain f x
  let code (x : L) := (pointBranch f x, decide (hasEarlier x))
  refine ⟨⟨code, ?_⟩⟩
  have noThree (a b c : L) (hab : a < b) (hbc : b < c)
      (hac : pointChain f a = pointChain f c) : False := by
    rcases hD.inter_open_nonempty (Ioo a c) isOpen_Ioo ⟨b, hab, hbc⟩ with ⟨p, hp, hpD⟩
    rw [← hf] at hpD
    obtain ⟨i, rfl⟩ := hpD
    exact (not_lt_of_ge hp.1.le) ((same_chain_same_comparisons f hac i).mpr hp.2)
  have strictDistinct : ∀ {x y : L}, x < y → code x ≠ code y := by
    intro x y hlt heq
    have hchain : pointChain f x = pointChain f y :=
      congrArg (fun p => p.1.val) heq
    have hy : hasEarlier y := ⟨x, hlt, hchain⟩
    have hx : hasEarlier x := by
      have h := congrArg Prod.snd heq
      change decide (hasEarlier x) = decide (hasEarlier y) at h
      simpa [hy] using h
    obtain ⟨z, hz, hzx⟩ := hx
    exact noThree z x y hz hlt (hzx.trans hchain)
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hlt
  · exact (strictDistinct hlt h).elim
  · exact heq
  · exact (strictDistinct hlt h.symm).elim

end ComparisonTree

section CountingBranches

variable {T : Type u} [PartialOrder T]

private theorem lower_mem (ht : IsOrderTree T) (b : OrderedBranches T)
    {t p : T} (hpt : p < t) (htb : t ∈ b.val) : p ∈ b.val := by
  have comparable (q : T) (hqb : q ∈ b.val) : p ≤ q ∨ q ≤ p := by
    by_cases he : t = q
    · exact Or.inl (he ▸ hpt.le)
    rcases b.2.1.1 htb hqb he with htq | hqt
    · exact Or.inl (hpt.le.trans htq)
    · have hqt' := lt_of_le_of_ne hqt (Ne.symm he)
      let := ht t
      rcases trichotomous_of (· < · : Set.Iio t → Set.Iio t → Prop)
          ⟨p, hpt⟩ ⟨q, hqt'⟩ with h | h | h
      · exact Or.inl (le_of_lt (show p < q from h))
      · exact Or.inl (le_of_eq (congrArg Subtype.val h))
      · exact Or.inr (le_of_lt (show q < p from h))
  have hi : IsChain (· ≤ ·) (insert p b.val) := by
    intro a ha c hc hne
    rcases mem_insert_iff.mp ha with hap | ha
    · subst a
      exact comparable c ((mem_insert_iff.mp hc).resolve_left (Ne.symm hne))
    · rcases mem_insert_iff.mp hc with hcp | hc
      · subst c
        exact (comparable a ha).symm
      · exact b.2.1.1 ha hc hne
  rw [b.2.1.2 hi (subset_insert p b.val)]
  exact mem_insert p b.val

private def nodeRank (ht : IsOrderTree T) (t : T) : Ordinal.{u} :=
  @Ordinal.type (Set.Iio t) (· < ·) (ht t)

private def branchHeight (b : OrderedBranches T) : Ordinal.{u} :=
  @Ordinal.type b.val (· < ·) b.2.2

private theorem nodeRank_eq_typein (ht : IsOrderTree T) (b : OrderedBranches T) (t : b.val) :
    nodeRank ht t = @Ordinal.typein b.val (· < ·) b.2.2 t := by
  let := b.2.2
  let := ht t.val
  let e : (· < · : Set.Iio t.val → Set.Iio t.val → Prop) ≃r
      Subrel (· < · : b.val → b.val → Prop) (· < t) :=
    { toFun := fun p => ⟨⟨p, lower_mem ht b p.2 t.2⟩, p.2⟩
      invFun := fun p => ⟨p.val.val, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [← Ordinal.type_subrel]
  exact e.ordinalType_congr

private theorem rank_below_height (ht : IsOrderTree T) (b : OrderedBranches T)
    {h : Ordinal.{u}} (hh : h < branchHeight b) : ∃ t : T, nodeRank ht t = h := by
  let := b.2.2
  obtain ⟨t, hte⟩ := Ordinal.typein_surj (· < · : b.val → b.val → Prop) hh
  exact ⟨t, (nodeRank_eq_typein ht b t).trans hte⟩

private theorem branches_embed (ht : IsOrderTree T) (c : Cardinal.{u})
    (bound : ∀ h, #(BranchesOfHeight T h) ≤ c) :
    Nonempty (OrderedBranches T ↪ Option T × c.out) := by
  classical
  let key (h : Ordinal.{u}) : Option T :=
    if hr : ∃ t, nodeRank ht t = h then some (Classical.choose hr) else none
  have key_distinct {a b : OrderedBranches T} (hlt : branchHeight a < branchHeight b) :
      key (branchHeight a) ≠ key (branchHeight b) := by
    have ha := rank_below_height ht b hlt
    intro he
    by_cases hb : ∃ t, nodeRank ht t = branchHeight b
    · have htEq : Classical.choose ha = Classical.choose hb := by
        simpa only [key, dif_pos ha, dif_pos hb, Option.some.injEq] using he
      have heq := (Classical.choose_spec ha).symm.trans
        ((congrArg (nodeRank ht) htEq).trans (Classical.choose_spec hb))
      exact (ne_of_lt hlt) heq
    · simp only [key, dif_pos ha, dif_neg hb, reduceCtorEq] at he
  have chooseEmbedding (h : Ordinal.{u}) : Nonempty (BranchesOfHeight T h ↪ c.out) :=
    (Cardinal.le_def _ _).mp (by simpa only [Cardinal.mk_out] using bound h)
  let atHeight (b : OrderedBranches T) : BranchesOfHeight T (branchHeight b) :=
    ⟨b.val, b.2.1, b.2.2, rfl⟩
  let pick (h : Ordinal.{u}) := Classical.choice (chooseEmbedding h)
  refine ⟨⟨fun b => (key (branchHeight b), pick (branchHeight b) (atHeight b)), ?_⟩⟩
  intro a b he
  have hkey := congrArg Prod.fst he
  have hheight : branchHeight a = branchHeight b := by
    rcases lt_trichotomy (branchHeight a) (branchHeight b) with h | h | h
    · exact (key_distinct h hkey).elim
    · exact h
    · exact (key_distinct h hkey.symm).elim
  have repack (h : Ordinal.{u}) (hb : branchHeight b = h) :
      pick (branchHeight b) (atHeight b) = pick h ⟨b.val, b.2.1, b.2.2, hb⟩ := by
    subst h
    rfl
  have hs := congrArg Prod.snd he
  change pick (branchHeight a) (atHeight a) = pick (branchHeight b) (atHeight b) at hs
  rw [repack (branchHeight a) hheight.symm] at hs
  exact Subtype.ext (congrArg (fun z : BranchesOfHeight T (branchHeight a) => z.val)
    ((pick _).injective hs))

end CountingBranches

private theorem height_le_dedStar {T : Type u} [PartialOrder T] (ht : IsOrderTree T)
    {κ : Cardinal.{u}} (hκ : #T = κ) (h : Ordinal.{u}) : #(BranchesOfHeight T h) ≤ dedStar κ := by
  apply le_csSup
  · refine ⟨2 ^ κ, ?_⟩
    rintro μ ⟨U, _, _, hU, o, rfl⟩
    calc
      #(BranchesOfHeight U o) ≤ #(Set U) := Cardinal.mk_subtype_le _
      _ = 2 ^ κ := by rw [Cardinal.mk_set, hU]
  · exact ⟨T, inferInstance, ht, hκ, h, rfl⟩

private theorem nodes_le_dedStar (κ : Cardinal.{u}) : κ ≤ dedStar κ := by
  classical
  let T := κ.out
  let _ : PartialOrder T :=
    { le := Eq
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ h _ => h }
  have noLT (x y : T) : ¬ x < y := by
    rw [lt_iff_le_not_ge]
    exact fun ⟨h, h'⟩ => h' (Eq.symm h)
  have wellFounded (s : Set T) : WellFounded (· < · : s → s → Prop) :=
    ⟨fun x => Acc.intro x fun y h => (noLT y x h).elim⟩
  have ht : IsOrderTree T := by
    intro t
    exact { wf := wellFounded _, trichotomous := fun p _ _ _ => (noLT p.val t p.2).elim }
  have singleBranch (t : T) : IsMaxChain (· ≤ ·) ({t} : Set T) := by
    refine ⟨IsChain.singleton, fun s hs hsub => Set.Subset.antisymm hsub ?_⟩
    intro x hx
    exact Set.mem_singleton_iff.mpr (by
      by_contra hn
      rcases hs hx (hsub (by simp)) hn with h | h
      · exact hn h
      · exact hn h.symm)
  let singleton (t : T) : BranchesOfHeight T 1 := by
    letI : Unique ({t} : Set T) :=
      ⟨⟨⟨t, by simp⟩⟩, fun x => Subtype.ext (Set.mem_singleton_iff.mp x.2)⟩
    letI : IsWellOrder ({t} : Set T) (· < ·) :=
      { wf := wellFounded _, trichotomous := fun x y _ _ => Subsingleton.elim x y }
    exact ⟨{t}, singleBranch t, inferInstance, Ordinal.type_eq_one_of_unique _⟩
  have hinj : Injective singleton := by
    intro x y h
    simpa only [singleton, Set.singleton_eq_singleton_iff] using congrArg Subtype.val h
  exact (Cardinal.mk_out κ ▸ Cardinal.mk_le_of_injective hinj).trans
    (height_le_dedStar ht (Cardinal.mk_out κ) 1)

private theorem ded_le_dedStar (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) : ded κ ≤ dedStar κ := by
  classical
  apply csSup_le'
  rintro μ ⟨L, _, _, _, D, hD, hDc, rfl⟩
  obtain ⟨indexOrder, wfIndex⟩ := exists_wellFoundedLT D
  let := indexOrder
  let := wfIndex
  let f : D → L := Subtype.val
  have hfr : Set.range f = D := Subtype.range_coe
  have htwo : (2 : Cardinal.{u}) ≤ ℵ₀ := natCast_le_aleph0 (n := 2)
  have hT : #(Record f) = κ := by
    calc
      #(Record f) = #(D × Bool) := Cardinal.mk_congr
        ⟨fun a => (a.index, a.bit), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
      _ = κ * 2 := by simp [Cardinal.mk_prod, hDc]
      _ = κ := Cardinal.mul_eq_left hκ (htwo.trans hκ) (by simp)
  have hc : ℵ₀ ≤ dedStar κ := hκ.trans (nodes_le_dedStar κ)
  obtain ⟨branchEmbedding⟩ := branches_embed (recordTree f) (dedStar κ)
    (height_le_dedStar (recordTree f) hT)
  have hbranches : #(OrderedBranches (Record f)) ≤ dedStar κ := by
    calc
      _ ≤ #(Option (Record f) × (dedStar κ).out) := branchEmbedding.cardinal_le
      _ = κ * dedStar κ := by
        simp [Cardinal.mk_prod, Cardinal.mk_option, hT, Cardinal.add_one_eq hκ]
      _ = dedStar κ := Cardinal.mul_eq_right hc (nodes_le_dedStar κ)
        (ne_of_gt (Cardinal.aleph0_pos.trans_le hκ))
  obtain ⟨pointEmbedding⟩ := points_embed f hD hfr
  calc
    #L ≤ #(OrderedBranches (Record f) × Bool) := pointEmbedding.cardinal_le
    _ = #(OrderedBranches (Record f)) * 2 := by simp [Cardinal.mk_prod]
    _ ≤ dedStar κ * 2 := mul_le_mul_left hbranches _
    _ = dedStar κ := Cardinal.mul_eq_left hc (htwo.trans hc) (by simp)

end OMA.S_mo_72130

theorem OMA.solution : type_of% @OMA.S_mo_72130.main :=
  fun κ hκ => not_lt_of_ge (OMA.S_mo_72130.ded_le_dedStar κ hκ)
