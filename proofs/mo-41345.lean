import OMAStatements.S_mo_41345

namespace OMA.S_mo_41345

open scoped BigOperators
open Finset

/-! ## Column partitions and their inclusion-exclusion weights -/

private def part (p : Fin 15) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],
    ![0,0,2,3], ![0,1,0,3], ![0,1,2,0], ![0,1,1,3], ![0,1,2,1], ![0,1,2,2],
    ![0,0,2,2], ![0,1,0,1], ![0,1,1,0],
    ![0,1,1,1], ![0,1,0,0], ![0,0,2,0], ![0,0,0,3], ![0,0,0,0]] p

private def partWeight (p : Fin 15) : ℚ :=
  ![1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 2, 2, 2, 2, -6] p

private def constantOn {α : Type*} (p : Fin 15) (f : Fin 4 → α) : Prop :=
  ∀ i j, part p i = part p j → f i = f j

private noncomputable def indicator (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

private instance constantOnDecidable {α : Type*} [DecidableEq α]
    (p : Fin 15) (f : Fin 4 → α) : Decidable (constantOn p f) :=
  inferInstanceAs (Decidable (∀ i j, part p i = part p j → f i = f j))

private theorem indicator_if (P : Prop) [Decidable P] :
    indicator P = if P then 1 else 0 := by
  by_cases h : P <;> simp [indicator, h]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem col_count_fin :
    ∀ f : Fin 4 → Fin 4,
      (if Function.Injective f then (1 : ℚ) else 0) =
        ∑ p : Fin 15, partWeight p * (if constantOn p f then 1 else 0) := by
  decide +kernel

private theorem col_count {α : Type*} [DecidableEq α] (f : Fin 4 → α) :
    indicator (Function.Injective f) =
      ∑ p : Fin 15, partWeight p * indicator (constantOn p f) := by
  classical
  let a (i : Fin 4) : Set.range f := ⟨f i, i, rfl⟩
  have ha : Function.Surjective a := by
    rintro ⟨x, i, rfl⟩
    exact ⟨i, rfl⟩
  let : Fintype (Set.range f) := Fintype.ofFinite _
  obtain ⟨e⟩ : Nonempty (Set.range f ↪ Fin 4) :=
    Function.Embedding.nonempty_of_card_le (Fintype.card_le_of_surjective a ha)
  have he (i j : Fin 4) : e (a i) = e (a j) ↔ f i = f j :=
    e.injective.eq_iff.trans Subtype.ext_iff
  have hi : Function.Injective (fun i => e (a i)) ↔ Function.Injective f := by
    simp only [Function.Injective, he]
  have hp (p : Fin 15) : constantOn p (fun i => e (a i)) ↔ constantOn p f := by
    simp only [constantOn, he]
  simpa only [← indicator_if, hi, hp] using col_count_fin (fun i => e (a i))

/-! ## Expansion over column partitions -/

private theorem indicator_and (P Q : Prop) :
    indicator (P ∧ Q) = indicator P * indicator Q := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [indicator, hp, hq]

private theorem indicator_forall {ι : Type*} [Fintype ι] (P : ι → Prop) :
    indicator (∀ i, P i) = ∏ i, indicator (P i) := by
  classical
  by_cases h : ∀ i, P i
  · simp [indicator, h]
  · rw [indicator, if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [indicator, hi])).symm

private abbrev Array' (n k : ℕ) := Fin 4 → Fin k → Fin n

private def rowOK {n k : ℕ} (A : Array' n k) : Prop :=
  ∀ i, Function.Injective (A i)

private def satisfies {n k : ℕ} (P : Fin k → Fin 15) (A : Array' n k) : Prop :=
  rowOK A ∧ ∀ j, constantOn (P j) (fun i => A i j)

private noncomputable def weightProduct {k : ℕ} (P : Fin k → Fin 15) : ℚ :=
  ∏ j, partWeight (P j)

private theorem card_as_sum {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℚ) = ∑ x, indicator (P x) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, ← indicator_if] using
    (Finset.sum_filter (s := (univ : Finset ι)) P (fun _ => (1 : ℚ)))

private theorem expand_cols (n k : ℕ) :
    ((latinRectangles n k).card : ℚ) =
      ∑ P : Fin k → Fin 15, weightProduct P * (∑ A : Array' n k, indicator (satisfies P A)) := by
  classical
  rw [latinRectangles, card_as_sum]
  simp only [indicator_and, indicator_forall (fun j => Function.Injective _), col_count, Fintype.prod_sum]
  simp only [mul_sum, Finset.prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  apply sum_congr rfl
  intro A _
  rw [satisfies, indicator_and, indicator_forall, weightProduct, rowOK, indicator_forall]
  ring

/-! ## The multinomial count of assignments of partitions to columns -/

private abbrev Fiber {α β : Type*} (f : α → β) (i : β) := {x // f x = i}

private def assignmentCounts {k : ℕ} (P : Fin k → Fin 15) : Counts k :=
  fun p => ⟨Fintype.card (Fiber P p), by
    have h := Fintype.card_le_of_embedding (Function.Embedding.subtype (fun j => P j = p))
    simp only [Fintype.card_fin] at h
    exact Nat.lt_succ_of_le h⟩

private theorem counts_sum {k : ℕ} (P : Fin k → Fin 15) :
    (∑ j, (assignmentCounts P j).val) = k := by
  simpa [assignmentCounts, Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv P)

private def assignedEquiv {α ι : Type*} {B : ι → Type*}
    (f : α → ι) (es : ∀ i, Fiber f i ≃ B i) : α ≃ Σ i, B i :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight es)

private def sigmaFiberFst {ι : Type*} {B : ι → Type*} (i : ι) :
    Fiber (Sigma.fst : (Σ i, B i) → ι) i ≃ B i where
  toFun a := a.property ▸ a.val.2
  invFun b := ⟨⟨i, b⟩, rfl⟩
  left_inv := by rintro ⟨⟨j, b⟩, h⟩; cases h; rfl
  right_inv b := rfl

private def equivFiber {α ι : Type*} {B : ι → Type*} (e : α ≃ Σ i, B i) (i : ι) :
    Fiber (fun a => (e a).1) i ≃ B i :=
  (e.subtypeEquiv (fun _ => Iff.rfl)).trans (sigmaFiberFst i)

private def allAssignedEquiv {α ι : Type*} (B : ι → Type*) :
    (Σ f : α → ι, ∀ i, Fiber f i ≃ B i) ≃ (α ≃ Σ i, B i) where
  toFun x := assignedEquiv x.1 x.2
  invFun e := ⟨fun a => (e a).1, equivFiber e⟩
  left_inv := by
    rintro ⟨f, es⟩
    change ⟨f, equivFiber (assignedEquiv f es)⟩ = (⟨f, es⟩ : Σ f : α → ι, ∀ i, Fiber f i ≃ B i)
    congr 1
    funext i
    apply Equiv.ext
    intro a
    rcases a with ⟨a, ha⟩
    dsimp [equivFiber, assignedEquiv, sigmaFiberFst]
    cases ha
    rfl
  right_inv e := by
    apply Equiv.ext
    intro x
    exact Sigma.ext rfl (by rfl)

private theorem partition_multinomial {k : ℕ} (c : Counts k)
    (hc : (∑ j, (c j).val) = k) :
    (Fintype.card (Fiber assignmentCounts c) : ℚ) =
      (k.factorial : ℚ) / (∏ j : Fin 15, ((c j).val.factorial : ℚ)) := by
  classical
  let B (p : Fin 15) := Fin (c p).val
  let T (P : Fin k → Fin 15) := ∀ i : Fin 15, Fiber P i ≃ B i
  have e : Fin k ≃ Σ i, B i :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, B, hc])
  have hF (P : Fin k → Fin 15) (t : T P) : assignmentCounts P = c := by
    funext p
    exact Fin.ext (by simpa [assignmentCounts, B] using Fintype.card_congr (t p))
  let eqv : (Σ P : Fiber assignmentCounts c, T P.val) ≃
      (Σ P : Fin k → Fin 15, T P) :=
    ⟨fun p => ⟨p.1.val, p.2⟩, fun p => ⟨⟨p.1, hF p.1 p.2⟩, p.2⟩,
      by rintro ⟨⟨P, hP⟩, es⟩; rfl, by rintro ⟨P, es⟩; rfl⟩
  have h1 := Fintype.card_congr (eqv.trans (allAssignedEquiv B))
  rw [Fintype.card_equiv e, Fintype.card_fin, Fintype.card_sigma] at h1
  have h2 (P : Fiber assignmentCounts c) :
      Fintype.card (T P.val) = ∏ j : Fin 15, (c j).val.factorial := by
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro j _
    have h := congrFun P.property j
    have ee : Fiber P.val j ≃ B j :=
      Fintype.equivOfCardEq (by simpa [B, assignmentCounts] using congrArg Fin.val h)
    exact (Fintype.card_equiv ee).trans (congrArg Nat.factorial (congrArg Fin.val h))
  simp_rw [h2, sum_const, nsmul_eq_mul] at h1
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast h1

/-! ## Partial matchings of two sets of block occurrences -/

private abbrev PartialMatch (A B : Type) :=
  Σ a : Finset A, Σ b : Finset B, ({x : A // x ∈ a}) ≃ ({x : B // x ∈ b})

private noncomputable instance partialMatchFintype {A B : Type} [Fintype A] [Fintype B] :
    Fintype (PartialMatch A B) := by
  classical
  unfold PartialMatch
  infer_instance

private theorem match_card_eq {A B : Type} (M : PartialMatch A B) :
    M.1.card = M.2.1.card :=
  Fintype.card_coe M.1 ▸ Fintype.card_coe M.2.1 ▸ Fintype.card_congr M.2.2

private noncomputable def availableLeft {A B C : Type} [Fintype A] (f : A → C)
    (g : B → C) : Finset A := by
  classical
  exact univ.filter fun a => ∃ b, f a = g b

private noncomputable def availableRight {A B C : Type} [Fintype B] (f : A → C)
    (g : B → C) : Finset B := by
  classical
  exact univ.filter fun b => ∃ a, f a = g b

private theorem mem_availableLeft {A B C : Type} [Fintype A] {f : A → C} {g : B → C}
    {a : A} : a ∈ availableLeft f g ↔ ∃ b, f a = g b := by
  classical
  simp [availableLeft]

private theorem mem_availableRight {A B C : Type} [Fintype B] {f : A → C} {g : B → C}
    {b : B} : b ∈ availableRight f g ↔ ∃ a, f a = g b := by
  classical
  simp [availableRight]

private noncomputable def matchMap {A B C : Type} [Fintype A] [Fintype B]
    (f : A → C) (g : B → C) :
    ↑(availableLeft f g) → ↑(availableRight f g) :=
  fun a => ⟨(mem_availableLeft.mp a.property).choose,
    mem_availableRight.mpr ⟨a.val, (mem_availableLeft.mp a.property).choose_spec⟩⟩

private theorem matchMap_spec {A B C : Type} [Fintype A] [Fintype B]
    {f : A → C} {g : B → C} (a : availableLeft f g) :
    f a.val = g (matchMap f g a).val :=
  (mem_availableLeft.mp a.property).choose_spec

private noncomputable def matchByColor {A B C : Type} [Fintype A] [Fintype B]
    (f : A ↪ C) (g : B ↪ C) : PartialMatch A B :=
  ⟨availableLeft f g, availableRight f g, Equiv.ofBijective (matchMap f g) (by
    constructor
    · intro a b h
      apply Subtype.ext
      apply f.injective
      exact (matchMap_spec a).trans ((congrArg (fun x => g x.val) h).trans (matchMap_spec b).symm)
    · intro b
      obtain ⟨a, ha⟩ := mem_availableRight.mp b.property
      let x : availableLeft f g := ⟨a, mem_availableLeft.mpr ⟨b.val, ha⟩⟩
      refine ⟨x, Subtype.ext (g.injective ?_)⟩
      exact (matchMap_spec x).symm.trans ha)⟩

private theorem matchingFiberCard {A B : Type} [Fintype A] [Fintype B]
    (t : ℕ) :
    Fintype.card {M : PartialMatch A B // M.1.card = t} =
      (Fintype.card A).choose t * (Fintype.card B).choose t * t.factorial := by
  classical
  let S (X : Type) [Fintype X] := {s : Finset X // s.card = t}
  let e : {M : PartialMatch A B // M.1.card = t} ≃
      Σ a : S A, Σ b : S B, ((↑a.val : Type) ≃ (↑b.val : Type)) :=
    ⟨fun m => ⟨⟨m.val.1, m.property⟩,
        ⟨m.val.2.1, (match_card_eq m.val).symm.trans m.property⟩, m.val.2.2⟩,
      fun m => ⟨⟨m.1.val, m.2.1.val, m.2.2⟩, m.1.property⟩,
      by rintro ⟨⟨a, b, e⟩, h⟩; rfl, by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, e⟩; rfl⟩
  have hS (X : Type) [Fintype X] : Fintype.card (S X) = (Fintype.card X).choose t := by
    rw [Fintype.card_subtype]
    have he : (univ.filter fun s : Finset X => s.card = t) =
        (univ : Finset X).powersetCard t := by ext s; simp
    rw [he, card_powersetCard, card_univ]
  have h (a : S A) (b : S B) :
      Fintype.card (((↑a.val : Type) ≃ (↑b.val : Type))) = t.factorial := by
    have hA : Fintype.card (↑a.val : Type) = t :=
      (Fintype.card_coe _).trans a.property
    have hB : Fintype.card (↑b.val : Type) = t :=
      (Fintype.card_coe _).trans b.property
    exact (Fintype.card_equiv (Fintype.equivOfCardEq (hA.trans hB.symm))).trans
      (congrArg Nat.factorial hA)
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, h, sum_const, nsmul_eq_mul, card_univ, hS]
  ac_rfl

/-! ## Identifying matched block occurrences -/

private def Joined {A B : Type} (M : PartialMatch A B) (a : A) (b : B) : Prop :=
  ∃ h : a ∈ M.1, (M.2.2 ⟨a, h⟩).val = b

private theorem joined_of_right {A B : Type} (M : PartialMatch A B)
    (b : B) (h : b ∈ M.2.1) :
    Joined M (M.2.2.symm ⟨b, h⟩).val b :=
  ⟨(M.2.2.symm ⟨b, h⟩).property, by simp⟩

private theorem left_mem_iff_joined {A B : Type} (M : PartialMatch A B) (a : A) :
    a ∈ M.1 ↔ ∃ b, Joined M a b :=
  ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

private theorem right_mem_iff_joined {A B : Type} (M : PartialMatch A B) (b : B) :
    b ∈ M.2.1 ↔ ∃ a, Joined M a b :=
  ⟨fun h => ⟨_, joined_of_right M b h⟩, fun ⟨_, h, he⟩ => he ▸ (M.2.2 ⟨_, h⟩).property⟩

private theorem joined_left_unique {A B : Type} {M : PartialMatch A B} {a a' : A} {b : B}
    (h : Joined M a b) (h' : Joined M a' b) : a = a' := by
  obtain ⟨ha, he⟩ := h
  obtain ⟨ha', he'⟩ := h'
  exact congrArg Subtype.val (M.2.2.injective (Subtype.ext (he.trans he'.symm)))

private theorem partialMatch_ext {A B : Type} (M N : PartialMatch A B)
    (h : ∀ a b, Joined M a b ↔ Joined N a b) : M = N := by
  classical
  rcases M with ⟨a, b, e⟩
  rcases N with ⟨c, d, f⟩
  have hac : a = c := by
    ext x
    change x ∈ (⟨a, b, e⟩ : PartialMatch A B).1 ↔
      x ∈ (⟨c, d, f⟩ : PartialMatch A B).1
    exact (left_mem_iff_joined _ x).trans ((exists_congr (h x)).trans
      (left_mem_iff_joined _ x).symm)
  subst c
  have hbd : b = d := by
    ext x
    change x ∈ (⟨a, b, e⟩ : PartialMatch A B).2.1 ↔
      x ∈ (⟨a, d, f⟩ : PartialMatch A B).2.1
    exact (right_mem_iff_joined _ x).trans ((exists_congr (fun a => h a x)).trans
      (right_mem_iff_joined _ x).symm)
  subst d
  have hef : e = f := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have hh := (h x.val (e x).val).mp ⟨x.property, rfl⟩
    exact (hh.choose_spec : (f ⟨x.val, hh.choose⟩).val = (e x).val).symm
  subst f
  rfl

private theorem joined_matchByColor {A B C : Type} [Fintype A] [Fintype B]
    (f : A ↪ C) (g : B ↪ C) (a : A) (b : B) :
    Joined (matchByColor f g) a b ↔ f a = g b := by
  constructor
  · rintro ⟨h, he⟩
    exact (matchMap_spec (f := f) (g := g) ⟨a, h⟩).trans (congrArg g he)
  · intro h
    let x : availableLeft f g := ⟨a, mem_availableLeft.mpr ⟨b, h⟩⟩
    exact ⟨x.property, g.injective ((matchMap_spec x).symm.trans h)⟩

private abbrev Slots (Base : Type) (L R : Fin 3 → Type) :=
  Base ⊕ (Σ i, L i ⊕ R i)

private def slotLeft {Base : Type} {L R : Fin 3 → Type}
    (i : Fin 3) (a : L i) : Slots Base L R := Sum.inr ⟨i, Sum.inl a⟩

private def slotRight {Base : Type} {L R : Fin 3 → Type}
    (i : Fin 3) (b : R i) : Slots Base L R := Sum.inr ⟨i, Sum.inr b⟩

private def crossSlots {Base : Type} {L R : Fin 3 → Type} (x y : Slots Base L R) : Prop :=
  ∃ (i : Fin 3) (a : L i) (b : R i),
    (x = slotLeft i a ∧ y = slotRight i b) ∨ (x = slotRight i b ∧ y = slotLeft i a)

private def properColors {Base C : Type} {L R : Fin 3 → Type} (f : Slots Base L R → C) : Prop :=
  ∀ x y, f x = f y → x = y ∨ crossSlots x y

private abbrev Matches (L R : Fin 3 → Type) := ∀ i, PartialMatch (L i) (R i)

private def removed {Base : Type} {L R : Fin 3 → Type} (M : Matches L R) :
    Slots Base L R → Prop
  | Sum.inr ⟨i, Sum.inr b⟩ => b ∈ (M i).2.1
  | _ => False

private abbrev Reps (Base : Type) {L R : Fin 3 → Type} (M : Matches L R) :=
  {x : Slots Base L R // ¬ removed M x}

private noncomputable def collapse {Base : Type} {L R : Fin 3 → Type} (M : Matches L R) :
    Slots Base L R → Reps Base M
  | Sum.inl a => ⟨Sum.inl a, by simp [removed]⟩
  | Sum.inr ⟨i, Sum.inl a⟩ => ⟨slotLeft i a, by simp [removed, slotLeft]⟩
  | Sum.inr ⟨i, Sum.inr b⟩ => by
    classical
    exact if h : b ∈ (M i).2.1 then
      ⟨slotLeft i ((M i).2.2.symm ⟨b,h⟩).val, by simp [removed, slotLeft]⟩
    else ⟨slotRight i b, h⟩

private theorem collapse_rep {Base : Type} {L R : Fin 3 → Type}
    (M : Matches L R) (x : Reps Base M) : collapse M x.val = x := by
  rcases x with ⟨a | ⟨i, a | b⟩, h⟩
  · rfl
  · rfl
  · simp [collapse, show b ∉ (M i).2.1 from h, slotRight]

private theorem collapse_right_of_joined {Base : Type} {L R : Fin 3 → Type}
    (M : Matches L R) {i : Fin 3} {a : L i} {b : R i} (h : Joined (M i) a b) :
    collapse M (slotRight i b : Slots Base L R) = collapse M (slotLeft i a) := by
  obtain ⟨ha, he⟩ := h
  have hb : b ∈ (M i).2.1 := he ▸ ((M i).2.2 ⟨a, ha⟩).property
  have hab : (M i).2.2 ⟨a, ha⟩ = ⟨b,hb⟩ := Subtype.ext he
  simp [collapse, slotLeft, slotRight, hb, ← hab]

private theorem slotSides_ne {Base : Type} {L R : Fin 3 → Type}
    {i j : Fin 3} (a : L i) (b : R j) :
    (slotLeft i a : Slots Base L R) ≠ slotRight j b := by
  intro hh
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hh)
  exact Sum.inl_ne_inr (a := a) (b := b) (eq_of_heq hh)

private theorem collapse_same {Base : Type} {L R : Fin 3 → Type}
    (M : Matches L R) (x y : Slots Base L R) (h : collapse M x = collapse M y) :
    x = y ∨ crossSlots x y := by
  classical
  rcases x with a | ⟨i, a | b⟩ <;> rcases y with a' | ⟨j, a' | b'⟩
  all_goals try exact Or.inl (congrArg Subtype.val h)
  · have he := congrArg Subtype.val h
    by_cases hb : b' ∈ (M j).2.1 <;> simp [collapse, slotLeft, slotRight, hb] at he
  · by_cases hb : b' ∈ (M j).2.1
    · have hh : slotLeft i a = (slotLeft j ((M j).2.2.symm ⟨b',hb⟩).val : Slots Base L R) :=
        by simpa [collapse, slotLeft, slotRight, hb] using congrArg Subtype.val h
      exact Or.inr ⟨j, _, _, Or.inl ⟨hh, rfl⟩⟩
    · exact False.elim (slotSides_ne (Base := Base) a b'
        (by simpa [collapse, slotLeft, slotRight, hb] using congrArg Subtype.val h))
  · have he := congrArg Subtype.val h
    by_cases hb : b ∈ (M i).2.1 <;> simp [collapse, slotLeft, slotRight, hb] at he
  · by_cases hb : b ∈ (M i).2.1
    · have hh : slotLeft i ((M i).2.2.symm ⟨b,hb⟩).val = (slotLeft j a' : Slots Base L R) :=
        by simpa [collapse, slotLeft, slotRight, hb] using congrArg Subtype.val h
      exact Or.inr ⟨i, _, _, Or.inr ⟨rfl, hh.symm⟩⟩
    · exact False.elim (slotSides_ne (Base := Base) a' b
        (by simpa [collapse, slotLeft, slotRight, hb] using (congrArg Subtype.val h).symm))
  · by_cases hb : b ∈ (M i).2.1 <;> by_cases hb' : b' ∈ (M j).2.1
    · have hh := congrArg Subtype.val h
      simp only [collapse, dif_pos hb, dif_pos hb', slotLeft, Sum.inr.injEq, Sigma.mk.inj_iff] at hh
      obtain ⟨rfl, hh⟩ := hh
      have he := ((M i).2.2.symm.injective (Subtype.ext (Sum.inl.inj (eq_of_heq hh))))
      exact Or.inl (congrArg (slotRight i) (congrArg Subtype.val he))
    · exact False.elim (slotSides_ne (Base := Base) ((M i).2.2.symm ⟨b,hb⟩).val b'
        (by simpa [collapse, slotLeft, slotRight, hb, hb'] using congrArg Subtype.val h))
    · exact False.elim (slotSides_ne (Base := Base) ((M j).2.2.symm ⟨b',hb'⟩).val b
        (by simpa [collapse, slotLeft, slotRight, hb, hb'] using (congrArg Subtype.val h).symm))
    · exact Or.inl (by simpa [collapse, slotRight, hb, hb'] using congrArg Subtype.val h)

private theorem cross_collapse_iff {Base : Type} {L R : Fin 3 → Type}
    (M : Matches L R) (i : Fin 3) (a : L i) (b : R i) :
    collapse M (slotLeft i a : Slots Base L R) = collapse M (slotRight i b) ↔
      Joined (M i) a b := by
  classical
  refine ⟨?_, fun h => (collapse_right_of_joined M h).symm⟩
  intro h
  by_cases hb : b ∈ (M i).2.1
  · have hc := congrArg Subtype.val h
    simp only [collapse, slotLeft, slotRight, dif_pos hb, Sum.inr.injEq, Sigma.mk.inj_iff,
      heq_eq_eq, Sum.inl.injEq, true_and] at hc
    rw [hc]
    exact joined_of_right (M i) b hb
  · simp [collapse, slotLeft, slotRight, hb] at h

/-! ## Counting compatible assignments of symbols to nonsingleton blocks -/

private theorem slotLeft_eq_of_same_color {Base C : Type} {L R : Fin 3 → Type}
    {f : Slots Base L R → C} (hf : properColors f) (i : Fin 3) :
    Function.Injective fun a : L i => f (slotLeft i a) := by
  intro a b hab
  rcases hf _ _ hab with he | ⟨j, c, d, ⟨_, he⟩ | ⟨he, _⟩⟩
  · have hh := (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2
    exact Sum.inl.inj (eq_of_heq hh)
  · exact (slotSides_ne b d he).elim
  · exact (slotSides_ne a d he).elim

private theorem slotRight_eq_of_same_color {Base C : Type} {L R : Fin 3 → Type}
    {f : Slots Base L R → C} (hf : properColors f) (i : Fin 3) :
    Function.Injective fun a : R i => f (slotRight i a) := by
  intro a b hab
  rcases hf _ _ hab with he | ⟨j, c, d, ⟨he, _⟩ | ⟨_, he⟩⟩
  · have hh := (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2
    exact Sum.inr.inj (eq_of_heq hh)
  · exact (slotSides_ne c a he.symm).elim
  · exact (slotSides_ne c b he.symm).elim

private noncomputable def matchFromSlots {Base C : Type} {L R : Fin 3 → Type}
    [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
    (f : Slots Base L R → C) (h : properColors f) : Matches L R :=
  fun i => matchByColor ⟨fun a => f (slotLeft i a), slotLeft_eq_of_same_color h i⟩
    ⟨fun b => f (slotRight i b), slotRight_eq_of_same_color h i⟩

private theorem matchFromSlots_iff {Base C : Type} {L R : Fin 3 → Type}
    [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
    (f : Slots Base L R → C) (hf : properColors f) (i : Fin 3) (a : L i) (b : R i) :
    Joined (matchFromSlots f hf i) a b ↔ f (slotLeft i a) = f (slotRight i b) :=
  joined_matchByColor _ _ _ _

private theorem same_label_after_collapse {Base C : Type} {L R : Fin 3 → Type}
    [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
    (f : Slots Base L R → C) (hf : properColors f) (x : Slots Base L R) :
    f (collapse (matchFromSlots f hf) x).val = f x := by
  classical
  rcases x with c | ⟨i, a | b⟩
  · rfl
  · rfl
  · let M := matchFromSlots f hf
    by_cases hb : b ∈ (M i).2.1
    · exact ((matchFromSlots_iff f hf i _ b).mp (joined_of_right (M i) b hb)).trans
        (by rfl) |> fun hh => by simpa [collapse, slotRight, hb, M] using hh
    · simp [collapse, slotRight, M, hb]

private theorem injective_on_reps {Base C : Type} {L R : Fin 3 → Type}
    [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
    (f : Slots Base L R → C) (hf : properColors f) :
    Function.Injective (fun x : Reps Base (matchFromSlots f hf) => f x.val) := by
  intro x y hxy
  change f x.val = f y.val at hxy
  rcases hf _ _ hxy with he | ⟨i, a, b, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact Subtype.ext he
  · have hj := (matchFromSlots_iff f hf i a b).mpr (by rwa [hx, hy] at hxy)
    have hb := (right_mem_iff_joined _ b).2 ⟨a, hj⟩
    have H := y.property
    rw [hy] at H
    exact (H hb).elim
  · have hj := (matchFromSlots_iff f hf i a b).mpr (by rw [hx, hy] at hxy; exact hxy.symm)
    have hb := (right_mem_iff_joined _ b).2 ⟨a, hj⟩
    have H := x.property
    rw [hx] at H
    exact (H hb).elim

private noncomputable def properColorEquiv {Base C : Type} {L R : Fin 3 → Type}
    [∀ i, Fintype (L i)] [∀ i, Fintype (R i)] :
    (Σ M : Matches L R, Reps Base M ↪ C) ≃
      {f : Slots Base L R → C // properColors f} :=
  Equiv.ofBijective (fun p => ⟨fun x => p.2 (collapse p.1 x), fun x y h =>
    collapse_same p.1 x y (p.2.injective h)⟩) (by
      constructor
      · rintro ⟨M, f⟩ ⟨N, g⟩ he
        have h (x : Slots Base L R) : f (collapse M x) = g (collapse N x) :=
          congrFun (congrArg Subtype.val he) x
        have hMN : M = N := by
          funext i
          apply partialMatch_ext
          intro a b
          rw [← cross_collapse_iff (Base := Base), ← cross_collapse_iff (Base := Base),
            ← f.injective.eq_iff, ← g.injective.eq_iff, h, h]
        subst N
        have hemb : f = g := by
          ext x
          simpa only [collapse_rep] using h x.val
        subst g
        rfl
      · rintro ⟨f, hf⟩
        refine ⟨⟨matchFromSlots f hf, ⟨_, injective_on_reps f hf⟩⟩, Subtype.ext ?_⟩
        funext x
        exact same_label_after_collapse f hf x)

private noncomputable def removedEquiv {Base : Type} {L R : Fin 3 → Type} (M : Matches L R) :
    {x : Slots Base L R // removed M x} ≃ Σ i, ↥(M i).2.1 where
  toFun
    | ⟨Sum.inr ⟨i, Sum.inr b⟩, h⟩ => ⟨i, ⟨b, h⟩⟩
  invFun p := ⟨slotRight p.1 p.2.val, p.2.property⟩
  left_inv := by rintro ⟨a | ⟨i,a | b⟩, h⟩ <;> first | rfl | exact False.elim h
  right_inv := by rintro ⟨i, ⟨b, hb⟩⟩; rfl

private noncomputable instance removedFintype {Base : Type} {L R : Fin 3 → Type}
    [Fintype Base] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)] (M : Matches L R) :
    Fintype {x : Slots Base L R // removed M x} := by classical infer_instance

private noncomputable instance repsFintype {Base : Type} {L R : Fin 3 → Type}
    [Fintype Base] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)] (M : Matches L R) :
    Fintype (Reps Base M) := by classical unfold Reps; infer_instance

private noncomputable instance properColorsFintype
    {Base C : Type} {L R : Fin 3 → Type} [Fintype Base] [Fintype C]
    [∀ i, Fintype (L i)] [∀ i, Fintype (R i)] :
    Fintype {f : Slots Base L R → C // properColors f} := by classical infer_instance

private theorem reps_card {Base : Type} {L R : Fin 3 → Type}
    [Fintype Base] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
    (M : Matches L R) :
    Fintype.card (Reps Base M) =
      Fintype.card (Slots Base L R) - ∑ i, (M i).1.card := by
  classical
  rw [Fintype.card_subtype_compl]
  congr 1
  rw [Fintype.card_congr (removedEquiv (Base := Base) M), Fintype.card_sigma]
  simp only [Fintype.card_coe, match_card_eq]

private noncomputable def matchSizes {k : ℕ} {L R : Fin 3 → Type}
    [∀ i, Fintype (L i)] (hk : ∀ i, Fintype.card (L i) ≤ k) (M : Matches L R) :
    Fin 3 → Fin (k + 1) :=
  fun i => ⟨(M i).1.card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (hk i))⟩

private def matchSizesEquiv {k : ℕ} {L R : Fin 3 → Type}
    [∀ i, Fintype (L i)] (hk : ∀ i, Fintype.card (L i) ≤ k)
    (theta : Fin 3 → Fin (k + 1)) :
    Fiber (matchSizes (R := R) hk) theta ≃
      (∀ i, {m : PartialMatch (L i) (R i) // m.1.card = (theta i).val}) where
  toFun m i := ⟨m.val i, congrArg Fin.val (congrFun m.property i)⟩
  invFun ms := ⟨fun i => (ms i).val, funext fun i => Fin.ext (ms i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem countProperColors {Base : Type} {L R : Fin 3 → Type} [Fintype Base]
    [∀ i, Fintype (L i)] [∀ i, Fintype (R i)] (n k : ℕ) (hk : ∀ i, Fintype.card (L i) ≤ k) :
    Fintype.card {f : Slots Base L R → Fin n // properColors f} =
      ∑ theta : Fin 3 → Fin (k + 1),
        (∏ i,
          (Fintype.card (L i)).choose (theta i).val *
            (Fintype.card (R i)).choose (theta i).val * (theta i).val.factorial) *
        n.descFactorial (Fintype.card (Slots Base L R) - ∑ i, (theta i).val) := by
  classical
  rw [← Fintype.card_congr properColorEquiv, Fintype.card_sigma]
  simp_rw [Fintype.card_embedding_eq, Fintype.card_fin, reps_card]
  rw [← sum_fiberwise_of_maps_to (g := matchSizes hk) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro theta _
  have he (m : Matches L R) (hm : m ∈ univ.filter fun m => matchSizes hk m = theta) :
      (∑ i, (m i).1.card) = ∑ i, (theta i).val := by
    apply sum_congr rfl
    intro i _
    exact congrArg Fin.val (congrFun (mem_filter.1 hm).2 i)
  rw [sum_congr rfl (fun m hm => by rw [he m hm]), sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    Fintype.card_congr (matchSizesEquiv (R := R) hk theta), Fintype.card_pi]
  simp_rw [matchingFiberCard]
  simp

/-! ## The nonsingleton blocks and singleton cells in each column partition -/

private def blockTag (p : Fin 15) : Fin 4 → Option (Fin 11) :=
  ![![none,none,none,none],
    ![some 0,some 0,none,none], ![some 1,none,some 1,none], ![some 2,none,none,some 2],
    ![none,some 3,some 3,none], ![none,some 4,none,some 4], ![none,none,some 5,some 5],
    ![some 0,some 0,some 5,some 5], ![some 1,some 4,some 1,some 4],
    ![some 2,some 3,some 3,some 2],
    ![none,some 6,some 6,some 6], ![some 7,none,some 7,some 7],
    ![some 8,some 8,none,some 8], ![some 9,some 9,some 9,none],
    ![some 10,some 10,some 10,some 10]] p

private def blockHead (b : Fin 11) : Fin 4 :=
  ![0,0,0,1,1,2,1,0,0,0,0] b

private def support (b : Fin 11) : Finset (Fin 4) :=
  ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{1,2,3},{0,2,3},{0,1,3},{0,1,2},{0,1,2,3}] b

private abbrev active (p : Fin 15) (b : Fin 11) : Prop :=
  blockTag p (blockHead b) = some b

set_option maxRecDepth 10000 in
private theorem head_mem_support : ∀ b, blockHead b ∈ support b := by decide +kernel

set_option maxRecDepth 10000 in
private theorem block_iff : ∀ p i b, blockTag p i = some b ↔ active p b ∧ i ∈ support b := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem part_iff : ∀ p i j,
    part p i = part p j ↔ i = j ∨ ∃ b, blockTag p i = some b ∧ blockTag p j = some b := by
  decide +kernel

private abbrev ActiveColumn {k : ℕ} (P : Fin k → Fin 15) (b : Fin 11) :=
  {j : Fin k // active (P j) b}

private abbrev Blocks {k : ℕ} (P : Fin k → Fin 15) :=
  Σ b, ActiveColumn P b

private abbrev Singles {k : ℕ} (P : Fin k → Fin 15) (i : Fin 4) :=
  {j : Fin k // blockTag (P j) i = none}

private abbrev UsedBlocks {k : ℕ} (P : Fin k → Fin 15) (i : Fin 4) :=
  {b : Blocks P // i ∈ support b.1}

private def currentBlock {k : ℕ} (P : Fin k → Fin 15) (i : Fin 4) (j : Fin k)
    (b : Fin 11) (h : blockTag (P j) i = some b) : UsedBlocks P i :=
  ⟨⟨b, j, ((block_iff _ _ _).1 h).1⟩, ((block_iff _ _ _).1 h).2⟩

private theorem from_currentBlock {k : ℕ} (P : Fin k → Fin 15) (i : Fin 4)
    (b : UsedBlocks P i) :
    blockTag (P b.val.2.val) i = some b.val.1 :=
  (block_iff _ _ _).2 ⟨b.val.2.property, b.property⟩

private def rowPartTo {k : ℕ} (P : Fin k → Fin 15) (i : Fin 4) (j : Fin k) :
    Singles P i ⊕ UsedBlocks P i :=
  match h : blockTag (P j) i with
  | none => Sum.inl ⟨j, h⟩
  | some b => Sum.inr (currentBlock P i j b h)

private theorem rowPart_some {k : ℕ} (P : Fin k → Fin 15)
    {i j b} (h : blockTag (P j) i = some b) :
    rowPartTo P i j = Sum.inr (currentBlock P i j b h) := by
  unfold rowPartTo
  split
  · rename_i he
    rw [h] at he
    contradiction
  · rename_i c hc
    have he := Option.some.inj (hc.symm.trans h)
    subst c
    rfl

private theorem rowPart_none {k : ℕ} (P : Fin k → Fin 15)
    {i j} (h : blockTag (P j) i = none) :
    rowPartTo P i j = Sum.inl ⟨j,h⟩ := by
  unfold rowPartTo
  split
  · rfl
  · rename_i c hc
    rw [h] at hc
    contradiction

private def rowPartitionEquiv {k : ℕ} (P : Fin k → Fin 15) (i : Fin 4) :
    Fin k ≃ Singles P i ⊕ UsedBlocks P i where
  toFun := rowPartTo P i
  invFun
    | Sum.inl j => j.val
    | Sum.inr b => b.val.2.val
  left_inv j := by
    cases h : blockTag (P j) i with
    | none => rw [rowPart_none P h]
    | some b => rw [rowPart_some P h]; rfl
  right_inv := by
    rintro (⟨j, hj⟩ | ⟨⟨b, j, hb⟩, hi⟩)
    · exact rowPart_none P hj
    · exact rowPart_some P ((block_iff _ _ _).2 ⟨hb, hi⟩)

private theorem partitionCount_filter {k : ℕ} (P : Fin k → Fin 15) (Q : Fin 15 → Prop)
    [DecidablePred Q] :
    Fintype.card {j : Fin k // Q (P j)} =
      ∑ p ∈ univ.filter Q, (assignmentCounts P p).val := by
  let e : {j : Fin k // Q (P j)} ≃ Σ p : {p : Fin 15 // Q p}, Fiber P p.val :=
    ⟨fun j => ⟨⟨P j.val, j.property⟩, ⟨j.val, rfl⟩⟩,
      fun x => ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩,
      by rintro ⟨j, hj⟩; rfl, by rintro ⟨⟨p,hp⟩, j, h⟩; dsimp at h; subst p; rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  exact (Finset.sum_subtype (univ.filter Q) (by simp) (fun p => Fintype.card (Fiber P p))).symm

private def activeTypes (b : Fin 11) : Finset (Fin 15) :=
  ![{1,7},{2,8},{3,9},{4,9},{5,8},{6,7},{10},{11},{12},{13},{14}] b

private def singlesTypes (i : Fin 4) : Finset (Fin 15) :=
  ![{0,4,5,6,10},{0,2,3,6,11},{0,1,3,5,12},{0,1,2,4,13}] i

set_option maxRecDepth 10000 in
private theorem activeTypes_eq : ∀ b, univ.filter (fun p => active p b) = activeTypes b := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem singlesTypes_eq : ∀ i,
    univ.filter (fun p => blockTag p i = none) = singlesTypes i := by
  decide +kernel

private theorem activeCard {k : ℕ} (P : Fin k → Fin 15) (b : Fin 11) :
    Fintype.card (ActiveColumn P b) = ∑ p ∈ activeTypes b, (assignmentCounts P p).val := by
  rw [partitionCount_filter P (fun p => active p b), activeTypes_eq]

private theorem singlesCard {k : ℕ} (P : Fin k → Fin 15) (i : Fin 4) :
    Fintype.card (Singles P i) = alpha (assignmentCounts P) +
      (∑ j ∈ singletonPairs i, beta (assignmentCounts P) j) + delta (assignmentCounts P) i := by
  rw [partitionCount_filter P (fun p => blockTag p i = none), singlesTypes_eq]
  fin_cases i <;> simp [singlesTypes, singletonPairs, beta, alpha, delta, add_assoc, add_comm,
    add_left_comm] <;> omega

private def leftKind (i : Fin 3) : Fin 11 := ⟨i.val, by omega⟩

private def rightKind (i : Fin 3) : Fin 11 := ⟨5 - i.val, by omega⟩

private def baseKind (i : Fin 5) : Fin 11 := ⟨6 + i.val, by omega⟩

private def toKind : Fin 5 ⊕ (Fin 3 × Bool) → Fin 11
  | Sum.inl i => baseKind i
  | Sum.inr (i, false) => leftKind i
  | Sum.inr (i, true) => rightKind i

set_option maxRecDepth 10000 in
private theorem toKind_bijective : Function.Bijective toKind := by decide +kernel

private noncomputable def kindEquiv : Fin 5 ⊕ (Fin 3 × Bool) ≃ Fin 11 :=
  Equiv.ofBijective toKind toKind_bijective

private abbrev BaseBlocks {k : ℕ} (P : Fin k → Fin 15) :=
  Σ i, ActiveColumn P (baseKind i)

private abbrev LeftBlocks {k : ℕ} (P : Fin k → Fin 15) :=
  fun i => ActiveColumn P (leftKind i)

private abbrev RightBlocks {k : ℕ} (P : Fin k → Fin 15) :=
  fun i => ActiveColumn P (rightKind i)

private abbrev BlockSlots {k : ℕ} (P : Fin k → Fin 15) :=
  Slots (BaseBlocks P) (LeftBlocks P) (RightBlocks P)

private def blockOfSlot {k : ℕ} (P : Fin k → Fin 15) : BlockSlots P → Blocks P
  | Sum.inl ⟨i, j⟩ => ⟨baseKind i, j⟩
  | Sum.inr ⟨i, Sum.inl j⟩ => ⟨leftKind i, j⟩
  | Sum.inr ⟨i, Sum.inr j⟩ => ⟨rightKind i, j⟩

private def taggedSlot {k : ℕ} (P : Fin k → Fin 15) :
    (Σ b : Fin 5 ⊕ (Fin 3 × Bool), ActiveColumn P (toKind b)) ≃ BlockSlots P where
  toFun
    | ⟨Sum.inl i, j⟩ => Sum.inl ⟨i, j⟩
    | ⟨Sum.inr (i, false), j⟩ => slotLeft i j
    | ⟨Sum.inr (i, true), j⟩ => slotRight i j
  invFun
    | Sum.inl ⟨i,j⟩ => ⟨Sum.inl i,j⟩
    | Sum.inr ⟨i, Sum.inl j⟩ => ⟨Sum.inr (i,false), j⟩
    | Sum.inr ⟨i, Sum.inr j⟩ => ⟨Sum.inr (i,true), j⟩
  left_inv := by
    rintro ⟨i | ⟨i, t⟩, j⟩
    · rfl
    · cases t <;> rfl
  right_inv := by rintro (⟨i,j⟩ | ⟨i,j | j⟩) <;> rfl

private noncomputable def blocksSlotsEquiv {k : ℕ} (P : Fin k → Fin 15) :
    BlockSlots P ≃ Blocks P :=
  (taggedSlot P).symm.trans (Equiv.sigmaCongrLeft (β := ActiveColumn P) kindEquiv)

private theorem blocksSlotsEquiv_apply {k : ℕ} (P : Fin k → Fin 15) (x : BlockSlots P) :
    blocksSlotsEquiv P x = blockOfSlot P x := by
  rcases x with ⟨i,j⟩ | ⟨i,j | j⟩ <;> rfl

set_option maxRecDepth 10000 in
private theorem noSharedRow : ∀ b c : Fin 11,
    (¬ ∃ i : Fin 4, i ∈ support b ∧ i ∈ support c) ↔
      ∃ j : Fin 3, (b = leftKind j ∧ c = rightKind j) ∨ (b = rightKind j ∧ c = leftKind j) := by
  decide +kernel

private theorem crossSlots_iff_noRow {k : ℕ} (P : Fin k → Fin 15) (x y : BlockSlots P) :
    crossSlots x y ↔ ¬ ∃ i : Fin 4,
      i ∈ support (blockOfSlot P x).1 ∧ i ∈ support (blockOfSlot P y).1 := by
  rw [noSharedRow]
  constructor
  · rintro ⟨j,a,b, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨j, Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨j, Or.inr ⟨rfl,rfl⟩⟩
  · have getL (z : BlockSlots P) (j : Fin 3) (h : (blockOfSlot P z).1 = leftKind j) :
        ∃ a : LeftBlocks P j, z = slotLeft j a := by
      let s : LeftBlocks P j := ⟨(blockOfSlot P z).2.val, h ▸ (blockOfSlot P z).2.property⟩
      refine ⟨s, (blocksSlotsEquiv P).injective ?_⟩
      simp only [blocksSlotsEquiv_apply]
      exact Sigma.ext h ((Subtype.heq_iff_coe_eq (fun t => by
        change active (P t) (blockOfSlot P z).1 ↔ active (P t) (leftKind j)
        rw [h])).2 rfl)
    have getR (z : BlockSlots P) (j : Fin 3) (h : (blockOfSlot P z).1 = rightKind j) :
        ∃ b : RightBlocks P j, z = slotRight j b := by
      let s : RightBlocks P j := ⟨(blockOfSlot P z).2.val, h ▸ (blockOfSlot P z).2.property⟩
      refine ⟨s, (blocksSlotsEquiv P).injective ?_⟩
      simp only [blocksSlotsEquiv_apply]
      exact Sigma.ext h ((Subtype.heq_iff_coe_eq (fun t => by
        change active (P t) (blockOfSlot P z).1 ↔ active (P t) (rightKind j)
        rw [h])).2 rfl)
    rintro ⟨j, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · obtain ⟨a, ha⟩ := getL x j hx
      obtain ⟨b, hb⟩ := getR y j hy
      exact ⟨j, a, b, Or.inl ⟨ha, hb⟩⟩
    · obtain ⟨b, hb⟩ := getR x j hx
      obtain ⟨a, ha⟩ := getL y j hy
      exact ⟨j, a, b, Or.inr ⟨hb, ha⟩⟩

/-! ## The bijection between arrays and their block and singleton assignments -/

private def colorsInjective {k n : ℕ} (P : Fin k → Fin 15) (f : Blocks P → Fin n) : Prop :=
  ∀ i, Function.Injective fun b : UsedBlocks P i => f b.val

private abbrev BlockColors {k : ℕ} (n : ℕ) (P : Fin k → Fin 15) :=
  {f : Blocks P → Fin n // colorsInjective P f}

private abbrev Remaining {k n : ℕ} {P : Fin k → Fin 15} (f : BlockColors n P) (i : Fin 4) :=
  {v : Fin n // v ∉ Set.range fun b : UsedBlocks P i => f.val b.val}

private noncomputable instance blockColorsFintype {k : ℕ} (n : ℕ) (P : Fin k → Fin 15) :
    Fintype (BlockColors n P) := by classical unfold BlockColors; infer_instance

private noncomputable instance remainFintype {k n : ℕ} {P : Fin k → Fin 15}
    (f : BlockColors n P) (i : Fin 4) : Fintype (Remaining f i) := by
  classical
  unfold Remaining
  infer_instance

private noncomputable instance satFintype {k n : ℕ} (P : Fin k → Fin 15) :
    Fintype {A : Array' n k // satisfies P A} := by classical infer_instance

private theorem blockColor_iff_proper {k n : ℕ} (P : Fin k → Fin 15) (f : Blocks P → Fin n) :
    colorsInjective P f ↔ properColors (f ∘ blocksSlotsEquiv P) := by
  classical
  constructor
  · intro hf x y he
    by_cases h : ∃ i : Fin 4, i ∈ support (blockOfSlot P x).1 ∧ i ∈ support (blockOfSlot P y).1
    · obtain ⟨i, hx, hy⟩ := h
      have hxy : ((⟨blockOfSlot P x, hx⟩ : UsedBlocks P i)) = ⟨blockOfSlot P y, hy⟩ :=
        hf i (by simpa [blocksSlotsEquiv_apply] using he)
      exact Or.inl ((blocksSlotsEquiv P).injective (by
        simpa [blocksSlotsEquiv_apply] using congrArg Subtype.val hxy))
    · exact Or.inr ((crossSlots_iff_noRow P x y).2 h)
  · intro hf i a b hab
    let x := (blocksSlotsEquiv P).symm a.val
    let y := (blocksSlotsEquiv P).symm b.val
    have ha : blockOfSlot P x = a.val := by rw [← blocksSlotsEquiv_apply]; simp [x]
    have hb : blockOfSlot P y = b.val := by rw [← blocksSlotsEquiv_apply]; simp [y]
    rcases hf x y (by simpa [x,y] using hab) with he | hc
    · exact Subtype.ext (ha.symm.trans ((congrArg (blockOfSlot P) he).trans hb))
    · have h := (crossSlots_iff_noRow P x y).1 hc
      rw [ha, hb] at h
      exact (h ⟨i, a.property, b.property⟩).elim

private noncomputable def blockColorEquiv {k n : ℕ} (P : Fin k → Fin 15) :
    BlockColors n P ≃ {f : BlockSlots P → Fin n // properColors f} :=
  (Equiv.arrowCongr (blocksSlotsEquiv P).symm (Equiv.refl (Fin n))).subtypeEquiv
    (fun f => blockColor_iff_proper P f)

private def readBlock {n k : ℕ} {P : Fin k → Fin 15} (A : Array' n k) (b : Blocks P) : Fin n :=
  A (blockHead b.1) b.2.val

private theorem readBlock_eq {n k : ℕ} {P : Fin k → Fin 15} {A : Array' n k}
    (hA : satisfies P A) (i : Fin 4) (b : UsedBlocks P i) :
    readBlock A b.val = A i b.val.2.val :=
  hA.2 b.val.2.val (blockHead b.val.1) i
    ((part_iff _ _ _).2 (Or.inr ⟨b.val.1, b.val.2.property, from_currentBlock P i b⟩))

private def arrayColors {n k : ℕ} {P : Fin k → Fin 15}
    (A : {A : Array' n k // satisfies P A}) : BlockColors n P :=
  ⟨readBlock A.val, by
    intro i b c h
    change readBlock A.val b.val = readBlock A.val c.val at h
    rw [readBlock_eq A.property i b, readBlock_eq A.property i c] at h
    have hj := A.property.1 i h
    have he : b.val.1 = c.val.1 :=
      Option.some.inj ((from_currentBlock P i b).symm.trans
        ((congrArg (fun j => blockTag (P j) i) hj).trans (from_currentBlock P i c)))
    exact Subtype.ext (Sigma.ext he ((Subtype.heq_iff_coe_eq
      (fun t => by rw [he])).2 hj))⟩

private def arraySingletons {n k : ℕ} {P : Fin k → Fin 15}
    (A : {A : Array' n k // satisfies P A}) (i : Fin 4) :
    Singles P i ↪ Remaining (arrayColors A) i :=
  ⟨fun j => ⟨A.val i j.val, by
    rintro ⟨b, hb⟩
    change readBlock A.val b.val = A.val i j.val at hb
    rw [readBlock_eq A.property i b] at hb
    have hj := A.property.1 i hb
    have H := from_currentBlock P i b
    rw [hj, j.property] at H
    simp at H⟩, fun a b h =>
      Subtype.ext (A.property.1 i (congrArg Subtype.val h))⟩

private abbrev ArrayData {k : ℕ} (n : ℕ) (P : Fin k → Fin 15) :=
  Σ f : BlockColors n P, ∀ i, Singles P i ↪ Remaining f i

private def reconstruct {n k : ℕ} {P : Fin k → Fin 15} (D : ArrayData n P) :
    Array' n k :=
  fun i j => match (rowPartitionEquiv P i) j with
    | Sum.inl s => (D.2 i s).val
    | Sum.inr b => D.1.val b.val

private theorem reconstructed_rows {n k : ℕ} {P : Fin k → Fin 15} (D : ArrayData n P) :
    rowOK (reconstruct D) := by
  intro i j j' he
  unfold reconstruct at he
  apply (rowPartitionEquiv P i).injective
  cases h : (rowPartitionEquiv P i) j <;> cases h' : (rowPartitionEquiv P i) j'
  all_goals simp only [h, h'] at he
  · exact congrArg Sum.inl ((D.2 i).injective (Subtype.ext he))
  · exact (((D.2 i _).property) ⟨_, he.symm⟩).elim
  · exact (((D.2 i _).property) ⟨_, he⟩).elim
  · exact congrArg Sum.inr (D.1.property i he)

private theorem rowPartition_of_some {k : ℕ} (P : Fin k → Fin 15)
    {i j b} (h : blockTag (P j) i = some b) :
    (rowPartitionEquiv P i) j = Sum.inr (currentBlock P i j b h) :=
  rowPart_some P h

private theorem rowPartition_of_none {k : ℕ} (P : Fin k → Fin 15)
    {i j} (h : blockTag (P j) i = none) :
    (rowPartitionEquiv P i) j = Sum.inl ⟨j,h⟩ :=
  rowPart_none P h

private theorem embeddingSubtype_heq {A B : Type} {p q : B → Prop}
    (h : ∀ b, p b ↔ q b) (f : A ↪ Subtype p) (g : A ↪ Subtype q)
    (he : ∀ a, (f a).val = (g a).val) : HEq f g := by
  have hpq : p = q := funext fun x => propext (h x)
  subst q
  exact heq_of_eq (Function.Embedding.ext fun a => Subtype.ext (he a))

private theorem reconstructed_sat {n k : ℕ} {P : Fin k → Fin 15} (D : ArrayData n P) :
    satisfies P (reconstruct D) := by
  refine ⟨reconstructed_rows D, fun j a b h => ?_⟩
  rcases (part_iff _ _ _).1 h with rfl | ⟨v, ha, hb⟩
  · rfl
  · simp only [reconstruct, rowPartition_of_some P ha, rowPartition_of_some P hb]
    rfl

private def arraysEquiv {n k : ℕ} (P : Fin k → Fin 15) :
    {A : Array' n k // satisfies P A} ≃ ArrayData n P where
  toFun A := ⟨arrayColors A, arraySingletons A⟩
  invFun D := ⟨reconstruct D, reconstructed_sat D⟩
  left_inv A := by
    apply Subtype.ext
    funext i j
    change reconstruct ⟨arrayColors A, arraySingletons A⟩ i j = A.val i j
    cases h : blockTag (P j) i with
    | none => simp only [reconstruct, rowPartition_of_none P h]; rfl
    | some b =>
      simp only [reconstruct, rowPartition_of_some P h]
      exact readBlock_eq A.property i (currentBlock P i j b h)
  right_inv := by
    rintro ⟨f, e⟩
    let A : {A : Array' n k // satisfies P A} :=
      ⟨reconstruct ⟨f,e⟩, reconstructed_sat ⟨f,e⟩⟩
    change (⟨arrayColors A, arraySingletons A⟩ : ArrayData n P) = ⟨f, e⟩
    have hf : arrayColors A = f := by
      apply Subtype.ext
      funext b
      simp only [arrayColors, readBlock, A, reconstruct, rowPartition_of_some P b.2.property]
      rfl
    refine Sigma.ext hf ?_
    apply Function.hfunext rfl
    intro i i' hi
    have hi' := eq_of_heq hi
    subst i'
    change HEq (arraySingletons A i) (e i)
    apply embeddingSubtype_heq (fun _ => by rw [hf])
    intro s
    change A.val i s.val = (e i s).val
    simp only [A, reconstruct, rowPartition_of_none P s.property]

/-! ## Evaluating each factor in the displayed formula -/

private def signedWeight {k : ℕ} (c : Counts k) : ℚ :=
  (-1 : ℚ) ^ ((∑ i, beta c i) + epsilon c) *
    (2 : ℚ) ^ (∑ i, delta c i) * (6 : ℚ) ^ epsilon c

private theorem weight_by_counts {k : ℕ} (P : Fin k → Fin 15) :
    weightProduct P = signedWeight (assignmentCounts P) := by
  classical
  unfold weightProduct
  rw [← prod_fiberwise_of_maps_to (g := P) (t := univ) (fun _ _ => mem_univ _)
    (fun j => partWeight (P j))]
  have h (p : Fin 15) : ∏ x ∈ univ.filter (fun x => P x = p), partWeight (P x) =
      partWeight p ^ (assignmentCounts P p).val := by
    rw [show (assignmentCounts P p).val = (univ.filter fun x => P x = p).card from
      by
        change Fintype.card {j : Fin k // P j = p} = _
        rw [Fintype.card_subtype]]
    rw [← prod_const]
    apply prod_congr rfl
    intro j hj
    rw [(mem_filter.1 hj).2]
  simp_rw [h]
  simp only [signedWeight, beta, delta, epsilon, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.prod_univ_succ, Fin.prod_univ_zero, partWeight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, one_pow, mul_one,
    one_mul]
  let w (i : Fin 15) := (assignmentCounts P i).val
  change (-1 : ℚ) ^ w 1 * ((-1) ^ w 2 * ((-1) ^ w 3 * ((-1) ^ w 4 *
      ((-1) ^ w 5 * ((-1) ^ w 6 * (2 ^ w 10 * (2 ^ w 11 * (2 ^ w 12 *
      (2 ^ w 13 * (-6) ^ w 14))))))))) =
      (-1) ^ ((w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + 0)))))) + w 14) *
        2 ^ (w 10 + (w 11 + (w 12 + (w 13 + 0)))) * 6 ^ w 14
  simp only [show (-6 : ℚ) = (-1) * 6 by norm_num, mul_pow, pow_add, add_zero]
  ring

private theorem leftBlockCard {k : ℕ} (P : Fin k → Fin 15) (i : Fin 3) :
    Fintype.card (LeftBlocks P i) = beta (assignmentCounts P) (firstPairs i) +
      gamma (assignmentCounts P) i := by
  rw [activeCard P (leftKind i)]
  fin_cases i <;> simp [activeTypes, leftKind, firstPairs, beta, gamma]

private theorem rightBlockCard {k : ℕ} (P : Fin k → Fin 15) (i : Fin 3) :
    Fintype.card (RightBlocks P i) = beta (assignmentCounts P) (secondPairs i) +
      gamma (assignmentCounts P) i := by
  rw [activeCard P (rightKind i)]
  fin_cases i <;> simp [activeTypes, rightKind, secondPairs, beta, gamma,
    show 5 - 0 = (5 : ℕ) by decide, show 5 - 1 = (4 : ℕ) by decide, show 5 - 2 = (3 : ℕ) by decide]

private theorem baseBlockCard {k : ℕ} (P : Fin k → Fin 15) :
    Fintype.card (BaseBlocks P) = (∑ i, delta (assignmentCounts P) i) +
      epsilon (assignmentCounts P) := by
  rw [Fintype.card_sigma]
  simp_rw [activeCard]
  simp [Fin.sum_univ_succ, activeTypes, baseKind, delta, epsilon] <;> ac_rfl

private def nonSingleCount {k : ℕ} (c : Counts k) : ℕ :=
  (∑ i, beta c i) + 2 * (∑ i, gamma c i) + (∑ i, delta c i) + epsilon c

private theorem slotCount {k : ℕ} (P : Fin k → Fin 15) :
    Fintype.card (BlockSlots P) = nonSingleCount (assignmentCounts P) := by
  rw [Fintype.card_sum, baseBlockCard, Fintype.card_sigma]
  simp_rw [Fintype.card_sum, leftBlockCard, rightBlockCard]
  simp only [nonSingleCount, beta, gamma, firstPairs, secondPairs, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [Fin.val_succ]
  ring

private theorem cast_descFactorial (n d : ℕ) :
    (n.descFactorial d : ℚ) = if d ≤ n then (n.factorial : ℚ) / ((n - d).factorial : ℚ)
      else 0 := by
  split
  · rename_i h
    refine (eq_div_iff (by positivity)).2 ?_
    rw [mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial h
  · rename_i h
    rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero]

private theorem card_remaining {k n : ℕ} {P : Fin k → Fin 15} (f : BlockColors n P)
    (i : Fin 4) :
    Fintype.card (Remaining f i) = n - (k - Fintype.card (Singles P i)) := by
  classical
  let e : UsedBlocks P i ↪ Fin n := ⟨fun b => f.val b.val, f.property i⟩
  have hc := Fintype.card_congr (rowPartitionEquiv P i)
  rw [Fintype.card_fin, Fintype.card_sum] at hc
  change Fintype.card {v : Fin n // v ∉ Set.range e} = _
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_range e]
  omega

private theorem card_singleton_assignments {k n : ℕ} {P : Fin k → Fin 15} (hkn : k ≤ n)
    (f : BlockColors n P) :
    (Fintype.card (∀ i, Singles P i ↪ Remaining f i) : ℚ) =
      (rowFactor n k (assignmentCounts P) : ℚ) / ((n - k).factorial : ℚ) ^ 4 := by
  classical
  rw [Fintype.card_pi, Nat.cast_prod, rowFactor, Nat.cast_prod]
  simp_rw [Fintype.card_embedding_eq, card_remaining, cast_descFactorial]
  have H (i : Fin 4) : Fintype.card (Singles P i) ≤ k :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)
  have eq (i : Fin 4) :
      n - (k - Fintype.card (Singles P i)) = n - k + Fintype.card (Singles P i) := by have hi := H i; omega
  have le (i : Fin 4) :
      Fintype.card (Singles P i) ≤ n - (k - Fintype.card (Singles P i)) := by rw [eq i]; omega
  simp_rw [if_pos (le _), eq, Nat.add_sub_cancel, Finset.prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [singlesCard P i]
  congr 2
  omega

private theorem card_block_colors {k n : ℕ} (P : Fin k → Fin 15) :
    (Fintype.card (BlockColors n P) : ℚ) = (n.factorial : ℚ) *
      innerFactor n k (assignmentCounts P) := by
  classical
  have h (i : Fin 3) : Fintype.card (LeftBlocks P i) ≤ k :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)
  rw [Fintype.card_congr (blockColorEquiv (n := n) P), countProperColors n k h, Nat.cast_sum]
  unfold innerFactor
  rw [mul_sum]
  apply sum_congr rfl
  intro theta _
  let c := assignmentCounts P
  let q := nonSingleCount c
  let m := ∑ i : Fin 3, (theta i).val
  let bprod := ∏ i : Fin 3,
    ((beta c (firstPairs i) + gamma c i).choose (theta i).val : ℚ) *
      ((beta c (secondPairs i) + gamma c i).choose (theta i).val : ℚ) *
      ((theta i).val.factorial : ℚ)
  simp only [Nat.cast_mul, Nat.cast_prod, leftBlockCard, rightBlockCard, slotCount,
    cast_descFactorial]
  change bprod * (if q - m ≤ n then (n.factorial : ℚ) / ((n - (q - m)).factorial : ℚ) else 0)
    = (n.factorial : ℚ) * (if m ≤ q ∧ q - m ≤ n then bprod / ((n - (q - m)).factorial : ℚ)
      else 0)
  by_cases hm : m ≤ q
  · by_cases hq : q - m ≤ n <;> simp [hm, hq] <;> ring
  · have hbig : ∃ i : Fin 3, Fintype.card (LeftBlocks P i) < (theta i).val := by
      by_contra! H
      apply hm
      calc
        m ≤ ∑ i, Fintype.card (LeftBlocks P i) := sum_le_sum fun i _ => H i
        _ ≤ Fintype.card (BlockSlots P) := by
          simp only [Fintype.card_sum, Fintype.card_sigma]
          refine (sum_le_sum (fun i _ => ?_)).trans (Nat.le_add_left _ _)
          omega
        _ = q := slotCount P
    obtain ⟨i, hi⟩ := hbig
    have hz : bprod = 0 := by
      apply prod_eq_zero (mem_univ i)
      rw [leftBlockCard] at hi
      simp [Nat.choose_eq_zero_of_lt hi, c]
    simp [hm, hz]

private theorem count_satisfying {k n : ℕ} (hkn : k ≤ n) (P : Fin k → Fin 15) :
    (∑ A : Array' n k, indicator (satisfies P A)) =
      (n.factorial : ℚ) / ((n - k).factorial : ℚ) ^ 4 *
        innerFactor n k (assignmentCounts P) * rowFactor n k (assignmentCounts P) := by
  classical
  rw [← card_as_sum, ← Fintype.card_subtype, Fintype.card_congr (arraysEquiv P),
    Fintype.card_sigma, Nat.cast_sum]
  simp_rw [card_singleton_assignments hkn, sum_const, nsmul_eq_mul, card_univ, card_block_colors]
  ring

/-! ## Grouping by column multiplicities and collecting the factors -/

private theorem group_column_arrangements {k : ℕ} (F : Counts k → ℚ) :
    ∑ P : Fin k → Fin 15, F (assignmentCounts P) =
      ∑ c : Counts k, if (∑ j, (c j).val) = k then
        (k.factorial : ℚ) / (∏ j : Fin 15, ((c j).val.factorial : ℚ)) * F c else 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := assignmentCounts) (t := univ)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro c _
  by_cases h : (∑ j, (c j).val) = k
  · rw [if_pos h]
    calc
      _ = ∑ _P ∈ univ.filter (fun P => assignmentCounts P = c), F c := by
        apply sum_congr rfl
        intro P hP
        rw [(mem_filter.1 hP).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
        exact congrArg (fun x : ℚ => x * F c) (partition_multinomial c h)
  · rw [if_neg h]
    have hempty : univ.filter (fun P => assignmentCounts P = c) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro P hP
      exact h (by simpa only [(mem_filter.1 hP).2] using counts_sum P)
    rw [hempty, sum_empty]

end OMA.S_mo_41345

open OMA.S_mo_41345
open scoped BigOperators
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_41345.main := by
  intro n k hkn
  classical
  rw [expand_cols]
  simp_rw [weight_by_counts, count_satisfying hkn]
  let F (c : Counts k) := signedWeight c * innerFactor n k c * (rowFactor n k c : ℚ)
  let scale := (n.factorial : ℚ) / ((n - k).factorial : ℚ) ^ 4
  have regroup :
      (∑ P : Fin k → Fin 15,
        signedWeight (assignmentCounts P) *
          (scale * innerFactor n k (assignmentCounts P) * rowFactor n k (assignmentCounts P))) =
        scale * ∑ P : Fin k → Fin 15, F (assignmentCounts P) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro P _
    dsimp [F]
    ring
  change _ = _
  rw [regroup, group_column_arrangements, correctedCount]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro c _
  split_ifs <;> simp [F, signedWeight, scale] <;> ring
