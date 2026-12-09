import OMAStatements.S_mo_245644

namespace OMA.S_mo_245644

universe v

variable {C : Type v} {mem : C → C → Prop} {pair : S mem → S mem → S mem}


private lemma swapPair (h : FiniteClassAxioms mem pair) (A : C) :
    ∃ D : C, ∀ x y : S mem, 
      mem (orderedPair pair x y).val D ↔ mem (orderedPair pair y x).val A := by
  obtain ⟨B, hB⟩ := h.b5 A
  obtain ⟨D, hD⟩ := h.b7 B
  obtain ⟨E, hE⟩ := h.b6 D
  obtain ⟨F, hF⟩ := h.b4 E
  obtain ⟨w⟩ := h.someSet
  refine ⟨F, fun x y => ?_⟩
  rw [hF]
  simp_rw [hE, hD, hB]
  exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨w, hz⟩⟩

private lemma firstDummy (h : FiniteClassAxioms mem pair) (A : C) :
    ∃ D : C, ∀ x y z : S mem, 
      mem (orderedPair pair (orderedPair pair x y) z).val D ↔ mem (orderedPair pair y z).val A := by
  obtain ⟨B, hB⟩ := h.b5 A
  obtain ⟨D, hD⟩ := h.b6 B
  exact ⟨D, fun x y z => (hD x y z).trans (hB (orderedPair pair y z) x)⟩

private lemma middleDummy (h : FiniteClassAxioms mem pair) (A : C) :
    ∃ D : C, ∀ x y z : S mem, 
      mem (orderedPair pair (orderedPair pair x y) z).val D ↔ mem (orderedPair pair x z).val A := by
  obtain ⟨B, hB⟩ := h.b5 A
  obtain ⟨D, hD⟩ := h.b7 B
  exact ⟨D, fun x y z => (hD x y z).trans (hB (orderedPair pair x z) y)⟩

private lemma lastUnary (h : FiniteClassAxioms mem pair) (A : C) :
    ∃ D : C, ∀ x y : S mem, 
      mem (orderedPair pair x y).val D ↔ mem y.val A := by
  obtain ⟨B, hB⟩ := h.b5 A
  obtain ⟨D, hD⟩ := swapPair h B
  exact ⟨D, fun x y => (hD x y).trans (hB y x)⟩

private lemma oppositeMembership (h : FiniteClassAxioms mem pair) (A B : C) :
    ∃ D : C, ∀ x : S mem, mem x.val D ↔ ¬ (mem x.val A ↔ mem x.val B) := by
  obtain ⟨A', hA'⟩ := h.b3 A
  obtain ⟨B', hB'⟩ := h.b3 B
  obtain ⟨P, hP⟩ := h.b2 A B'
  obtain ⟨Q, hQ⟩ := h.b2 B A'
  obtain ⟨P', hP'⟩ := h.b3 P
  obtain ⟨Q', hQ'⟩ := h.b3 Q
  obtain ⟨R, hR⟩ := h.b2 P' Q'
  obtain ⟨D, hD⟩ := h.b3 R
  refine ⟨D, fun x => ?_⟩
  rw [hD, hR, hP', hQ', hP, hQ, hA', hB']
  tauto

-- Extensionality constructs the class of equal pairs by excluding a distinguishing member.
private lemma equalityPairs (h : FiniteClassAxioms mem pair) :
    ∃ D : C, ∀ x y : S mem, 
      mem (orderedPair pair x y).val D ↔ x.val = y.val := by
  obtain ⟨A, hA⟩ := h.b1
  obtain ⟨E, hE⟩ := swapPair h A
  obtain ⟨B, hB⟩ := middleDummy h E
  obtain ⟨F, hF⟩ := firstDummy h E
  obtain ⟨R, hR⟩ := oppositeMembership h B F
  obtain ⟨Q, hQ⟩ := h.b4 R
  obtain ⟨D, hD⟩ := h.b3 Q
  refine ⟨D, fun x y => ?_⟩
  rw [hD, hQ]
  simp_rw [hR, hB, hF, hE, hA]
  constructor
  · intro hx
    apply h.extensionality
    intro z
    by_contra hz
    exact hx ⟨z, hz⟩
  · intro he
    simp [he]

private lemma diagonal (h : FiniteClassAxioms mem pair) (A : C) :
    ∃ D : C, ∀ x : S mem, mem x.val D ↔ mem (orderedPair pair x x).val A := by
  obtain ⟨E, hE⟩ := equalityPairs h
  obtain ⟨B, hB⟩ := h.b2 E A
  obtain ⟨D, hD⟩ := h.b4 B
  refine ⟨D, fun x => ?_⟩
  rw [hD]
  simp_rw [hB, hE]
  constructor
  · rintro ⟨y, he, hA⟩
    cases Subtype.ext he
    exact hA
  · intro hx
    exact ⟨x, rfl, hx⟩

private lemma constantClass (h : FiniteClassAxioms mem pair) (p : Prop) :
    ∃ A : C, ∀ x : S mem, mem x.val A ↔ p := by
  classical
  obtain ⟨E, _⟩ := h.b1
  obtain ⟨F, hF⟩ := h.b3 E
  obtain ⟨A, hA⟩ := h.b2 E F
  by_cases hp : p
  · obtain ⟨B, hB⟩ := h.b3 A
    exact ⟨B, fun x => by simp [hB, hA, hF, hp]⟩
  · exact ⟨A, fun x => by simp [hA, hF, hp]⟩

private lemma equalClass (h : FiniteClassAxioms mem pair) (a : C) :
    ∃ A : C, ∀ x : S mem, mem x.val A ↔ x.val = a := by
  classical
  by_cases ha : IsSet mem a
  · let y : S mem := ⟨a, ha⟩
    refine ⟨(pair y y).val, fun x => ?_⟩
    rw [h.pairing, or_self]
    exact ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  · obtain ⟨A, hA⟩ := constantClass h False
    refine ⟨A, fun x => ?_⟩
    rw [hA]
    exact ⟨False.elim, fun he => ha (he ▸ x.property)⟩

private lemma containsClass (h : FiniteClassAxioms mem pair) (a : C) :
    ∃ A : C, ∀ x : S mem, mem x.val A ↔ mem a x.val := by
  obtain ⟨E, hE⟩ := h.b1
  obtain ⟨R, hR⟩ := swapPair h E
  obtain ⟨Q, hQ⟩ := equalClass h a
  obtain ⟨D, hD⟩ := lastUnary h Q
  obtain ⟨F, hF⟩ := h.b2 R D
  obtain ⟨A, hA⟩ := h.b4 F
  refine ⟨A, fun x => ?_⟩
  rw [hA]
  simp_rw [hF, hR, hD, hE, hQ]
  exact ⟨fun ⟨_, hv, he⟩ => he ▸ hv, fun hx => ⟨⟨a, x.val, hx⟩, hx, rfl⟩⟩

private lemma unaryCoordinate (h : FiniteClassAxioms mem pair) (A : C)
    (n : ℕ) (i : Fin (n + 1)) :
    ∃ D : C, ∀ x : Fin (n + 1) → S mem, mem (tuple pair n x).val D ↔ mem (x i).val A := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    exact ⟨A, fun x => by simp [tuple, hi]⟩
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨B, hB⟩ := lastUnary h A
      exact ⟨B, fun x => hB (tuple pair n (x ∘ Fin.castSucc)) (x (Fin.last (n + 1)))⟩
    · obtain ⟨B, hB⟩ := ih j
      obtain ⟨D, hD⟩ := h.b5 B
      refine ⟨D, fun x => ?_⟩
      exact (hD _ _).trans (hB (x ∘ Fin.castSucc))

private lemma binaryLast (h : FiniteClassAxioms mem pair) (A : C)
    (n : ℕ) (i : Fin (n + 1)) :
    ∃ D : C, ∀ (x : Fin (n + 1) → S mem) (y : S mem),
      mem (orderedPair pair (tuple pair n x) y).val D ↔ mem (orderedPair pair (x i) y).val A := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    exact ⟨A, fun x y => by simp [tuple, hi]⟩
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨B, hB⟩ := firstDummy h A
      exact ⟨B, fun x y => hB (tuple pair n (x ∘ Fin.castSucc)) (x (Fin.last (n + 1))) y⟩
    · obtain ⟨B, hB⟩ := ih j
      obtain ⟨D, hD⟩ := middleDummy h B
      refine ⟨D, fun x y => ?_⟩
      exact (hD _ _ _).trans (hB (x ∘ Fin.castSucc) y)

private lemma binaryCoordinates (h : FiniteClassAxioms mem pair) (n : ℕ)
    (A : C) (i j : Fin (n + 1)) :
    ∃ D : C, ∀ x : Fin (n + 1) → S mem, mem (tuple pair n x).val D ↔ mem (orderedPair pair (x i) (x j)).val A := by
  induction n generalizing A with
  | zero =>
    obtain ⟨D, hD⟩ := diagonal h A
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    exact ⟨D, fun x => by simpa [tuple, hi, hj] using hD (x 0)⟩
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · obtain ⟨B, hB⟩ := diagonal h A
        obtain ⟨D, hD⟩ := unaryCoordinate h B (n + 1) (Fin.last (n + 1))
        exact ⟨D, fun x => (hD x).trans (hB _)⟩
      · obtain ⟨B, hB⟩ := swapPair h A
        obtain ⟨D, hD⟩ := binaryLast h B n j'
        exact ⟨D, fun x => (hD (x ∘ Fin.castSucc) (x (Fin.last (n + 1)))).trans (hB _ _)⟩
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · obtain ⟨D, hD⟩ := binaryLast h A n i'
        exact ⟨D, fun x => hD (x ∘ Fin.castSucc) (x (Fin.last (n + 1)))⟩
      · obtain ⟨B, hB⟩ := ih A i' j'
        obtain ⟨D, hD⟩ := h.b5 B
        exact ⟨D, fun x => (hD _ _).trans (hB (x ∘ Fin.castSucc))⟩

private lemma memberFormula (h : FiniteClassAxioms mem pair) {n m : ℕ} (p : Fin m → C)
    (i j : Variable n m) :
    ∃ A : C, ∀ x : Fin (n + 1) → S mem,
      mem (tuple pair n x).val A ↔ mem (value x p i) (value x p j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      obtain ⟨E, hE⟩ := h.b1
      obtain ⟨A, hA⟩ := binaryCoordinates h n E i j
      exact ⟨A, fun x => (hA x).trans (hE _ _)⟩
    | inr j =>
      exact unaryCoordinate h (p j) n i
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨B, hB⟩ := containsClass h (p i)
      obtain ⟨A, hA⟩ := unaryCoordinate h B n j
      exact ⟨A, fun x => (hA x).trans (hB _)⟩
    | inr j =>
      obtain ⟨B, hB⟩ := constantClass h (mem (p i) (p j))
      obtain ⟨A, hA⟩ := unaryCoordinate h B n 0
      exact ⟨A, fun x => (hA x).trans (hB _)⟩

private lemma equalFormula (h : FiniteClassAxioms mem pair) {n m : ℕ} (p : Fin m → C)
    (i j : Variable n m) :
    ∃ A : C, ∀ x : Fin (n + 1) → S mem,
      mem (tuple pair n x).val A ↔ value x p i = value x p j := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      obtain ⟨E, hE⟩ := equalityPairs h
      obtain ⟨A, hA⟩ := binaryCoordinates h n E i j
      exact ⟨A, fun x => (hA x).trans (hE _ _)⟩
    | inr j =>
      obtain ⟨B, hB⟩ := equalClass h (p j)
      obtain ⟨A, hA⟩ := unaryCoordinate h B n i
      exact ⟨A, fun x => (hA x).trans (hB _)⟩
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨B, hB⟩ := equalClass h (p i)
      obtain ⟨A, hA⟩ := unaryCoordinate h B n j
      exact ⟨A, fun x => (hA x).trans ((hB _).trans eq_comm)⟩
    | inr j =>
      obtain ⟨B, hB⟩ := constantClass h (p i = p j)
      obtain ⟨A, hA⟩ := unaryCoordinate h B n 0
      exact ⟨A, fun x => (hA x).trans (hB _)⟩

private lemma tuple_snoc {n : ℕ} (x : Fin (n + 1) → S mem) (y : S mem) :
    tuple pair (n + 1) (Fin.snoc x y) = (orderedPair pair (tuple pair n x) y) := by
  simp [tuple, Function.comp_def]

private lemma comprehension (h : FiniteClassAxioms mem pair) {n m : ℕ}
    (p : Fin m → C) (φ : Predicative m n) :
    ∃ A : C, ∀ x : Fin (n + 1) → S mem, mem (tuple pair n x).val A ↔ realize mem p φ x := by
  induction φ with
  | member i j => exact memberFormula h p i j
  | equal i j => exact equalFormula h p i j
  | neg q ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := h.b3 A
    exact ⟨D, fun x => (hD _).trans (not_congr (hA x))⟩
  | conj q r ihq ihr =>
    obtain ⟨A, hA⟩ := ihq
    obtain ⟨B, hB⟩ := ihr
    obtain ⟨D, hD⟩ := h.b2 A B
    exact ⟨D, fun x => (hD _).trans ((hA x).and (hB x))⟩
  | @existsSet n q ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := h.b4 A
    refine ⟨D, fun x => (hD _).trans ?_⟩
    exact exists_congr fun y => by simpa only [tuple_snoc] using hA (Fin.snoc x y)

end OMA.S_mo_245644

theorem OMA.solution : type_of% @OMA.S_mo_245644.main := by
  intro C mem pair h n m p φ
  exact OMA.S_mo_245644.comprehension h p φ
