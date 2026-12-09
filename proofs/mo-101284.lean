import OMAStatements.S_mo_101284

namespace OMA.S_mo_101284

open Relation

private theorem reachRefl {s : Set Configuration} {a : Configuration}
    (ha : a ∈ s) : reachInside s a a :=
  ⟨ha, ha, .refl⟩

private theorem reachStep {s : Set Configuration} {a b : Configuration}
    (ha : a ∈ s) (hb : b ∈ s) (h : lamplighter.Adj a b) : reachInside s a b :=
  ⟨ha, hb, .single ⟨h, ha, hb⟩⟩

private theorem reachTrans {s : Set Configuration} {a b c : Configuration}
    (h₁ : reachInside s a b) (h₂ : reachInside s b c) : reachInside s a c :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

private theorem reachSymm {s : Set Configuration} {a b : Configuration}
    (h : reachInside s a b) : reachInside s b a := by
  refine ⟨h.2.1, h.1, ?_⟩
  apply ReflTransGen.swap
  exact ReflTransGen.mono (fun _ _ ⟨hadj, ha, hb⟩ => ⟨hadj.symm, hb, ha⟩) _ _ h.2.2

private theorem reachMono {s t : Set Configuration} {a b : Configuration}
    (hst : s ⊆ t) (h : reachInside s a b) : reachInside t a b :=
  ⟨hst h.1, hst h.2.1,
    ReflTransGen.mono (fun _ _ ⟨hadj, ha, hb⟩ => ⟨hadj, hst ha, hst hb⟩) _ _ h.2.2⟩

private theorem adjSame (A : Finset ℤ) (p q : ℤ)
    (h : q = p + 1 ∨ p = q + 1) : lamplighter.Adj (A, p) (A, q) :=
  ⟨h, fun _ _ _ => Iff.rfl⟩

private theorem moveForward (s : Set Configuration) (A : Finset ℤ) (p : ℤ) (k : ℕ)
    (h : ∀ j : ℕ, j ≤ k → (A, p + j) ∈ s) : reachInside s (A, p) (A, p + k) := by
  induction k with
  | zero =>
    simpa using reachRefl (h 0 (by omega))
  | succ k ih =>
    have hp := ih (fun j hj => h j (by omega))
    exact reachTrans hp
      (reachStep (h k (by omega)) (h (k + 1) (by omega))
        (adjSame _ _ _ (.inl (by push_cast; ring))))

private theorem moveRightTo {s : Set Configuration} {A : Finset ℤ} {p q : ℤ}
    (hpq : p ≤ q) (h : ∀ z : ℤ, p ≤ z → z ≤ q → (A, z) ∈ s) :
    reachInside s (A, p) (A, q) := by
  have he : p + ((q - p).toNat : ℤ) = q := by omega
  rw [← he]
  exact moveForward s A p (q - p).toNat (fun j hj => h _ (by omega) (by omega))

private theorem moveAnywhere {s : Set Configuration} {A : Finset ℤ}
    (h : ∀ z : ℤ, (A, z) ∈ s) (p q : ℤ) : reachInside s (A, p) (A, q) := by
  rcases le_total p q with hpq | hqp
  · exact moveRightTo hpq (fun z _ _ => h z)
  · exact reachSymm (moveRightTo hqp (fun z _ _ => h z))

private theorem switchAt {s : Set Configuration} {A B : Finset ℤ} (i : ℤ)
    (ha : (A, i) ∈ s) (hb₁ : (B, i + 1) ∈ s) (hb : (B, i) ∈ s)
    (h : ∀ j : ℤ, j ≠ i → (j ∈ A ↔ j ∈ B)) :
    reachInside s (A, i) (B, i) := by
  exact reachTrans (reachStep ha hb₁ ⟨.inl rfl, fun j hj _ => h j hj⟩)
    (reachStep hb₁ hb (adjSame _ _ _ (.inr rfl)))

private theorem clearLamps {s : Set Configuration} (P : Finset ℤ → Prop)
    (h : ∀ A : Finset ℤ, P A → ∀ z : ℤ, (A, z) ∈ s)
    (keep extra : Finset ℤ) (hP : P keep) (hkeep : ∀ A, keep ⊆ A → P A)
    (p q : ℤ) : reachInside s (keep ∪ extra, p) (keep, q) := by
  classical
  induction extra using Finset.induction generalizing p with
  | empty => simpa using moveAnywhere (h keep hP) p q
  | @insert i extra _ ih =>
    let B := keep ∪ extra
    have hB : P B := hkeep B Finset.subset_union_left
    have hinsert : P (keep ∪ insert i extra) := hkeep _ Finset.subset_union_left
    have hswitch : reachInside s (keep ∪ insert i extra, i) (B, i) := by
      apply switchAt i (h _ hinsert i) (h B hB (i + 1)) (h B hB i)
      intro j hj
      simp [B, hj]
    exact reachTrans (moveAnywhere (h _ hinsert) p i) (reachTrans hswitch (ih i))

private theorem connected_lamplighter : lamplighter.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨origin⟩⟩
  intro a b
  have h (v : Configuration) : reachInside Set.univ v origin := by
    rcases v with ⟨A, p⟩
    simpa [origin] using
      clearLamps (s := Set.univ) (fun _ => True) (fun _ _ _ => Set.mem_univ _)
        ∅ A trivial (fun _ _ => trivial) p 0
  exact (lamplighter.reachable_iff_reflTransGen a b).2
    (ReflTransGen.mono (fun _ _ hab => hab.1) _ _
      (reachTrans (h a) (reachSymm (h b))).2.2)

private noncomputable def lampBox (n : ℕ) : Finset Configuration :=
  (Finset.Icc (-(n : ℤ)) n).powerset ×ˢ Finset.Icc (-(n : ℤ)) n

private theorem outsideBox_of_lamp {n : ℕ} {A : Finset ℤ} {p i : ℤ}
    (hi : i ∈ A) (hf : i ∉ Finset.Icc (-(n : ℤ)) n) :
    (A, p) ∉ lampBox n := by
  intro h
  exact hf ((Finset.mem_powerset.1 (Finset.mem_product.1 h).1) hi)

private theorem outsideBox_reach_anchor (n : ℕ) (a : Configuration) (ha : a ∉ lampBox n) :
    reachInside ((↑(lampBox n) : Set Configuration)ᶜ) a ({(n : ℤ) + 1}, (n : ℤ) + 1) := by
  classical
  let s := (↑(lampBox n) : Set Configuration)ᶜ
  let anchor : ℤ := n + 1
  rcases a with ⟨A, p⟩
  have hReach (B : Finset ℤ) (q i : ℤ)
      (hi : i ∈ B) (hfar : i ∉ Finset.Icc (-(n : ℤ)) n) :
      reachInside s (B, q) ({anchor}, anchor) := by
    have hB (z : ℤ) : (B, z) ∈ s := outsideBox_of_lamp hi hfar
    have hInsert (z : ℤ) : (insert anchor B, z) ∈ s :=
      outsideBox_of_lamp (Finset.mem_insert_of_mem hi) hfar
    refine reachTrans (moveAnywhere hB q anchor) (reachTrans
      (switchAt anchor (hB anchor) (hInsert _) (hInsert anchor) (by
        intro j hj
        simp [hj])) ?_)
    have hfAnchor : anchor ∉ Finset.Icc (-(n : ℤ)) n := by
      simp [anchor, Finset.mem_Icc]
    simpa [Finset.singleton_union] using
      clearLamps (s := s) (fun D => anchor ∈ D)
        (fun D hD z => outsideBox_of_lamp hD hfAnchor)
        {anchor} B (Finset.mem_singleton_self anchor)
        (fun D hD => hD (Finset.mem_singleton_self anchor)) anchor anchor
  by_cases hA : A ⊆ Finset.Icc (-(n : ℤ)) n
  · have hp : p ∉ Finset.Icc (-(n : ℤ)) n := by
      intro hp
      exact ha (Finset.mem_product.2 ⟨Finset.mem_powerset.2 hA, hp⟩)
    refine reachTrans (reachStep ha
      (outsideBox_of_lamp (p := p + 1) (Finset.mem_insert_self p A) hp)
      ⟨.inl rfl, ?_⟩) (hReach (insert p A) (p + 1) p (by simp) hp)
    intro j hj _
    simp [hj]
  · obtain ⟨i, hi, hf⟩ := Finset.not_subset.1 hA
    exact hReach A p i hi hf

private theorem lamplighter_oneEnd : oneEnd := by
  classical
  intro K hK
  let n := hK.toFinset.sup fun v => max v.2.natAbs (v.1.sup Int.natAbs)
  have hKbox : K ⊆ (↑(lampBox n) : Set Configuration) := by
    intro v hv
    have hn : max v.2.natAbs (v.1.sup Int.natAbs) ≤ n :=
      Finset.le_sup (f := fun v : Configuration => max v.2.natAbs (v.1.sup Int.natAbs))
        (hK.mem_toFinset.2 hv)
    apply Finset.mem_product.2
    refine ⟨Finset.mem_powerset.2 ?_, ?_⟩
    · intro i hi
      have hi' : i.natAbs ≤ n :=
        (Finset.le_sup (f := Int.natAbs) hi).trans ((le_max_right _ _).trans hn)
      apply Finset.mem_Icc.2
      exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast hi')
    · have hp : v.2.natAbs ≤ n := (le_max_left _ _).trans hn
      apply Finset.mem_Icc.2
      exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast hp)
  refine ⟨↑(lampBox n), (lampBox n).finite_toSet, hKbox, ?_⟩
  intro a b ha hb
  have hOutside : ((↑(lampBox n) : Set Configuration)ᶜ) ⊆ Kᶜ := by
    intro v hv hk
    exact hv (hKbox hk)
  exact reachMono hOutside
    (reachTrans (outsideBox_reach_anchor n a ha) (reachSymm (outsideBox_reach_anchor n b hb)))

private theorem cursorBounds {a b : Configuration} (w : lamplighter.Walk a b) :
    a.2 - b.2 ≤ (w.length : ℤ) ∧ b.2 - a.2 ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons h w ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    rcases h.1 with h | h <;> omega

private theorem litLampBound {a b : Configuration} (w : lamplighter.Walk a b) (i : ℤ)
    (ha : i ∉ a.1) (hb : i ∈ b.1) :
    2 * i - a.2 - b.2 ≤ (w.length : ℤ) := by
  induction w with
  | nil => exact (ha hb).elim
  | @cons a m b h w ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    by_cases hm : i ∈ m.1
    · have hp : i = a.2 ∨ i = m.2 := by
        by_contra hn
        push Not at hn
        exact ha ((h.2 i hn.1 hn.2).2 hm)
      have hw := (cursorBounds w).1
      rcases hp with hp | hp <;> rcases h.1 with hs | hs <;> omega
    · have hw := ih hm hb
      rcases h.1 with hs | hs <;> omega

private theorem distCursor (a : Configuration) :
    -(lamplighter.dist origin a : ℤ) ≤ a.2 ∧
      a.2 ≤ (lamplighter.dist origin a : ℤ) := by
  obtain ⟨w, hw⟩ := connected_lamplighter.exists_walk_length_eq_dist origin a
  have h := cursorBounds w
  rw [hw] at h
  change 0 - a.2 ≤ _ ∧ a.2 - 0 ≤ _ at h
  omega

private theorem distLamp {a : Configuration} {i : ℤ} (hi : i ∈ a.1) :
    2 * i - a.2 ≤ (lamplighter.dist origin a : ℤ) := by
  obtain ⟨w, hw⟩ := connected_lamplighter.exists_walk_length_eq_dist origin a
  have h := litLampBound w i (by simp [origin]) hi
  rw [hw] at h
  simpa [origin] using h

private theorem forwardWalk (A : Finset ℤ) (k : ℕ)
    (hA : ∀ i ∈ A, 0 ≤ i ∧ i ≤ (k : ℤ))
    (hk : k = 0 → A = ∅) :
    ∃ w : lamplighter.Walk origin (A, (k : ℤ)), w.length = k := by
  induction k generalizing A with
  | zero =>
    have hA0 := hk rfl
    subst A
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    let B := if k = 0 then ∅ else A.filter (fun i => i ≤ (k : ℤ))
    have hB : ∀ i ∈ B, 0 ≤ i ∧ i ≤ (k : ℤ) := by
      intro i hi
      by_cases hz : k = 0
      · simp [B, hz] at hi
      · have hm : i ∈ A ∧ i ≤ (k : ℤ) := by simpa [B, hz] using hi
        exact ⟨(hA i hm.1).1, hm.2⟩
    obtain ⟨w, hw⟩ := ih B hB (by intro h; simp [B, h])
    have he : lamplighter.Adj (B, (k : ℤ)) (A, (k + 1 : ℕ)) := by
      refine ⟨.inl (by push_cast; ring), ?_⟩
      intro i hi hj
      by_cases hz : k = 0
      · have hni : i ∉ A := by
          intro hm
          have hb := hA i hm
          change i ≠ (k : ℤ) at hi
          change i ≠ ((k + 1 : ℕ) : ℤ) at hj
          omega
        simp [B, hz, hni]
      · have hib : i ∈ A → i ≤ (k : ℤ) := by
          intro hm
          have hb := (hA i hm).2
          change i ≠ ((k + 1 : ℕ) : ℤ) at hj
          omega
        simpa [B, hz] using hib
    exact ⟨w.append he.toWalk, by simp [hw]⟩

private theorem dist_le_cursor {A : Finset ℤ} {k : ℕ}
    (hA : ∀ i ∈ A, 0 ≤ i ∧ i ≤ (k : ℤ)) (hk : k = 0 → A = ∅) :
    lamplighter.dist origin (A, (k : ℤ)) ≤ k := by
  obtain ⟨w, hw⟩ := forwardWalk A k hA hk
  simpa only [hw] using lamplighter.dist_le w

private theorem emptySideWalk (k : ℕ) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    ∃ w : lamplighter.Walk origin (∅, (k : ℤ) * d), w.length = k := by
  induction k with
  | zero =>
    have hzero : ((∅, ((0 : ℕ) : ℤ) * d) : Configuration) = origin := by simp [origin]
    rw [hzero]
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have h := adjSame ∅ ((k : ℤ) * d) (((k + 1 : ℕ) : ℤ) * d) (by
      rcases hd with rfl | rfl <;> push_cast <;> omega)
    exact ⟨w.append h.toWalk, by simp [hw]⟩

private theorem distEmptySide (k : ℕ) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    lamplighter.dist origin (∅, (k : ℤ) * d) = k := by
  obtain ⟨w, hw⟩ := emptySideWalk k d hd
  have hu := lamplighter.dist_le w
  rw [hw] at hu
  have hl := distCursor (∅, (k : ℤ) * d)
  rcases hd with rfl | rfl <;> simp at hl hu ⊢ <;> omega

private theorem emptyRay (R k : ℕ) (hR : R < k) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    (∅, (k : ℤ) * d) ∈ outsideUnbounded R := by
  intro T
  let j := k + T + 1
  refine ⟨(∅, (j : ℤ) * d), by rw [distEmptySide j d hd]; dsimp [j]; omega, ?_⟩
  have hp (u : ℕ) (hu : k ≤ u) :
      (∅, (u : ℤ) * d) ∈ {v | R < lamplighter.dist origin v} := by
    change R < lamplighter.dist origin (∅, (u : ℤ) * d)
    rw [distEmptySide u d hd]
    omega
  have hpath (l : ℕ) : reachInside {v | R < lamplighter.dist origin v}
      (∅, (k : ℤ) * d) (∅, ((k + l : ℕ) : ℤ) * d) := by
    induction l with
    | zero => simpa using reachRefl (hp k le_rfl)
    | succ l ih =>
      refine reachTrans ih (reachStep (hp (k + l) (by omega))
        (hp (k + (l + 1)) (by omega)) (adjSame _ _ _ ?_))
      rcases hd with rfl | rfl <;> push_cast <;> omega
  simpa [j, Nat.add_assoc] using hpath (T + 1)

private def remainsRight (n : ℕ) (a : Configuration) : Prop :=
  0 < a.2 ∧ (∀ i ∈ a.1, 0 ≤ i) ∧
    (a.2 < (n : ℤ) → ∃ i ∈ a.1, (n : ℤ) ≤ i)

private theorem remainsRight_step {n C : ℕ} (hn : 2 ≤ n) (hC : C < n)
    {a b : Configuration} (ha : remainsRight n a)
    (hb : b ∈ annulus (n - 1) C) (h : lamplighter.Adj a b) :
    remainsRight n b := by
  have hpos : 0 < b.2 := by
    by_contra hnot
    have hzero : b.2 = 0 := by
      have hp := ha.1
      rcases h.1 with hs | hs <;> omega
    have haone : a.2 = 1 := by
      have hp := ha.1
      rcases h.1 with hs | hs <;> omega
    obtain ⟨i, hi, hni⟩ := ha.2.2 (by rw [haone]; omega)
    have hib := (h.2 i (by omega) (by omega)).1 hi
    have hl := distLamp hib
    have hu : lamplighter.dist origin b ≤ n - 1 + C := hb.2
    omega
  have hsupp : ∀ i ∈ b.1, 0 ≤ i := by
    intro i hi
    by_contra hnegative
    have hpa := ha.1
    exact hnegative (ha.2.1 i ((h.2 i (by omega) (by omega)).2 hi))
  refine ⟨hpos, hsupp, ?_⟩
  intro hbn
  by_cases han : a.2 < (n : ℤ)
  · obtain ⟨i, hi, hni⟩ := ha.2.2 han
    exact ⟨i, (h.2 i (by omega) (by omega)).1 hi, hni⟩
  · by_contra hnone
    push Not at hnone
    have hcursor : b.2 = ((n - 1 : ℕ) : ℤ) := by
      rcases h.1 with hstep | hstep <;> omega
    have hle : lamplighter.dist origin b ≤ n - 1 := by
      rcases b with ⟨B, p⟩
      change p = ((n - 1 : ℕ) : ℤ) at hcursor
      subst p
      refine dist_le_cursor (fun i hi => ⟨hsupp i hi, ?_⟩) (by omega)
      have hi' := hnone i hi
      omega
    obtain ⟨_, _, hout⟩ := hb.1 0
    have hl : n - 1 < lamplighter.dist origin b := hout.1
    omega

private theorem disconnectedAnnulus (C : ℕ) (hC : 0 < C) :
    ∃ (R : ℕ) (a b : Configuration),
      a ∈ annulus R C ∧ b ∈ annulus R C ∧
        lamplighter.dist origin a = R + 1 ∧ lamplighter.dist origin b = R + 1 ∧
        ¬ reachInside (annulus R C) a b := by
  let n := C + 1
  let a : Configuration := (∅, (n : ℤ) * 1)
  let b : Configuration := (∅, (n : ℤ) * (-1))
  have ha : lamplighter.dist origin a = n := distEmptySide n 1 (.inl rfl)
  have hb : lamplighter.dist origin b = n := distEmptySide n (-1) (.inr rfl)
  have hR : n - 1 < n := by dsimp [n]; omega
  refine ⟨n - 1, a, b, ⟨emptyRay (n - 1) n hR 1 (.inl rfl), ?_⟩,
    ⟨emptyRay (n - 1) n hR (-1) (.inr rfl), ?_⟩, by omega, by omega, ?_⟩
  · change lamplighter.dist origin a ≤ n - 1 + C
    omega
  · change lamplighter.dist origin b ≤ n - 1 + C
    omega
  · intro hreach
    have invariant (v : Configuration)
        (hwalk : ReflTransGen (fun x y =>
          lamplighter.Adj x y ∧ x ∈ annulus (n - 1) C ∧ y ∈ annulus (n - 1) C) a v) :
        remainsRight n v := by
      induction hwalk with
      | refl =>
        have hn : 0 < n := by dsimp [n]; omega
        simp [a, remainsRight, hn]
      | tail _ hstep ih =>
        exact remainsRight_step (by dsimp [n]; omega) (by simp [n]) ih hstep.2.2 hstep.1
    have hp := (invariant b hreach.2.2).1
    change 0 < (n : ℤ) * (-1) at hp
    omega

end OMA.S_mo_101284

open OMA.S_mo_101284 in
theorem OMA.solution : type_of% @OMA.S_mo_101284.main :=
  ⟨connected_lamplighter, lamplighter_oneEnd, disconnectedAnnulus⟩
