import OMAStatements.S_mo_334931

open Set

namespace OMA.S_mo_334931

/- The atoms 0, 1, and 2 are the identity, the flexible atom, and the marker.
   The remaining atoms form a chain whose adjacency is recorded by the marker. -/
private def adjacent (a b : ℕ) : Prop :=
  3 ≤ a ∧ 3 ≤ b ∧ (a + 1 = b ∨ b + 1 = a)

private def compatible (a b c : ℕ) : Prop :=
  if a = 0 ∨ b = 0 ∨ c = 0 then
    (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)
  else
    a = 1 ∨ b = 1 ∨ c = 1 ∨ a = b ∨ b = c ∨ c = a ∨
      (a = 2 ∧ adjacent b c) ∨ (b = 2 ∧ adjacent a c) ∨
      (c = 2 ∧ adjacent a b)

private theorem compatible_swap (a b c : ℕ) :
    compatible a b c ↔ compatible b a c := by
  simp only [compatible, adjacent]
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0
  · rw [if_pos h, if_pos (by tauto : b = 0 ∨ a = 0 ∨ c = 0)]
    aesop
  · rw [if_neg h, if_neg (by tauto : ¬ (b = 0 ∨ a = 0 ∨ c = 0))]
    aesop

private theorem compatible_rotate (a b c : ℕ) :
    compatible a b c ↔ compatible b c a := by
  simp only [compatible, adjacent]
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0
  · rw [if_pos h, if_pos (by tauto : b = 0 ∨ c = 0 ∨ a = 0)]
    aesop
  · rw [if_neg h, if_neg (by tauto : ¬ (b = 0 ∨ c = 0 ∨ a = 0))]
    aesop

private theorem compatible_identity (a b : ℕ) : compatible 0 a b ↔ a = b := by
  simp [compatible]
  aesop

private theorem compatible_middle_identity (a b : ℕ) : compatible a 0 b ↔ a = b := by
  rw [compatible_swap, compatible_identity]

private theorem compatible_last_identity (a b : ℕ) : compatible a b 0 ↔ a = b := by
  rw [compatible_rotate, compatible_middle_identity, eq_comm]

private theorem compatible_flexible {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hf : a = 1 ∨ b = 1 ∨ c = 1) : compatible a b c := by
  simp only [compatible, ha, hb, hc, false_or, if_false]
  tauto

private theorem compatible_repeat {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    compatible a a b := by
  by_cases hb : b = 0
  · subst b
    exact (compatible_last_identity a a).2 rfl
  · simp [compatible, ha, hb]

private theorem compatible_assoc (a b c d : ℕ) :
    (∃ t, compatible a b t ∧ compatible t c d) ↔
      (∃ t, compatible b c t ∧ compatible a t d) := by
  by_cases ha : a = 0
  · subst a
    simp [compatible_identity]
  by_cases hb : b = 0
  · subst b
    simp [compatible_middle_identity, compatible_identity]
  by_cases hc : c = 0
  · subst c
    simp [compatible_middle_identity]
  by_cases hd : d = 0
  · subst d
    simp [compatible_last_identity, eq_comm, compatible_rotate a b c]
  constructor
  · intro _
    exact ⟨1, compatible_flexible hb hc (by decide) (Or.inr (Or.inr rfl)),
      compatible_flexible ha (by decide) hd (Or.inr (Or.inl rfl))⟩
  · intro _
    exact ⟨1, compatible_flexible ha hb (by decide) (Or.inr (Or.inr rfl)),
      compatible_flexible (by decide) hc hd (Or.inl rfl)⟩

private def compose (s t : Set ℕ) : Set ℕ :=
  {c | ∃ a ∈ s, ∃ b ∈ t, compatible a b c}

private theorem mem_compose {s t : Set ℕ} {c : ℕ} :
    c ∈ compose s t ↔ ∃ a ∈ s, ∃ b ∈ t, compatible a b c := Iff.rfl

private theorem compose_assoc (s t u : Set ℕ) :
    compose (compose s t) u = compose s (compose t u) := by
  ext d
  simp only [mem_compose]
  constructor
  · rintro ⟨e, ⟨a, ha, b, hb, hab⟩, c, hc, hec⟩
    obtain ⟨f, hbc, haf⟩ := (compatible_assoc a b c d).1 ⟨e, hab, hec⟩
    exact ⟨a, ha, f, ⟨b, hb, c, hc, hbc⟩, haf⟩
  · rintro ⟨a, ha, f, ⟨b, hb, c, hc, hbc⟩, haf⟩
    obtain ⟨e, hab, hec⟩ := (compatible_assoc a b c d).2 ⟨f, hbc, haf⟩
    exact ⟨e, ⟨a, ha, b, hb, hab⟩, c, hc, hec⟩

private theorem compose_comm (s t : Set ℕ) : compose s t = compose t s := by
  ext c
  simp only [mem_compose]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨b, hb, a, ha, (compatible_swap a b c).1 h⟩
  · rintro ⟨b, hb, a, ha, h⟩
    exact ⟨a, ha, b, hb, (compatible_swap b a c).1 h⟩

private theorem compose_one (s : Set ℕ) : compose s {0} = s := by
  ext c
  simp [mem_compose, compatible_middle_identity]

private theorem one_compose (s : Set ℕ) : compose {0} s = s := by
  rw [compose_comm, compose_one]

private theorem compose_union (s t u : Set ℕ) :
    compose (s ∪ t) u = compose s u ∪ compose t u := by
  ext x
  simp only [mem_compose, Set.mem_union]
  constructor
  · rintro ⟨a, ha | ha, b, hb, h⟩
    · exact Or.inl ⟨a, ha, b, hb, h⟩
    · exact Or.inr ⟨a, ha, b, hb, h⟩
  · rintro (⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩)
    · exact ⟨a, Or.inl ha, b, hb, h⟩
    · exact ⟨a, Or.inr ha, b, hb, h⟩

private theorem compose_tarski (s t : Set ℕ) :
    compose s (compose s t)ᶜ ∪ tᶜ = tᶜ := by
  apply union_eq_right.mpr
  rintro c ⟨a, ha, b, hb, h⟩ hc
  apply hb
  exact ⟨a, ha, c, hc, ((compatible_rotate a b c).trans
    ((compatible_rotate b c a).trans (compatible_swap c a b))).1 h⟩

private theorem compose_self_eq_univ {s : Set ℕ} {a : ℕ} (ha : a ∈ s) (h : a ≠ 0) :
    compose s s = univ := by
  apply eq_univ_of_forall
  intro b
  exact ⟨a, ha, a, ha, compatible_repeat h b⟩

private theorem univ_compose_eq_univ {s : Set ℕ} {a : ℕ} (ha : a ∈ s) (h : a ≠ 0) :
    compose univ s = univ := by
  apply eq_univ_of_forall
  intro b
  exact ⟨a, mem_univ _, a, ha, compatible_repeat h b⟩

private inductive Generated : Set ℕ → Prop
  | identity : Generated {0}
  | flexible : Generated {1}
  | marker : Generated {2}
  | first : Generated {3}
  | union {s t} : Generated s → Generated t → Generated (s ∪ t)
  | compl {s} : Generated s → Generated sᶜ
  | mul {s t} : Generated s → Generated t → Generated (compose s t)

private theorem Generated.empty : Generated ∅ := by
  simpa using (Generated.identity.union Generated.identity.compl).compl

private theorem Generated.sdiff {s t : Set ℕ} (hs : Generated s) (ht : Generated t) :
    Generated (s \ t) := by
  simpa only [compl_union, compl_compl, diff_eq] using (hs.compl.union ht).compl

private def algebra : BooleanSubalgebra (Set ℕ) where
  carrier := {s | Generated s}
  supClosed' := by
    intro s hs t ht
    exact Generated.union hs ht
  infClosed' := by
    intro s hs t ht
    simpa using (Generated.union (Generated.compl hs) (Generated.compl ht)).compl
  compl_mem' := Generated.compl
  bot_mem' := Generated.empty

private abbrev R := ↥algebra

private instance : Monoid R where
  mul s t := ⟨compose s.val t.val, Generated.mul s.property t.property⟩
  one := ⟨{0}, Generated.identity⟩
  mul_assoc s t u := Subtype.ext (compose_assoc s.val t.val u.val)
  one_mul s := Subtype.ext (one_compose s.val)
  mul_one s := Subtype.ext (compose_one s.val)

private theorem marker_output {k : ℕ} (hk : 3 ≤ k) (x : ℕ) :
    compatible 2 k x ↔ x = 1 ∨ x = 2 ∨ x = k ∨ adjacent k x := by
  by_cases hx : x = 0
  · subst x
    simp [compatible_last_identity, adjacent, show 2 ≠ k by omega, show (0 : ℕ) ≠ k by omega]
  · simp only [compatible, show (2 : ℕ) ≠ 0 by decide, show k ≠ 0 by omega, hx,
      false_or, if_false, show (2 : ℕ) ≠ 1 by decide, show k ≠ 1 by omega,
      show (2 : ℕ) ≠ k by omega, show k ≠ 2 by omega, true_and, false_and, or_false]
    simp only [show ¬adjacent 2 k by simp [adjacent], and_false, or_false]
    aesop

private theorem marker_compose {k : ℕ} (hk : 3 ≤ k) {x : ℕ} :
    x ∈ compose {2} {k} ↔ x = 1 ∨ x = 2 ∨ x = k ∨ adjacent k x := by
  simpa only [mem_compose, Set.mem_singleton_iff, exists_eq_left] using marker_output hk x

private theorem first_step : compose {2} {3} \ ({1} ∪ {2} ∪ {3}) = ({4} : Set ℕ) := by
  ext x
  simp only [Set.mem_diff, marker_compose (by decide : 3 ≤ (3 : ℕ)), Set.mem_union,
    Set.mem_singleton_iff, adjacent]
  omega

private theorem next_step (n : ℕ) :
    compose {2} {n+4} \ ({1} ∪ {2} ∪ {n+4} ∪ {n+3}) = ({n+5} : Set ℕ) := by
  ext x
  simp only [Set.mem_diff, marker_compose (by omega : 3 ≤ n+4), Set.mem_union,
    Set.mem_singleton_iff, adjacent]
  omega

private theorem rung (n : ℕ) : Generated {n+3} := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact Generated.first
    · rw [show 1 + 3 = 4 by decide, ← first_step]
      exact (Generated.marker.mul Generated.first).sdiff
        ((Generated.flexible.union Generated.marker).union Generated.first)
    · have hp : Generated {n+3} := ih n (by omega)
      have hc : Generated {n+4} := ih (n+1) (by omega)
      rw [show n + 1 + 1 + 3 = n + 5 by omega, ← next_step]
      exact (Generated.marker.mul hc).sdiff
        (((Generated.flexible.union Generated.marker).union hc).union hp)

private theorem infinite_R : Infinite R := by
  apply Infinite.of_injective (f := fun n : ℕ ↦ (⟨{n+3}, rung n⟩ : R))
  intro a b h
  have he : ({a+3} : Set ℕ) = {b+3} := congrArg Subtype.val h
  have hmem : a+3 ∈ ({b+3} : Set ℕ) := he ▸ Set.mem_singleton (a+3)
  have hab := Set.mem_singleton_iff.mp hmem
  omega

private noncomputable def generators : Finset R := by
  classical
  exact {⟨{1}, Generated.flexible⟩, ⟨{2}, Generated.marker⟩, ⟨{3}, Generated.first⟩}

private theorem generated_R : Generates (id : R → R) generators := by
  classical
  intro s hgen hone hsup hcompl hmul _
  apply Set.eq_univ_of_forall
  rintro ⟨a, ha⟩
  induction ha with
  | identity => exact hone
  | flexible => apply hgen; simp [generators]
  | marker => apply hgen; simp [generators]
  | first => apply hgen; simp [generators]
  | union _ _ ihs iht => exact hsup _ ihs _ iht
  | compl _ ih => exact hcompl _ ih
  | mul _ _ ihs iht => exact hmul _ ihs _ iht

private theorem finite_pow (p : R) : (Set.range fun n : ℕ ↦ p^n).Finite := by
  classical
  have hf : ({1, p, p^2} : Set R).Finite :=
    Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton (p^2)))
  apply hf.subset
  rintro x ⟨n, rfl⟩
  rcases n with _ | _ | n
  · simp
  · simp
  right
  right
  apply Set.mem_singleton_iff.mpr
  change p ^ (n+1+1) = p ^ 2
  by_cases h : ∃ a ∈ p.val, a ≠ 0
  · obtain ⟨a, ha, hne⟩ := h
    have hs : (p ^ 2).val = univ := by
      rw [pow_two]
      exact compose_self_eq_univ ha hne
    apply Subtype.ext
    rw [hs]
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [show n+1+1+1 = (n+1+1) + 1 by omega, pow_succ]
      change compose (p ^ (n+1+1)).val p.val = univ
      rw [ih, univ_compose_eq_univ ha hne]
  · have hsub : p.val ⊆ {0} := by
      intro a ha
      by_contra hn
      exact h ⟨a, ha, hn⟩
    by_cases h0 : 0 ∈ p.val
    · have hp : p = 1 := by
        apply Subtype.ext
        exact Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0)
      simp [hp]
    · have hp : p.val = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain rfl := hsub ha
        exact h0 ha
      apply Subtype.ext
      rw [pow_succ, pow_succ p 1]
      change compose _ p.val = compose _ p.val
      simp [hp, compose]

end OMA.S_mo_334931

open OMA.S_mo_334931 in
theorem OMA.solution : type_of% @OMA.S_mo_334931.main := by
  refine ⟨R, inferInstance, inferInstance, id, generators, infinite_R, generated_R, fun _ ↦ rfl,
    ?_, fun _ _ ↦ rfl, ?_, ?_, finite_pow⟩
  · intro x y
    exact Subtype.ext (compose_comm x.val y.val)
  · intro x y z
    exact Subtype.ext (compose_union x.val y.val z.val)
  · intro p q
    exact Subtype.ext (compose_tarski p.val q.val)
