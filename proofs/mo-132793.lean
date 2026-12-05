import OMAStatements.S_mo_132793

open OMA.S_mo_132793 Relation

theorem OMA.solution : type_of% @OMA.S_mo_132793.main := by
  intro α
  let R (G : Grammar α) : Set (List α × List α) :=
    {a | ReflTransGen (rewrite G) a.1 a.2}
  have ctxt (G : Grammar α) {x y : List α} (h : rewrite G x y) (p q : List α) :
      rewrite G (p ++ x ++ q) (p ++ y ++ q) := by
    obtain ⟨l, r, a, b, hG, rfl, rfl⟩ := h
    exact ⟨l, r, p ++ a, b ++ q, hG, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  let generate (G : Grammar α) : ClosedLanguage α :=
    ⟨R G, fun _ => ReflTransGen.refl,
      fun _ _ _ h₁ h₂ => ReflTransGen.trans h₁ h₂,
      fun x y h p q => by
        change ReflTransGen (rewrite G) (p ++ x ++ q) (p ++ y ++ q)
        change ReflTransGen (rewrite G) x y at h
        induction h with
        | refl => exact ReflTransGen.refl
        | tail _ hstep ih => exact ih.tail (ctxt G hstep p q)⟩
  refine ⟨generate, fun _ _ _ => Iff.rfl, ?_, ?_⟩
  · intro G L
    constructor
    · intro h a ha
      exact h (ReflTransGen.single ⟨a.1, a.2, [], [], ha, by simp, by simp⟩)
    · rintro h ⟨x,y⟩ ha
      have he : ReflTransGen (rewrite G) x y := ha
      induction he with
      | refl => exact L.2.1 _
      | tail hprev hstep ih =>
        obtain ⟨l, r, p, q, hG, rfl, rfl⟩ := hstep
        exact L.2.2.1 _ _ _ (ih hprev) (L.2.2.2 _ _ (h hG) _ _)
  · intro G S
    change OrderDual.ofDual S ⊆ models G ↔ G ⊆ theory (OrderDual.ofDual S)
    exact ⟨fun h _ hr _ hL => h hL _ hr, fun h _ hL _ hr => h hr _ hL⟩
