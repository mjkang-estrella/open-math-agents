import OMAStatements.S_mo_304776

open Matrix OMA.S_mo_304776

namespace OMA.X_mo_304776

private def Walk {V : Type} (adj : V → V → Prop) (n : ℕ) (x y : V) :=
  {w : Fin (n+1) → V // w 0 = x ∧ w (Fin.last n) = y ∧
    ∀ t : Fin n, adj (w t.castSucc) (w t.succ)}

private def walkCons {V : Type} (adj : V → V → Prop) (n : ℕ) (x y : V) :
    Walk adj (n+1) x y ≃ (Σ j : V, {w : Walk adj n j y // adj x j}) where
  toFun w := by
    refine ⟨w.val 1, ⟨⟨w.val ∘ Fin.succ, rfl, ?_, ?_⟩, ?_⟩⟩
    · exact w.property.2.1
    · intro t
      exact w.property.2.2 t.succ
    · have h := w.property.2.2 0
      rw [show (0 : Fin (n+1)).castSucc = 0 from rfl, w.property.1] at h
      exact h
  invFun z := by
    refine ⟨Fin.cons x z.2.val.val, by simp, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact z.2.val.property.2.1
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · simpa [z.2.val.property.1] using z.2.property
      · simpa [Fin.castSucc_succ] using z.2.val.property.2.2 i
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact w.property.1.symm
    · rfl
  right_inv z := by
    rcases z with ⟨j,⟨⟨w,hstart,hend,hadj⟩,hw⟩⟩
    change w 0 = j at hstart
    subst j
    rfl

private theorem card_power {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (n : ℕ) (x y : V) :
    (adjMat adj ^ n) x y = Nat.card (Walk adj n x y) := by
  induction n generalizing x with
  | zero =>
    have e : Walk adj 0 x y ≃ {u : Unit // x = y} :=
      { toFun := fun w => ⟨(), w.property.1.symm.trans w.property.2.1⟩
        invFun := fun u => ⟨fun _ => x, rfl, u.property, fun t => Fin.elim0 t⟩
        left_inv := by intro w; apply Subtype.ext; funext i; fin_cases i; exact w.property.1.symm
        right_inv := fun _ => Subsingleton.elim _ _ }
    rw [Nat.card_congr e, pow_zero, Matrix.one_apply]
    by_cases h : x = y
    · haveI : Unique {u : Unit // x = y} := ⟨⟨(), h⟩, fun _ => Subsingleton.elim _ _⟩
      simp [h]
    · haveI : IsEmpty {u : Unit // x = y} := ⟨fun u => h u.property⟩
      simp [h]
  | succ n ih =>
    classical
    letI (j : V) : Fintype (Walk adj n j y) :=
      Fintype.ofInjective (fun w => w.val) Subtype.val_injective
    rw [Nat.card_congr (walkCons adj n x y), Nat.card_eq_fintype_card, Fintype.card_sigma,
      pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, adjMat]
    by_cases h : adj x j
    · have e : {w : Walk adj n j y // adj x j} ≃ Walk adj n j y :=
        ⟨Subtype.val, fun w => ⟨w,h⟩, fun _ => rfl, fun _ => rfl⟩
      rw [if_pos h, one_mul, Nat.card_eq_fintype_card]
      exact Fintype.card_congr e.symm
    · haveI : IsEmpty {w : Walk adj n j y // adj x j} := ⟨fun w => h w.property⟩
      simp [h]

end OMA.X_mo_304776

open OMA.X_mo_304776 in
theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ adj _ n
  classical
  letI (j : V) : Fintype (Walk adj n j j) :=
    Fintype.ofInjective (fun w => w.val) Subtype.val_injective
  let e : (Σ j : V, Walk adj n j j) ≃ (closedWalks adj n : Type) :=
    { toFun := fun ⟨j,w⟩ => ⟨w.val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, w.property.1.trans w.property.2.1.symm, w.property.2.2⟩⟩
      invFun := fun w => ⟨w.val 0, ⟨w.val, rfl, ((Finset.mem_filter.mp w.property).2.1).symm,
        (Finset.mem_filter.mp w.property).2.2⟩⟩
      left_inv := by
        rintro ⟨j,⟨w,hstart,hend,hadj⟩⟩
        change w 0 = j at hstart
        subst hstart
        rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_sigma]
  simp [Matrix.trace, card_power, Nat.card_eq_fintype_card]
