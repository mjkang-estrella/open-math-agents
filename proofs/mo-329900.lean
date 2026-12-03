import OMAStatements.S_mo_329900

open TrivSqZeroExt

namespace OMA.X_mo_329900

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Module Kᵐᵒᵖ E] [IsCentralScalar K E]

private def idealOf (W : Submodule K E) : Ideal (TrivSqZeroExt K E) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  zero_mem' := ⟨rfl,W.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by simp [hx,hy],W.add_mem hx' hy'⟩
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    change (a*x).fst = 0 ∧ (a*x).snd ∈ W
    rw [fst_mul,snd_mul,hx,mul_zero,MulOpposite.op_zero,zero_smul,add_zero]
    exact ⟨rfl,W.smul_mem _ hx'⟩

private def subOf (I : Ideal (TrivSqZeroExt K E)) : Submodule K E :=
  (I.restrictScalars K).comap (inrHom K E)

private theorem sub_ideal (W : Submodule K E) : subOf (idealOf W) = W := by
  ext x
  change (0 = (0:K) ∧ x ∈ W) ↔ x ∈ W
  simp

private theorem ideal_proper (W : Submodule K E) : idealOf W ≠ ⊤ := by
  intro h
  have hh : (1 : TrivSqZeroExt K E) ∈ idealOf W := h.symm ▸ Submodule.mem_top
  exact one_ne_zero hh.1

private theorem ideal_bot : idealOf (⊥ : Submodule K E) = ⊥ := by
  ext x
  change (x.fst = 0 ∧ x.snd ∈ (⊥ : Submodule K E)) ↔ x ∈ (⊥ : Ideal (TrivSqZeroExt K E))
  rw [Submodule.mem_bot,Submodule.mem_bot]
  exact ⟨fun ⟨h₁,h₂⟩ => TrivSqZeroExt.ext h₁ h₂,fun h => h.symm ▸ ⟨rfl,rfl⟩⟩

private theorem sub_bot : subOf (⊥ : Ideal (TrivSqZeroExt K E)) = ⊥ := by
  rw [← ideal_bot,sub_ideal]

private theorem ideal_sub (I : Ideal (TrivSqZeroExt K E)) (hI : I ≠ ⊤) :
    idealOf (subOf I) = I := by
  ext x
  change (x.fst = 0 ∧ inr x.snd ∈ I) ↔ x ∈ I
  have h (hx : x.fst = 0) : inr x.snd = x := TrivSqZeroExt.ext hx.symm rfl
  constructor
  · rintro ⟨hx,hi⟩
    rwa [h hx] at hi
  · intro hi
    have hx : x.fst = 0 := by
      by_contra hn
      exact hI (I.eq_top_of_isUnit_mem hi (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)))
    exact ⟨hx,by rwa [h hx]⟩

end OMA.X_mo_329900

open OMA.X_mo_329900

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  classical
  intro K _ _ n _
  let E := Fin n → K
  let e : Submodule K E ≃ {I : Ideal (TrivSqZeroExt K E) // I ≠ ⊥} := {
    toFun W := if h : W=⊥ then ⟨⊤,top_ne_bot⟩ else ⟨idealOf W,fun hbot => h (by rw [← sub_ideal W,hbot,sub_bot])⟩
    invFun I := if I.1 = ⊤ then ⊥ else subOf I.1
    left_inv W := by
      by_cases h : W=⊥
      · simp [h]
      · simp [h,ideal_proper,sub_ideal]
    right_inv I := by
      apply Subtype.ext
      by_cases h : I.1 = ⊤
      · simp [h]
      · have hsub : subOf I.1 ≠ ⊥ := by
          intro hh
          exact I.2 (by rw [← ideal_sub _ h,hh,ideal_bot])
        simp [h,hsub,ideal_sub _ h] }
  exact Nat.card_congr e.symm
