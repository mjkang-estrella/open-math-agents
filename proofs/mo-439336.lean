import OMAStatements.S_mo_439336

open OMA.S_mo_439336

namespace OMA.X_mo_439336

theorem fin_hom {W V : Type} [Finite W] [Finite V] (F : SimpleGraph W) (G : SimpleGraph V) :
    Finite (F →g G) :=
  Finite.of_injective (fun f : F →g G => (f : W → V)) DFunLike.coe_injective

def botEquiv (W V : Type) (G : SimpleGraph V) : ((⊥ : SimpleGraph W) →g G) ≃ (W → V) where
  toFun f := f
  invFun g := ⟨g, fun h => absurd h (by simp)⟩
  left_inv f := rfl
  right_inv g := rfl

end OMA.X_mo_439336

theorem OMA.solution : type_of% @OMA.S_mo_439336.main := by
  intro V V' _ _ G H
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩ W _ F
    have := OMA.X_mo_439336.fin_hom F H
    refine Nat.card_le_card_of_injective (fun g : F →g G => f.comp g) ?_
    intro g₁ g₂ h
    ext x
    exact hf (congrArg (fun k : F →g H => k x) h)
  · intro h
    have h1 := h V G
    have := OMA.X_mo_439336.fin_hom G G
    have hpos : 0 < Nat.card (G →g G) := Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Hom.id⟩, this⟩
    exact (Nat.card_pos_iff.mp (lt_of_lt_of_le hpos h1)).1
  · refine ⟨⊥, ⊥, ⟨⟨fun _ => 0, fun h => absurd h (by simp)⟩⟩, fun h => ?_⟩
    have h1 := h (Fin 1) ⊥
    rw [Nat.card_congr (OMA.X_mo_439336.botEquiv (Fin 1) (Fin 2) ⊥),
      Nat.card_congr (OMA.X_mo_439336.botEquiv (Fin 1) (Fin 1) ⊥)] at h1
    simp at h1
