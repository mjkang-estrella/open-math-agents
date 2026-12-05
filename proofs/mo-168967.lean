import OMAStatements.S_mo_168967
import Mathlib

namespace OMA.X_mo_168967

private instance (priority := 1100) maxMonoid (n : ℕ) : Monoid (Fin (n+1)) where
  mul := max
  one := 0
  mul_assoc := max_assoc
  one_mul x := max_eq_right (Fin.zero_le x)
  mul_one x := max_eq_left (Fin.zero_le x)
  npow k x := Nat.rec 0 (fun _ a => max a x) k
  npow_zero _ := rfl
  npow_succ _ _ := rfl

private def p : Fin 3 →* Fin 2 where
  toFun x := if x = 0 then 0 else 1
  map_one' := rfl
  map_mul' := by decide +kernel

private def s : Fin 2 →* Fin 3 where
  toFun x := if x = 0 then 0 else 1
  map_one' := rfl
  map_mul' := by decide +kernel

end OMA.X_mo_168967

open OMA.X_mo_168967 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  have hs : p.comp s = MonoidHom.id (Fin 2) := by
    apply MonoidHom.ext
    decide +kernel
  obtain ⟨e⟩ := h (Fin 3) (Fin 2) p s hs
  have hk (x : MonoidHom.mker p) : x.val = 0 := by
    have hx := MonoidHom.mem_mker.mp x.property
    change p x.val = 0 at hx
    have hzero : ∀ y : Fin 3, p y = 0 → y = 0 := by decide +kernel
    exact hzero _ hx
  letI : Unique (MonoidHom.mker p) :=
    { default := 1
      uniq x := Subtype.ext (hk x) }
  have hc := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_unique (α := ↥(MonoidHom.mker p)), Nat.card_fin, Nat.card_fin] at hc
  omega
