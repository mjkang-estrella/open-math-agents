import OMAStatements.S_mo_487683
import Mathlib

open OMA.S_mo_487683

namespace OMA.X_mo_487683

private abbrev UnitLabel := Bool × Fin 8

private def inverseLabel (u : UnitLabel) : UnitLabel := (xor u.1 (u.2 != 7), u.2)

private theorem cancelLabel :
    ∀ u p : UnitLabel, loopMul (inverseLabel u) (loopMul u p) = p ∧
      loopMul u (loopMul (inverseLabel u) p) = p := by
  decide +kernel

private def leftTranslation (u : UnitLabel) : Equiv.Perm UnitLabel :=
  ⟨loopMul u, loopMul (inverseLabel u), fun p => (cancelLabel u p).1,
    fun p => (cancelLabel u p).2⟩

private theorem invTranslation (u : UnitLabel) :
    (leftTranslation u)⁻¹ = leftTranslation (inverseLabel u) := by
  exact Equiv.ext fun _ => rfl

private def factors : List (ℕ × UnitLabel) :=
  [(0,(false,0)), (1,(false,1)), (2,(false,2)), (3,(false,3)),
    (4,(false,4)), (5,(false,5)), (6,(true,7))]

private def appendFactor (k : ℕ) (σ : Equiv.Perm UnitLabel) (factor : ℕ × UnitLabel) :
    Equiv.Perm UnitLabel :=
  if k.testBit factor.1 then σ * leftTranslation factor.2 else σ

private def coded (k : Fin 128) : Equiv.Perm UnitLabel :=
  factors.foldl (appendFactor k.val) 1

private def toggle (k j : ℕ) : ℕ :=
  let odd := ((List.range 6).filter (fun i => decide (j ≤ i) && k.testBit i)).length % 2
  Nat.xor (Nat.xor k (2 ^ j)) (64 * odd)

private def nextCode (k : Fin 128) (u : UnitLabel) : Fin 128 :=
  let next := if u.2.val < 6 then toggle k.val u.2.val
    else if u.2.val = 6 then (List.range 6).foldl toggle k.val else k.val
  ⟨(if u.1 then Nat.xor next 64 else next) % 128, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem next_correct : ∀ k : Fin 128, ∀ u p : UnitLabel,
    coded (nextCode k u) p = coded k (loopMul u p) := by
  decide +kernel

private def signature (σ : Equiv.Perm UnitLabel) : UnitLabel × UnitLabel × UnitLabel × UnitLabel :=
  (σ (false,0), σ (false,1), σ (false,2), σ (false,3))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem coded_injective : Function.Injective coded := by
  have hsig : ((Finset.univ : Finset (Fin 128)).image (signature ∘ coded)).card =
      (Finset.univ : Finset (Fin 128)).card := by decide +kernel
  have hi := Finset.card_image_iff.mp hsig
  intro i j h
  exact hi (Finset.mem_coe.mpr (Finset.mem_univ i))
    (Finset.mem_coe.mpr (Finset.mem_univ j)) (congrArg signature h)

private theorem translation_mem (u : UnitLabel) : leftTranslation u ∈ G16 :=
  Subgroup.subset_closure ⟨u, fun _ => rfl⟩

private theorem fold_mem (k : ℕ) (ls : List (ℕ × UnitLabel))
    (σ : Equiv.Perm UnitLabel) (hσ : σ ∈ G16) :
    ls.foldl (appendFactor k) σ ∈ G16 := by
  induction ls generalizing σ with
  | nil => exact hσ
  | cons a ls ih =>
    apply ih
    unfold appendFactor
    split
    · exact G16.mul_mem hσ (translation_mem _)
    · exact hσ

private theorem coded_mem (k : Fin 128) : coded k ∈ G16 :=
  fold_mem k.val factors 1 G16.one_mem

private theorem coded_surj (σ : Equiv.Perm UnitLabel) (hσ : σ ∈ G16) : ∃ k, coded k = σ := by
  refine Subgroup.closure_induction_right
    (p := fun σ _ => ∃ k, coded k = σ) ?_ ?_ ?_ hσ
  · exact ⟨0, rfl⟩
  · rintro _ _ t ⟨u, hu⟩ ⟨k, rfl⟩
    have ht : t = leftTranslation u := Equiv.ext hu
    subst t
    exact ⟨nextCode k u, Equiv.ext (next_correct k u)⟩
  · rintro _ _ t ⟨u, hu⟩ ⟨k, rfl⟩
    have ht : t = leftTranslation u := Equiv.ext hu
    subst t
    rw [invTranslation]
    exact ⟨nextCode k (inverseLabel u), Equiv.ext (next_correct k (inverseLabel u))⟩

end OMA.X_mo_487683

open OMA.X_mo_487683 in
theorem OMA.solution : type_of% @OMA.S_mo_487683.main := by
  let e : Fin 128 ≃ G16 := Equiv.ofBijective (fun k => ⟨coded k, coded_mem k⟩)
    ⟨fun _ _ h => coded_injective (congrArg Subtype.val h),
      fun ⟨σ,hσ⟩ => (coded_surj σ hσ).imp fun _ h => Subtype.ext h⟩
  rw [← Nat.card_congr e]
  simp
