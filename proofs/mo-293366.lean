import OMAStatements.S_mo_293366
import Mathlib

namespace OMA.X_mo_293366

theorem span_top {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (x : M) (hx : x ≠ 0) : (A ∙ x) = ⊤ := by
  rcases IsSimpleOrder.eq_bot_or_eq_top (A ∙ x) with h | h
  · exact absurd (by simpa [h] using Submodule.mem_span_singleton_self (R := A) x) hx
  · exact h

theorem ker_iff {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] [IsSimpleModule A M]
    (e : A) (he : e * e = e) (hc : ∀ a : A, ∃ c : k, e * a * e = algebraMap k A c * e)
    (m : M) (hm : e • m ≠ 0) (a : A) :
    a • e • m = 0 ↔ ∀ b : A, e * b * a * e = 0 := by
  constructor
  · intro h b
    obtain ⟨c, hcb⟩ := hc (b * a)
    have h1 : (e * (b * a) * e) • m = 0 := by
      rw [mul_smul, mul_smul, mul_smul, h, smul_zero, smul_zero]
    rw [hcb, mul_smul, algebraMap_smul] at h1
    rcases smul_eq_zero.mp h1 with h0 | h0
    · rw [← mul_assoc] at hcb; rw [hcb, h0]; simp
    · exact absurd h0 hm
  · intro h
    by_contra hne
    have hmem : e • m ∈ (A ∙ (a • e • m)) := by rw [span_top _ hne]; trivial
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
    have : (e * b * a * e) • m = e • m := by
      rw [mul_smul, mul_smul, mul_smul, hb, ← mul_smul, he]
    rw [h b, zero_smul] at this
    exact hm this.symm

end OMA.X_mo_293366

open OMA.X_mo_293366 in
theorem OMA.solution : type_of% @OMA.S_mo_293366.main := by
  intro k A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e he hc ⟨m, hm⟩ ⟨n, hn⟩
  let fM : A →ₗ[A] M := LinearMap.toSpanSingleton A M (e • m)
  let fN : A →ₗ[A] N := LinearMap.toSpanSingleton A N (e • n)
  have sM : Function.Surjective fM := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]; exact span_top _ hm
  have sN : Function.Surjective fN := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]; exact span_top _ hn
  have hker : LinearMap.ker fM = LinearMap.ker fN := by
    ext a
    simp only [LinearMap.mem_ker, fM, fN, LinearMap.toSpanSingleton_apply]
    rw [ker_iff (k := k) e he hc m hm, ker_iff (k := k) e he hc n hn]
  exact ⟨((fM.quotKerEquivOfSurjective sM).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans (fN.quotKerEquivOfSurjective sN)⟩
