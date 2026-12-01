import OMAStatements.S_mo_247188

namespace OMA.X_mo_247188

/-- The torsion module `⊕ ℤ/2^i`. -/
abbrev N : Type := Π₀ i : ℕ, ZMod (2 ^ i)

/-- The opposite action of `ℤ` on `N` (equal to the usual one). -/
def opMod : Module ℤᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite ℤ).symm.toRingHom

theorem torsion_N (m : N) : ∃ n : ℕ, (2 ^ n : ℤ) • m = 0 := by
  refine ⟨m.support.sup id, ?_⟩
  ext i
  rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ m.support
  · have hle : i ≤ m.support.sup id := Finset.le_sup (f := id) hi
    rw [zsmul_eq_mul]
    have : ((2 ^ (m.support.sup id) : ℤ) : ZMod (2 ^ i)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast pow_dvd_pow 2 hle
    rw [this, zero_mul]
  · rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]

end OMA.X_mo_247188

open OMA.X_mo_247188 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247188.main) := by
  intro h
  let _ : Module ℤᵐᵒᵖ N := opMod
  have : IsCentralScalar ℤ N := ⟨fun _ _ => rfl⟩
  let R := TrivSqZeroExt ℤ N
  let a : Ideal R := Ideal.span {TrivSqZeroExt.inl 2}
  let P : Ideal R := RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ N)
  have memP : ∀ r : R, r ∈ P ↔ r.fst = 0 := fun r => by
    rw [RingHom.mem_ker]; exact Iff.rfl
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hpow : ∀ (n : ℕ) (r : R), (TrivSqZeroExt.inl 2 : R) ^ n * r = (2 ^ n : ℤ) • r := by
    intro n r
    rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_eq_smul]
  have ha : (2 : ℤ) ≠ 0 := by norm_num
  have key := congrArg (fun S : Set (Ideal R) => P ∈ S)
    (h R a R ⟨{TrivSqZeroExt.inl 2}, by simp [a]⟩)
  have hR : P ∈ OMA.S_mo_247188.Ass R (R ⧸ OMA.S_mo_247188.torsion a R) := by
    refine ⟨hP, Submodule.Quotient.mk 1, fun r => ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero, memP]
    constructor
    · intro hr
      obtain ⟨n, hn⟩ := torsion_N r.snd
      refine ⟨n, fun t ht => ?_⟩
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ht
      obtain ⟨c, rfl⟩ := ht
      rw [smul_eq_mul, mul_assoc, hpow]
      have : (2 ^ n : ℤ) • r = 0 :=
        TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_smul, hr, smul_zero]; rfl)
          (by rw [TrivSqZeroExt.snd_smul]; exact hn)
      rw [this, mul_zero]
    · rintro ⟨n, hn⟩
      have h2 := hn ((TrivSqZeroExt.inl 2 : R) ^ n)
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
      rw [smul_eq_mul, hpow] at h2
      have := congrArg TrivSqZeroExt.fst h2
      simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_zero, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ ha)
  rw [← key] at hR
  obtain ⟨⟨-, y, hy⟩, -⟩ := hR
  -- y kills every `inr (single i 1)`, so its first coordinate vanishes
  have hb : y.fst = 0 := by
    have hdiv : ∀ i : ℕ, ((2 : ℤ) ^ i) ∣ y.fst := by
      intro i
      have hm : (TrivSqZeroExt.inr (DFinsupp.single i 1) : R) ∈ P := by
        rw [memP]; rfl
      have h0 := (hy _).mp hm
      rw [smul_eq_mul] at h0
      have := congrArg (fun z : R => z.snd i) h0
      change ((0 : ℤ) • y.snd + y.fst • (DFinsupp.single i (1 : ZMod (2 ^ i)) : N)) i = 0 at this
      rw [zero_smul, zero_add, DFinsupp.smul_apply, DFinsupp.single_eq_same, zsmul_eq_mul,
        mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      exact_mod_cast this
    by_contra hne
    have := Int.natAbs_le_of_dvd_ne_zero (hdiv y.fst.natAbs) hne
    rw [Int.natAbs_pow] at this
    simp at this
    exact absurd this (not_le.mpr (Nat.lt_two_pow_self))
  obtain ⟨n, hn⟩ := torsion_N y.snd
  have h2 : ((TrivSqZeroExt.inl 2 : R) ^ n) • y = 0 := by
    rw [smul_eq_mul, hpow]
    exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_smul, hb, smul_zero]; rfl)
      (by rw [TrivSqZeroExt.snd_smul]; exact hn)
  have := (memP _).mp ((hy _).mpr h2)
  simp at this
