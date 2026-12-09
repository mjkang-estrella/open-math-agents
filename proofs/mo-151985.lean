import OMAStatements.S_mo_151985
import Mathlib

open Polynomial NumberField
open scoped BigOperators

namespace Septic

/- A first-order zero in the cyclotomic residue ring cannot be a pth power. -/

private theorem reduction_square_zero {q : ℕ} [NeZero q] (z : ZMod (q ^ 2))
    (hz : ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) z = 0) :
    z ^ 2 = 0 := by
  rw [← z.natCast_zmod_val, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← z.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd hz 2

private theorem unit_of_reduction_ne_zero {q : ℕ} (hq : q.Prime) [NeZero q]
    (z : ZMod (q ^ 2))
    (hz : ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) z ≠ 0) :
    IsUnit z := by
  rw [← z.natCast_zmod_val, map_natCast] at hz
  have hn : ¬ q ∣ z.val := fun h => hz ((ZMod.natCast_eq_zero_iff z.val q).2 h)
  rw [← z.natCast_zmod_val, ZMod.isUnit_iff_coprime]
  have hcop : q.Coprime z.val := (hq.coprime_iff_not_dvd).2 hn
  exact (hcop.pow_left 2).symm

private theorem lift_primitive {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hdiv : p ∣ q - 1) [NeZero q] :
    ∃ z : ZMod (q ^ 2), z ^ p = 1 ∧
      IsPrimitiveRoot (ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) z) p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  let d := dvd_pow_self q (by decide : 2 ≠ 0)
  let f := ZMod.unitsMap d
  have hc₁ : Nat.card (ZMod (q ^ 2))ˣ = q * (q - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hq (by decide : 0 < 2)]
    simp
  have hc₂ : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hindex : f.ker.index = q - 1 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective f
      (ZMod.unitsMap_surjective d), Subgroup.card_top, hc₂]
  have hker : Nat.card f.ker = q := by
    have h := f.ker.card_mul_index
    rw [hindex, hc₁] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt) h
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod (q ^ 2))ˣ) p
    (hc₁ ▸ dvd_mul_of_dvd_right hdiv q : p ∣ Nat.card (ZMod (q ^ 2))ˣ)
  have hzp : z ^ p = 1 := by rw [← hz, pow_orderOf_eq_one]
  have hfn : f z ≠ 1 := by
    intro h
    let y : f.ker := ⟨z, h⟩
    have hord : orderOf y = p :=
      (orderOf_injective f.ker.subtype Subtype.val_injective y).symm.trans hz
    have hh := orderOf_dvd_natCard y
    rw [hord, hker] at hh
    exact hp.ne_one ((hq.eq_one_or_self_of_dvd p hh).resolve_right (ne_of_lt hpq))
  have hcu : ((f z : (ZMod q)ˣ) : ZMod q) ≠ 1 := by
    intro h
    exact hfn (Units.ext h)
  have hcp : (((f z : (ZMod q)ˣ) : ZMod q) ^ p) = 1 := by
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun w : (ZMod q)ˣ => (w : ZMod q)) (congrArg f hzp)
  have hco : orderOf (((f z : (ZMod q)ˣ) : ZMod q)) = p := by
    exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hcp)).resolve_left
      (fun h => hcu (orderOf_eq_one_iff.mp h))
  refine ⟨z, ?_, ?_⟩
  · simpa using congrArg (fun w : (ZMod (q ^ 2))ˣ => (w : ZMod (q ^ 2))) hzp
  · change IsPrimitiveRoot (((f z : (ZMod q)ˣ) : ZMod q)) p
    rw [← hco]
    exact IsPrimitiveRoot.orderOf _

private theorem residue_map {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hdiv : p ∣ q - 1) [NeZero p] [NeZero q] {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∃ (ρ : 𝓞 K →ₐ[ℤ] ZMod (q ^ 2)) (b : ℕ),
      ρ (b - hζ.toInteger) = q ∧
      ∀ a : (ZMod p)ˣ, a ≠ 1 → IsUnit (ρ (b - hζ.toInteger ^ (a : ZMod p).val)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨z, hzp, hz⟩ := lift_primitive hp hq hpq hdiv
  let d := dvd_pow_self q (by decide : 2 ≠ 0)
  let R := ZMod.castHom d (ZMod q)
  have hzu : IsUnit (z - 1) := by
    refine unit_of_reduction_ne_zero hq _ ?_
    change R (z - 1) ≠ 0
    rw [map_sub, map_one, sub_ne_zero]
    exact hz.ne_one hp.one_lt
  have hmin : minpoly ℤ hζ.integralPowerBasis.gen = cyclotomic p ℤ := by
    simp only [IsPrimitiveRoot.integralPowerBasis_gen]
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) Subtype.val_injective]
    exact (cyclotomic_eq_minpoly hζ hp.pos).symm
  have hzero : aeval z (minpoly ℤ hζ.integralPowerBasis.gen) = 0 := by
    rw [hmin]
    have hh := congrArg (fun F : ℤ[X] => aeval z F) (cyclotomic_prime_mul_X_sub_one ℤ p)
    simp only [map_mul, map_sub, map_one, aeval_X, map_pow, hzp, sub_self] at hh
    exact (hzu.mul_left_inj).mp (hh.trans (zero_mul _).symm)
  let ρ := hζ.integralPowerBasis.lift z hzero
  have hρ : ρ hζ.toInteger = z := by
    have hgen := PowerBasis.lift_gen hζ.integralPowerBasis z hzero
    simpa only [IsPrimitiveRoot.integralPowerBasis_gen] using hgen
  let b := z.val + q
  have hb : (b : ZMod (q ^ 2)) = z + q := by simp [b]
  refine ⟨ρ, b, ?_, ?_⟩
  · rw [map_sub, map_natCast, hρ, hb, add_sub_cancel_left]
  · intro a ha
    apply unit_of_reduction_ne_zero hq
    change R (ρ (b - hζ.toInteger ^ (a : ZMod p).val)) ≠ 0
    rw [map_sub, map_pow, map_natCast, hρ, hb, map_sub, map_add, map_natCast, map_pow,
      ZMod.natCast_self, add_zero, sub_ne_zero]
    intro he
    apply ha
    apply Units.ext
    have ha' : (a : ZMod p).val = 1 := hz.pow_inj (ZMod.val_lt _) hp.one_lt
      (he.symm.trans (pow_one _).symm)
    simpa only [ZMod.natCast_zmod_val, Nat.cast_one, Units.val_one] using congrArg (fun t : ℕ => (t : ZMod p)) ha'

/- The inverse-square weights give the square character on the Kummer class. -/

private def weight {p : ℕ} (a : (ZMod p)ˣ) : ℕ :=
  (((a⁻¹ ^ 2 : (ZMod p)ˣ) : ZMod p)).val

private def squareIndex {p : ℕ} (a : (ZMod p)ˣ) : ℕ :=
  (((a ^ 2 : (ZMod p)ˣ) : ZMod p)).val

private def radicand {p : ℕ} [NeZero p] {D : Type*} [CommMonoid D]
    (s : (ZMod p)ˣ → D) (a : (ZMod p)ˣ) : D :=
  ∏ c, s c ^ weight (a⁻¹ * c)

private theorem weight_one {p : ℕ} [Fact p.Prime] : weight (1 : (ZMod p)ˣ) = 1 := by
  simp [weight, ZMod.val_one]

private theorem radicand_rel {p : ℕ} [NeZero p] {K : Type*} [Field K]
    (s : (ZMod p)ˣ → K) (hs : ∀ a, s a ≠ 0) (a : (ZMod p)ˣ) :
    ∃ k : K, radicand s a = k ^ p * radicand s 1 ^ squareIndex a := by
  classical
  have hd (c : (ZMod p)ˣ) :
      (p : ℤ) ∣ (weight (a⁻¹ * c) : ℤ) - (squareIndex a : ℤ) * (weight c : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simp only [weight, squareIndex, ZMod.natCast_zmod_val, mul_inv_rev, inv_inv, mul_pow,
      Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  choose d hd using hd
  refine ⟨∏ c, s c ^ d c, ?_⟩
  rw [radicand, radicand, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c hc
  simp only [inv_one, one_mul]
  nth_rw 1 [← zpow_natCast (s c) (weight (a⁻¹ * c))]
  rw [← zpow_natCast (s c ^ d c) p, ← zpow_natCast (s c ^ weight c) (squareIndex a),
    ← zpow_natCast (s c) (weight c), ← zpow_mul, ← zpow_mul, ← zpow_add₀ (hs c)]
  congr 1
  linarith [hd c]

private theorem radicand_ne_pow_of_residue {p q : ℕ} [Fact p.Prime]
    [NeZero q] (hq : q.Prime) {K : Type*} [Field K] [CharZero K]
    (ρ : 𝓞 K →ₐ[ℤ] ZMod (q ^ 2)) (s : (ZMod p)ˣ → 𝓞 K)
    (h₁ : ρ (s 1) = q) (h₂ : ∀ c ≠ 1, IsUnit (ρ (s c))) :
    ∀ y : K, y ^ p ≠ ((radicand s 1 : 𝓞 K) : K) := by
  classical
  have hp : p.Prime := Fact.out
  have hq0 : (q : ZMod (q ^ 2)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd hq.pos h
    nlinarith [hq.two_le]
  let R := ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)
  have hfac : ρ (radicand s 1) = q * ∏ c ∈ Finset.univ.erase 1, ρ (s c) ^ weight c := by
    rw [radicand, map_prod]
    simp only [inv_one, one_mul, map_pow]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 1), h₁, weight_one, pow_one]
  have hunit : IsUnit (∏ c ∈ Finset.univ.erase 1, ρ (s c) ^ weight c) := by
    exact IsUnit.prod_iff.mpr fun c hc => (h₂ c (Finset.ne_of_mem_erase hc)).pow _
  have hr0 : ρ (radicand s 1) ≠ 0 := by
    rw [hfac]
    intro hh
    exact hq0 ((hunit.mul_left_inj).mp (hh.trans (zero_mul _).symm))
  intro y hy
  have hyi : IsIntegral ℤ y :=
    IsIntegral.of_pow hp.pos (hy ▸ (radicand s 1).property)
  let y' : 𝓞 K := ⟨y, hyi⟩
  have hye : y' ^ p = radicand s 1 := Subtype.ext hy
  have hyr : ρ y' ^ p = ρ (radicand s 1) := by rw [← map_pow, hye]
  letI : Fact q.Prime := ⟨hq⟩
  have hred : R (ρ y') = 0 := by
    have he : R (ρ y') ^ p = 0 := by
      rw [← map_pow, hyr, hfac, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    exact (pow_eq_zero_iff hp.ne_zero).mp he
  have hsquare : (ρ y') ^ 2 = 0 := reduction_square_zero _ hred
  have hz : ρ y' ^ p = 0 := by
    rw [← Nat.sub_add_cancel hp.two_le, pow_add, hsquare, mul_zero]
  exact hr0 (hyr.symm.trans hz)

private theorem weight_shift_one {p : ℕ} (a : (ZMod p)ˣ) :
    weight (a⁻¹ * 1) = squareIndex a := by
  simp [weight, squareIndex]

private theorem squareIndex_two_le {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (ha : a ^ 2 ≠ 1) : 2 ≤ squareIndex a := by
  have h₀ : squareIndex a ≠ 0 := by
    exact mt ((ZMod.val_eq_zero _).mp) (Units.ne_zero _)
  have h₁ : squareIndex a ≠ 1 := by
    intro h
    apply ha
    apply Units.ext
    simpa only [squareIndex, ZMod.natCast_zmod_val, Nat.cast_one, Units.val_one] using
      congrArg (fun t : ℕ => (t : ZMod p)) h
  omega

private theorem radicand_one_ne_of_residue {p q : ℕ} [Fact p.Prime]
    [NeZero q] (hq : q.Prime) {K : Type*} [Field K] [CharZero K]
    (ρ : 𝓞 K →ₐ[ℤ] ZMod (q ^ 2)) (s : (ZMod p)ˣ → 𝓞 K)
    (h₁ : ρ (s 1) = q) (h₂ : ∀ c ≠ 1, IsUnit (ρ (s c))) (a : (ZMod p)ˣ)
    (ha : a ^ 2 ≠ 1) :
    radicand s a ≠ radicand s 1 := by
  classical
  have hq0 : (q : ZMod (q ^ 2)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd hq.pos h
    nlinarith [hq.two_le]
  have hq2 : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hfac (x : (ZMod p)ˣ) :
      ρ (radicand s x) = (q : ZMod (q ^ 2)) ^ squareIndex x *
        ∏ c ∈ Finset.univ.erase 1, ρ (s c) ^ weight (x⁻¹ * c) := by
    rw [radicand, map_prod]
    simp only [map_pow]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 1), h₁, weight_shift_one]
  have hs₁ : ρ (radicand s 1) ≠ 0 := by
    rw [hfac]
    have he : squareIndex (1 : (ZMod p)ˣ) = 1 := by simp [squareIndex, ZMod.val_one]
    rw [he, pow_one]
    have hh : IsUnit (∏ c ∈ Finset.univ.erase 1, ρ (s c) ^ weight (1⁻¹ * c)) :=
      IsUnit.prod_iff.mpr fun c hc => (h₂ c (Finset.ne_of_mem_erase hc)).pow _
    exact fun h => hq0 ((hh.mul_left_inj).mp (h.trans (zero_mul _).symm))
  have hsa : ρ (radicand s a) = 0 := by
    have h := Nat.sub_add_cancel (squareIndex_two_le a ha)
    rw [hfac, ← h, pow_add, hq2, mul_zero, zero_mul]
  exact fun h => hs₁ (h ▸ hsa)

private theorem mod_power_add {p : ℕ} [NeZero p] {K : Type*} [CommMonoid K]
    {z : K} (hz : z ^ p = 1) (a b : ZMod p) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ hz
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

private theorem mod_power_mul {p : ℕ} [NeZero p] {K : Type*} [CommMonoid K]
    {z : K} (hz : z ^ p = 1) (a b : ZMod p) :
    z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  rw [← pow_mul]
  apply pow_eq_pow_of_modEq _ hz
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

private theorem sum_root_power {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {z : K} (hz : IsPrimitiveRoot z p) (a : ZMod p) :
    (∑ t : ZMod p, z ^ (t * a).val) = if a = 0 then (p : K) else 0 := by
  classical
  split_ifs with ha
  · subst a
    simp [ZMod.card]
  · let s := ∑ t : ZMod p, z ^ (t * a).val
    change s = 0
    have he : s * z ^ a.val = s := by
      rw [show s = ∑ t : ZMod p, z ^ (t * a).val from rfl, Finset.sum_mul]
      apply Finset.sum_equiv (Equiv.addRight (1 : ZMod p)) (by simp)
      intro t ht
      change _ = z ^ ((t + 1) * a).val
      rw [add_mul, one_mul, mod_power_add hz.pow_eq_one]
    have hne : z ^ a.val ≠ 1 := by
      intro hh
      apply ha
      exact (ZMod.val_eq_zero _).mp
        (hz.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).pos (hh.trans (pow_zero _).symm))
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
    rw [mul_sub, mul_one, he, sub_self]

private theorem map_radicand {p : ℕ} [NeZero p] {B D : Type*} [CommMonoid B]
    [CommMonoid D] (f : B →* D) (s : (ZMod p)ˣ → B) (a : (ZMod p)ˣ) :
    f (radicand s a) = radicand (fun c => f (s c)) a := by
  simp [radicand, map_prod]

private theorem permute_radicand {p : ℕ} [NeZero p] {K : Type*} [Field K] [CharZero K]
    (s : (ZMod p)ˣ → K) (σ : Gal(K/ℚ)) (a : (ZMod p)ˣ)
    (hs : ∀ c, σ (s c) = s (a * c)) :
    σ (radicand s 1) = radicand s a := by
  rw [radicand, map_prod, radicand]
  simp only [map_pow, hs, inv_one, one_mul]
  apply Finset.prod_equiv (Equiv.mulLeft a) (by simp)
  intro c hc
  change _ = s (a * c) ^ weight (a⁻¹ * (a * c))
  simp

private theorem weight_neg {p : ℕ} (a : (ZMod p)ˣ) : weight (-a) = weight a := by
  simp [weight, inv_neg]

private theorem radicand_neg {p : ℕ} [NeZero p] {B : Type*} [CommMonoid B]
    (s : (ZMod p)ˣ → B) (a : (ZMod p)ˣ) :
    radicand s (-a) = radicand s a := by
  simp only [radicand, inv_neg, neg_mul, weight_neg]

/- All cyclotomic automorphisms lift, and their common restriction kernel is cyclic. -/

private theorem lift_kummer_aut {p : ℕ} {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Normal ℚ K] {u : K}
    [fact : Fact (Irreducible (X ^ p - C u : K[X]))]
    (σ : Gal(K/ℚ)) (k : K) (j : ℕ) (hu : σ u = k ^ p * u ^ j) :
    σ ∈ (AlgEquiv.restrictNormalHom (K₁ := AdjoinRoot (X ^ p - C u : K[X])) K).range := by
  let T := (X ^ p - C u : K[X])
  let L := AdjoinRoot T
  let f := algebraMap K L
  let β : L := AdjoinRoot.root T
  have hβ : β ^ p = f u := root_X_pow_sub_C_pow p u
  let i := (IsScalarTower.toAlgHom ℚ K L).comp σ.toAlgHom
  let y := f k * β ^ j
  have hy : T.eval₂ i y = 0 := by
    change (X ^ p - C u).eval₂ i.toRingHom y = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    change y ^ p = f (σ u)
    rw [show y = f k * β ^ j from rfl, mul_pow, pow_right_comm, hβ, hu, map_mul, map_pow, map_pow]
  let g := AdjoinRoot.liftAlgHom T i y hy
  haveI : FiniteDimensional K L := (AdjoinRoot.powerBasis fact.out.ne_zero).finite
  haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  let e := AlgEquiv.ofBijective g g.bijective
  refine ⟨e, ?_⟩
  ext z
  apply f.injective
  change f (e.restrictNormal K z) = f (σ z)
  rw [AlgEquiv.restrictNormal_commutes]
  exact AdjoinRoot.liftAlgHom_of T i y hy z

private noncomputable def scalarKernelEquiv {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [Normal F K] :
    Gal(L/K) ≃ (AlgEquiv.restrictNormalHom (K₁ := L) K : Gal(L/F) →* Gal(K/F)).ker where
  toFun g := ⟨g.restrictScalars F, by
    show AlgEquiv.restrictNormalHom K (g.restrictScalars F) = 1
    ext z
    apply (algebraMap K L).injective
    change (algebraMap K L) ((g.restrictScalars F).restrictNormal K z) = algebraMap K L z
    rw [AlgEquiv.restrictNormal_commutes]
    exact g.commutes z⟩
  invFun g := AlgEquiv.ofRingEquiv (f := g.val.toRingEquiv) fun z => by
    have hg := g.property
    change AlgEquiv.restrictNormalHom K g.val = 1 at hg
    change g.val (algebraMap K L z) = algebraMap K L z
    rw [← AlgEquiv.restrictNormal_commutes]
    change (algebraMap K L) (AlgEquiv.restrictNormalHom K g.val z) = algebraMap K L z
    rw [hg]
    rfl
  left_inv g := by ext z; rfl
  right_inv g := by apply Subtype.ext; ext z; rfl

private theorem complement_section {G D : Type*} [Group G] [Group D] [Finite G]
    (f : G →* D) (hf : Function.Surjective f)
    (hc : (Nat.card f.ker).Coprime (Nat.card D)) :
    ∃ e : D →* G, ∀ d, f (e d) = d := by
  have hi : f.ker.index = Nat.card D := by
    rw [Subgroup.index_ker, f.range_eq_top_of_surjective hf, Subgroup.card_top]
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime (N := f.ker) (hi ▸ hc)
  let g := f.comp H.subtype
  have hsurj : Function.Surjective g := by
    intro d
    obtain ⟨x, rfl⟩ := hf d
    obtain ⟨⟨a, b⟩, hab⟩ := hH.2 x
    change (a : G) * (b : G) = x at hab
    refine ⟨b, ?_⟩
    change f (b : G) = f x
    rw [← hab, map_mul]
    have ha : f (a : G) = 1 := a.property
    rw [ha, one_mul]
  have hinj : Function.Injective g := by
    apply (MonoidHom.ker_eq_bot_iff g).mp
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : (x : G) ∈ f.ker := hx
    have hh : (x : G) ∈ f.ker ⊓ H := ⟨hx', x.property⟩
    have hone : (x : G) = 1 := Subgroup.mem_bot.mp (hH.disjoint.le_bot hh)
    exact Subgroup.mem_bot.mpr (Subtype.ext hone)
  let e := MulEquiv.ofBijective g ⟨hinj, hsurj⟩
  exact ⟨H.subtype.comp e.symm.toMonoidHom, fun d => e.apply_symm_apply d⟩

private theorem orbit_minpoly {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (x : L) (S : Finset L) (hS : ∀ y, y ∈ S ↔ ∃ g : Gal(L/F), g x = y) :
    (minpoly F x).natDegree = S.card ∧
      (minpoly F x).map (algebraMap F L) = ∏ y ∈ S, (X - C y) := by
  classical
  let P := minpoly F x
  have hS' : ((S : Finset L) : Set L) = P.rootSet L := by
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly_of_splits L (IsGalois.splits F) x]
    ext y
    simp only [Finset.mem_coe, Set.mem_range, hS]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g.toAlgHom, hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨AlgEquiv.ofBijective g g.bijective, hg⟩
  have hroots : ((P.map (algebraMap F L)).roots.toFinset) = S := by
    apply Finset.coe_injective
    rw [hS', rootSet_def]
  have hsep : (P.map (algebraMap F L)).Separable := Polynomial.Separable.map (IsGalois.separable F x)
  have hnd := Polynomial.nodup_roots hsep
  have hm := (minpoly.monic (IsGalois.integral F x)).map (algebraMap F L)
  have hsplit := IsGalois.splits F x
  have he := hsplit.eq_prod_roots_of_monic hm
  have hp : P.map (algebraMap F L) = ∏ y ∈ S, (X - C y) := by
    rw [← hroots, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    exact he
  refine ⟨?_, hp⟩
  rw [← natDegree_map_eq_of_injective (algebraMap F L).injective, hp,
    natDegree_finsetProd_X_sub_C_eq_card]

private theorem fixed_kummer_root {p : ℕ} (hp : Odd p) {L : Type*} [Field L] [CharZero L]
    (δ : Gal(L/ℚ)) (hδ : δ ^ 2 = 1) {β u : L} (hβ : β ^ p = u) (hu : u ≠ 0)
    (hδu : δ u = u) : ∃ x : L, x ^ p = u ∧ δ x = x := by
  let m := (p + 1) / 2
  have htwo : 2 * m = p + 1 := by
    obtain ⟨k, hk⟩ := hp
    omega
  have hδδ : δ (δ β) = β := by
    have hh := congrArg (fun g : Gal(L/ℚ) => g β) hδ
    simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using hh
  refine ⟨(β * δ β) ^ m / u, ?_, ?_⟩
  · have ht : (δ β) ^ p = u := by rw [← map_pow, hβ, hδu]
    rw [div_pow, pow_right_comm, mul_pow, hβ, ht, ← pow_two, ← pow_mul, htwo, pow_succ]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hu)
  · simp [hδδ, hδu, mul_comm]

private theorem kummer_eigenvector {p : ℕ} [NeZero p] {K L : Type*} [Field K] [Field L]
    [Algebra K L] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (τ : Gal(L/K)) (β v : L) (k : K) (j t : ℕ)
    (hτ : τ β = (algebraMap K L ζ) ^ t * β)
    (hv : v ^ p = (algebraMap K L k * β ^ j) ^ p) (hnz : v ≠ 0) :
    τ v = ((algebraMap K L ζ) ^ t) ^ j * v := by
  let z := algebraMap K L ζ
  let w := algebraMap K L k * β ^ j
  have hwnz : w ≠ 0 := by
    intro hw
    change v ^ p = w ^ p at hv
    rw [hw, zero_pow (NeZero.ne p)] at hv
    exact hnz ((pow_eq_zero_iff (NeZero.ne p)).mp hv)
  have hratio : (v / w) ^ p = 1 := by
    rw [div_pow, hv, div_self (pow_ne_zero _ hwnz)]
  obtain ⟨i, hi, hval⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hratio
  have hv' : v = z ^ i * w := ((eq_div_iff hwnz).mp hval).symm
  rw [hv']
  dsimp only [w, z]
  simp only [map_mul, map_pow, AlgEquiv.commutes, hτ, mul_pow]
  ring

private theorem unit_ne_neg_self {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (a : (ZMod p)ˣ) :
    a ≠ -a := by
  intro ha
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp2
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hv := congrArg (fun b : (ZMod p)ˣ => (b : ZMod p)) ha
  simp only [Units.val_neg] at hv
  have hzero : (2 : ZMod p) * (a : ZMod p) = 0 := by
    rw [two_mul]
    nth_rw 1 [hv]
    exact neg_add_cancel _
  exact (mul_ne_zero htwo (Units.ne_zero a)) hzero

private theorem card_neg_squares {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (Finset.univ.image (fun a : (ZMod p)ˣ => -(a ^ 2))).card = (p - 1) / 2 := by
  classical
  let U := (ZMod p)ˣ
  let f : U →* U := powMonoidHom 2
  have hker : Nat.card f.ker = 2 := by
    let e : f.ker ≃ {x : U // x ∈ ({1, -1} : Finset U)} :=
      Equiv.subtypeEquivRight fun x => by
        change (x ^ 2 = 1) ↔ _
        simpa only [Finset.mem_insert, Finset.mem_singleton, one_pow] using
          (Units.sq_eq_sq_iff_eq_or_eq_neg (a := x) (b := 1))
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_pair (unit_ne_neg_self hp2 1)]
  have hr : Nat.card f.range = (Finset.univ.image (fun a : U => -(a ^ 2))).card := by
    let e : f.range ≃ {x : U // x ∈ Finset.univ.image (fun a : U => -(a ^ 2))} := {
      toFun := fun x => ⟨-(x : U), by
        obtain ⟨a, ha⟩ := x.property
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg Neg.neg ha⟩⟩
      invFun := fun x => ⟨-(x : U), by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.property
        exact ⟨a, by change a ^ 2 = -(x : U); simpa only [neg_neg] using congrArg Neg.neg ha⟩⟩
      left_inv := fun x => Subtype.ext (neg_neg _)
      right_inv := fun x => Subtype.ext (neg_neg _) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hc := f.ker.card_mul_index
  have hU : Nat.card U = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  rw [Subgroup.index_ker, hker, hr, hU] at hc
  change 2 * (Finset.univ.image (fun a : (ZMod p)ˣ => -(a ^ 2))).card = p - 1 at hc
  omega

/- Orthogonality detects exactly the negatives of the nonzero squares. -/

private def fourier {p : ℕ} [NeZero p] {L : Type*} [Field L]
    (z : L) (x : ZMod p → L) (n : (ZMod p)ˣ) : L :=
  ∑ t, x t * z ^ (t * (n : ZMod p)).val

private theorem fourier_diag {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    {z : L} (hz : IsPrimitiveRoot z p) (v : (ZMod p)ˣ → L) (n : (ZMod p)ˣ) :
    fourier z (fun t => ∑ a : (ZMod p)ˣ, v a * z ^ (t * ((a ^ 2 : (ZMod p)ˣ) : ZMod p)).val) n =
      ∑ a : (ZMod p)ˣ, if -(a ^ 2) = n then (p : L) * v a else 0 := by
  classical
  unfold fourier
  simp_rw [Finset.sum_mul, mul_assoc, ← mod_power_add hz.pow_eq_one, ← mul_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_root_power hz]
  apply Finset.sum_congr rfl
  intro a _
  have h : (((a ^ 2 : (ZMod p)ˣ) : ZMod p) + n) = 0 ↔ -(a ^ 2) = n := by
    rw [add_eq_zero_iff_neg_eq, Units.ext_iff, Units.val_neg]
  by_cases hn : -(a ^ 2) = n
  · rw [if_pos (h.mpr hn), if_pos hn, mul_comm]
  · rw [if_neg (mt h.mp hn), if_neg hn, mul_zero]

private theorem fourier_at_neg_square {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    (hp2 : 2 < p) {z : L} (hz : IsPrimitiveRoot z p) (v : (ZMod p)ˣ → L)
    (hv : ∀ a, v (-a) = v a) (a : (ZMod p)ˣ) :
    fourier z (fun t => ∑ b : (ZMod p)ˣ, v b * z ^ (t * ((b ^ 2 : (ZMod p)ˣ) : ZMod p)).val)
      (-(a ^ 2)) = (2 * p : L) * v a := by
  classical
  rw [fourier_diag hz v, ← Finset.sum_filter]
  have h : Finset.univ.filter (fun b : (ZMod p)ˣ => -(b ^ 2) = -(a ^ 2)) = {a, -a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_inj, Finset.mem_insert,
      Finset.mem_singleton, Units.sq_eq_sq_iff_eq_or_eq_neg]
  rw [h, Finset.sum_insert (Finset.notMem_singleton.mpr (unit_ne_neg_self hp2 a)),
    Finset.sum_singleton, hv]
  ring

private theorem fourier_injective {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    {z : L} (hz : IsPrimitiveRoot z p) {x : ZMod p → L} {n : (ZMod p)ˣ}
    (hshift : ∀ t s : ZMod p, x t = x s → ∀ j, x (j+t) = x (j+s))
    (hn : fourier z x n ≠ 0) :
    Function.Injective x := by
  classical
  have hs (t : ZMod p) : fourier z x n =
      (∑ j : ZMod p, x (j+t) * z ^ (j * (n : ZMod p)).val) * z ^ (t * (n : ZMod p)).val := by
    unfold fourier
    rw [Finset.sum_mul]
    apply Finset.sum_equiv (Equiv.addRight t).symm (by simp)
    intro j hj
    have he : (Equiv.addRight t).symm j = j - t := by
      apply (Equiv.addRight t).injective
      rw [Equiv.apply_symm_apply]
      exact (sub_add_cancel j t).symm
    rw [he]
    change _ = x ((j-t) + t) * z ^ ((j-t) * (n : ZMod p)).val * z ^ (t * (n : ZMod p)).val
    rw [mul_assoc, ← mod_power_add hz.pow_eq_one, ← add_mul, sub_add_cancel]
  intro t s he
  let m := ∑ j : ZMod p, x (j+t) * z ^ (j * (n : ZMod p)).val
  have hm : m ≠ 0 := by
    intro h
    exact hn ((hs t).trans (by change m * _ = 0; rw [h, zero_mul]))
  have hh := (hs t).symm.trans (hs s)
  simp_rw [← hshift t s he] at hh
  have hh' := mul_left_cancel₀ hm hh
  have hev := hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hh'
  have he' : t * (n : ZMod p) = s * (n : ZMod p) := by
    simpa using congrArg (fun v : ℕ => (v : ZMod p)) hev
  exact mul_right_cancel₀ (Units.ne_zero n) he'

open IsCyclotomicExtension

private theorem base_kummer_data (p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K] :
    ∃ (σ : (ZMod p)ˣ ≃* Gal(K/ℚ)) (u : K),
      (∀ a, σ a (zeta p ℚ K) = (zeta p ℚ K) ^ (a : ZMod p).val) ∧
      (∀ y : K, y ^ p ≠ u) ∧
      (∀ a, ∃ k : K, σ a u = k ^ p * u ^ squareIndex a) ∧
      (∀ a b, σ a u = σ b u ↔ a ^ 2 = b ^ 2) := by
  classical
  have hp : p.Prime := Fact.out
  let z := zeta p ℚ K
  have hz : IsPrimitiveRoot z p := zeta_spec p ℚ K
  let e := autEquivPow K (cyclotomic.irreducible_rat hp.pos)
  let σ := e.symm
  have hσ (a : (ZMod p)ˣ) : σ a z = z ^ (a : ZMod p).val := by
    have h := hz.autToPow_spec ℚ (σ a)
    change z ^ ((e (σ a) : (ZMod p)ˣ) : ZMod p).val = σ a z at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  obtain ⟨q, hpq, hq, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq p hp.ne_zero (Nat.coprime_one_left p)
  letI : NeZero q := ⟨hq.ne_zero⟩
  have hdiv : p ∣ q - 1 := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.sub hq.one_lt.le (le_refl 1) hqmod Nat.ModEq.rfl)
  obtain ⟨ρ, b, hb, hb'⟩ := residue_map hp hq hpq hdiv hz
  letI : Fact (1 < q ^ 2) := ⟨by nlinarith [hq.two_le]⟩
  let sI : (ZMod p)ˣ → 𝓞 K := fun a => b - hz.toInteger ^ (a : ZMod p).val
  let s : (ZMod p)ˣ → K := fun a => (sI a : K)
  have hsI₁ : ρ (sI 1) = q := by simpa [sI, ZMod.val_one] using hb
  have hsI₂ : ∀ a ≠ 1, IsUnit (ρ (sI a)) := hb'
  have hs (a) : s a ≠ 0 := by
    have hn : ρ (sI a) ≠ 0 := by
      by_cases ha : a = 1
      · rw [ha, hsI₁, ne_eq, ZMod.natCast_eq_zero_iff]
        exact fun h => by have := Nat.le_of_dvd hq.pos h; nlinarith [hq.two_le]
      · exact (hsI₂ a ha).ne_zero
    intro h
    have hh : sI a = 0 := Subtype.ext h
    exact hn (by rw [hh, map_zero])
  have hperm (a c : (ZMod p)ˣ) : σ a (s c) = s (a * c) := by
    change σ a (b - z ^ (c : ZMod p).val) = b - z ^ ((a * c : (ZMod p)ˣ) : ZMod p).val
    rw [map_sub, map_natCast, map_pow, hσ, Units.val_mul, mod_power_mul hz.pow_eq_one]
  let u := radicand s 1
  have hrad (a) : σ a u = radicand s a := permute_radicand s (σ a) a (hperm a)
  have hmap (a) : ((radicand sI a : 𝓞 K) : K) = radicand s a :=
    map_radicand (algebraMap (𝓞 K) K).toMonoidHom sI a
  have hstab (a : (ZMod p)ˣ) : σ a u = u → a ^ 2 = 1 := by
    intro h
    by_contra hn
    apply radicand_one_ne_of_residue hq ρ sI hsI₁ hsI₂ a hn
    apply Subtype.ext
    change (algebraMap (𝓞 K) K) (radicand sI a) = (algebraMap (𝓞 K) K) (radicand sI 1)
    exact (hmap a).trans ((hrad a).symm.trans (h.trans (hmap 1).symm))
  refine ⟨σ, u, hσ, ?_, ?_, ?_⟩
  · intro y hy
    exact radicand_ne_pow_of_residue hq ρ sI hsI₁ hsI₂ y (hy.trans (hmap 1).symm)
  · intro a
    rw [hrad]
    exact radicand_rel s hs a
  · intro a b
    constructor
    · intro h
      have hh : σ (b⁻¹ * a) u = u := by
        rw [map_mul, map_inv, AlgEquiv.mul_apply, h]
        exact (σ b).symm_apply_apply u
      have he := hstab _ hh
      rw [mul_pow, inv_pow, inv_mul_eq_one] at he
      exact he.symm
    · intro h
      rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
      · rw [h]
      · rw [h, hrad, hrad, radicand_neg]

private theorem product_split_support {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {L : Type*} [Field L] (R : (ZMod p)ˣ → L)
    (hR : ∀ n, (∀ a : (ZMod p)ˣ, -(a ^ 2) ≠ n) → R n = 0) :
    let good := Finset.univ.image (fun a : (ZMod p)ˣ => -(a ^ 2))
    (∏ n : (ZMod p)ˣ, (X - C (R n))) =
      (X : L[X]) ^ ((p - 1) / 2) * ∏ n ∈ good, (X - C (R n)) := by
  classical
  let good := Finset.univ.image (fun a : (ZMod p)ˣ => -(a ^ 2))
  change _ = _ * ∏ n ∈ good, (X - C (R n))
  rw [← Finset.prod_sdiff (Finset.subset_univ good)]
  congr 1
  have hc : (Finset.univ \ good).card = (p - 1) / 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ good), Finset.card_univ, ZMod.card_units,
      card_neg_squares hp2]
    have hp : p.Prime := Fact.out
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  rw [← hc]
  calc
    _ = ∏ _n ∈ Finset.univ \ good, (X : L[X]) := by
      apply Finset.prod_congr rfl
      intro n hn
      rw [hR n (fun a ha => (Finset.mem_sdiff.mp hn).2
        (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)), map_zero, sub_zero]
    _ = _ := Finset.prod_const _

set_option maxHeartbeats 2000000 in
private theorem answer_field (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (P Q : ℚ[X]) (z : L) (x : ZMod p → L),
        P.Monic ∧ Irreducible P ∧ P.natDegree = p ∧ Group.IsSolvable P.Gal ∧
        IsPrimitiveRoot z p ∧ Function.Injective x ∧ (∀ t, aeval (x t) P = 0) ∧
        Q.Monic ∧ Irreducible Q ∧ Q.natDegree = (p - 1) / 2 ∧ Q.eval 0 ≠ 0 ∧
        (∏ n : (ZMod p)ˣ, (X - C (fourier z x n ^ p))) =
          X ^ ((p - 1) / 2) * Q.map (algebraMap ℚ L) := by
  classical
  have hp : p.Prime := Fact.out
  let K := CyclotomicField p ℚ
  letI : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  letI : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  haveI : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let ζ := zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := zeta_spec p ℚ K
  obtain ⟨σ, u, hσ, hu, hrel, hstab⟩ := base_kummer_data p hp2 K
  have hu0 : u ≠ 0 := by simpa only [zero_pow hp.ne_zero, ne_comm] using hu 0
  let T := (X ^ p - C u : K[X])
  have hT : Irreducible T := X_pow_sub_C_irreducible_of_prime hp hu
  letI : Fact (Irreducible T) := ⟨hT⟩
  let L := AdjoinRoot T
  haveI : FiniteDimensional K L := (AdjoinRoot.powerBasis hT.ne_zero).finite
  haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  let f := algebraMap K L
  haveI : CharZero L := charZero_of_injective_algebraMap f.injective
  let z := f ζ
  have hz : IsPrimitiveRoot z p := hζ.map_of_injective f.injective
  let β := AdjoinRoot.root T
  have hβ : β ^ p = f u := root_X_pow_sub_C_pow p u
  have hprim : (primitiveRoots p K).Nonempty := ⟨ζ, (mem_primitiveRoots hp.pos).2 hζ⟩
  letI : IsSplittingField K L T := isSplittingField_AdjoinRoot_X_pow_sub_C hprim hT
  let e := autEquivZmod hT L hζ
  let r : Gal(L/ℚ) →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  have hrs : Function.Surjective r := by
    intro a
    obtain ⟨k, hk⟩ := hrel (σ.symm a)
    rw [σ.apply_symm_apply] at hk
    exact lift_kummer_aut a k _ hk
  let j := scalarKernelEquiv (F := ℚ) (K := K) (L := L)
  have hker : Nat.card r.ker = p := by
    rw [Nat.card_congr j.symm, Nat.card_congr e.toEquiv]
    change Nat.card (ZMod p) = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hKdim : Module.finrank ℚ K = p - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank (k := p) K, Nat.totient_prime hp]
  have hGalK : Nat.card Gal(K/ℚ) = p - 1 :=
    (IsGalois.card_aut_eq_finrank ℚ K).trans hKdim
  have hidx : r.ker.index = p - 1 := by
    rw [Subgroup.index_ker, r.range_eq_top_of_surjective hrs, Subgroup.card_top, hGalK]
  have hGdim : Nat.card Gal(L/ℚ) = p * (p - 1) := by
    have h := r.ker.card_mul_index
    rw [hker, hidx] at h
    exact h.symm
  haveI : IsGalois ℚ L := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [hGdim, ← Module.finrank_mul_finrank ℚ K L,
      finrank_of_isSplittingField_X_pow_sub_C hprim hT L, hKdim, mul_comm]
  have hcop : (Nat.card r.ker).Coprime (Nat.card Gal(K/ℚ)) := by
    rw [hker, hGalK, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨s, hs⟩ := complement_section r hrs hcop
  let γ := s.comp σ.toMonoidHom
  have hγ (a : (ZMod p)ˣ) : r (γ a) = σ a := hs _
  let τK := e.symm.toMonoidHom
  let τ := (AlgEquiv.restrictScalarsHom ℚ).comp τK
  have hτβ (t : ZMod p) : τK (Multiplicative.ofAdd t) β = z ^ t.val * β := by
    change e.symm (Multiplicative.ofAdd t) β = (algebraMap K L ζ) ^ t.val * β
    simpa only [e, ZMod.natCast_zmod_val, Algebra.smul_def, map_pow] using
      autEquivZmod_symm_apply_natCast hT L hβ hζ t.val
  have hdecomp (g : Gal(L/ℚ)) :
      ∃ (t : ZMod p) (a : (ZMod p)ˣ), g = τ (Multiplicative.ofAdd t) * γ a := by
    let a := σ.symm (r g)
    let g' := g * (γ a)⁻¹
    have hk : g' ∈ r.ker := by
      change r (g * (γ a)⁻¹) = 1
      rw [map_mul, map_inv, hγ, σ.apply_symm_apply, mul_inv_cancel]
    let k := j.symm ⟨g', hk⟩
    refine ⟨Multiplicative.toAdd (e k), a, ?_⟩
    have hke := congrArg Subtype.val (j.apply_symm_apply ⟨g', hk⟩)
    change (AlgEquiv.restrictScalars ℚ k) = g' at hke
    change g = AlgEquiv.restrictScalars ℚ (e.symm (e k)) * γ a
    rw [e.symm_apply_apply, hke]
    exact (inv_mul_cancel_right g (γ a)).symm
  have hact (g : Gal(L/ℚ)) (c : K) : g (f c) = f (r g c) :=
    (AlgEquiv.restrictNormal_commutes g K c).symm
  let δ := γ (-1)
  have hδ : δ ^ 2 = 1 := by rw [← map_pow]; simp
  have hδu : δ (f u) = f u := by
    rw [hact, hγ]
    have hh := (hstab (-1) 1).2 (by simp)
    rw [map_one, AlgEquiv.one_apply] at hh
    exact congrArg f hh
  obtain ⟨β', hβ', hδβ'⟩ := fixed_kummer_root (hp.odd_of_ne_two (by omega))
    δ hδ hβ (fun h => hu0 (f.injective (h.trans (map_zero f).symm))) hδu
  let v : (ZMod p)ˣ → L := fun a => γ a β'
  have hvp (a) : v a ^ p = f (σ a u) := by
    rw [show v a = γ a β' from rfl, ← map_pow, hβ', hact, hγ]
  have hvnz (a) : v a ≠ 0 := by
    intro h
    have hh := hvp a
    rw [h, zero_pow hp.ne_zero] at hh
    exact hu0 ((σ a).injective ((f.injective (hh.symm.trans (map_zero f).symm)).trans
      (map_zero (σ a)).symm))
  have hvneg (a : (ZMod p)ˣ) : v (-a) = v a := by
    change γ (-a) β' = γ a β'
    rw [show -a = a * (-1) by simp, map_mul, AlgEquiv.mul_apply]
    exact congrArg (fun y => γ a y) hδβ'
  have ht_v (t : ZMod p) (a : (ZMod p)ˣ) :
      τ (Multiplicative.ofAdd t) (v a) = z ^ (t * ((a ^ 2 : (ZMod p)ˣ) : ZMod p)).val * v a := by
    obtain ⟨k, hk⟩ := hrel a
    have hp_v : v a ^ p = (f k * β ^ squareIndex a) ^ p := by
      rw [hvp, hk, mul_pow, pow_right_comm, hβ, map_mul, map_pow, map_pow]
    rw [mod_power_mul hz.pow_eq_one]
    exact kummer_eigenvector hζ (τK (Multiplicative.ofAdd t)) β (v a) k (squareIndex a)
      t.val (hτβ t) hp_v (hvnz a)
  let x0 := ∑ a, v a
  let x := fun t : ZMod p => τ (Multiplicative.ofAdd t) x0
  have hxdiag (t) : x t = ∑ a : (ZMod p)ˣ, v a * z ^ (t * ((a ^ 2 : (ZMod p)ˣ) : ZMod p)).val := by
    change τ (Multiplicative.ofAdd t) (∑ a, v a) = _
    rw [map_sum]
    simp only [ht_v, mul_comm]
  have hxfix (a : (ZMod p)ˣ) : γ a x0 = x0 := by
    change γ a (∑ b, v b) = ∑ b, v b
    rw [map_sum]
    apply Finset.sum_equiv (Equiv.mulLeft a) (by simp)
    intro b hb
    change γ a (γ b β') = γ (a * b) β'
    rw [map_mul, AlgEquiv.mul_apply]
  have hxshift (j t : ZMod p) : τ (Multiplicative.ofAdd j) (x t) = x (j + t) := by
    change τ (Multiplicative.ofAdd j) (τ (Multiplicative.ofAdd t) x0) = _
    rw [← AlgEquiv.mul_apply, ← map_mul]
    rfl
  have hFourier (a : (ZMod p)ˣ) : fourier z x (-(a ^ 2)) = (2 * p : L) * v a := by
    unfold fourier
    simp_rw [hxdiag]
    exact fourier_at_neg_square hp2 hz v hvneg a
  have hscale : (2 * p : L) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hxinj : Function.Injective x := by
    apply fourier_injective (n := -((1 : (ZMod p)ˣ) ^ 2)) hz
    · intro t s h j
      rw [← hxshift, ← hxshift, h]
    · rw [hFourier]
      exact mul_ne_zero hscale (hvnz 1)
  let P := minpoly ℚ x0
  have hPint : IsIntegral ℚ x0 := IsGalois.integral ℚ x0
  have hProot (t : ZMod p) : aeval (x t) P = 0 := by
    change aeval (τ (Multiplicative.ofAdd t) x0) (minpoly ℚ x0) = 0
    rw [aeval_algHom_apply (τ (Multiplicative.ofAdd t)), minpoly.aeval, map_zero]
  have hOrbP (y : L) : y ∈ Finset.univ.image x ↔ ∃ g : Gal(L/ℚ), g x0 = y := by
    constructor
    · rintro hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨τ (Multiplicative.ofAdd t), rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨t, a, rfl⟩ := hdecomp g
      rw [AlgEquiv.mul_apply, hxfix]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hPdeg : P.natDegree = p := by
    rw [(orbit_minpoly x0 (Finset.univ.image x) hOrbP).1,
      Finset.card_image_of_injective _ hxinj, Finset.card_univ, ZMod.card]
  have hPsolvable : Group.IsSolvable P.Gal := by
    haveI : Group.IsSolvable Gal(K/ℚ) :=
      Group.isSolvable_of_isSolvable_injective (f := σ.symm.toMonoidHom) σ.symm.injective
    haveI : Group.IsSolvable Gal(L/K) := Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    haveI : Group.IsSolvable Gal(L/ℚ) := isSolvable_of_isScalarTower ℚ K L
    haveI : Fact ((P.map (algebraMap ℚ L)).Splits) := ⟨IsGalois.splits ℚ x0⟩
    exact Group.isSolvable_of_surjective (Polynomial.Gal.restrict_surjective P L)
  let R := fun n : (ZMod p)ˣ => fourier z x n ^ p
  let good := Finset.univ.image (fun a : (ZMod p)ˣ => -(a ^ 2))
  let w := (2 * p : L) ^ p * f u
  let Q := minpoly ℚ w
  have hR (a : (ZMod p)ˣ) : R (-(a ^ 2)) = (2 * p : L) ^ p * f (σ a u) := by
    change fourier z x (-(a ^ 2)) ^ p = _
    rw [hFourier, mul_pow, hvp]
  have hR0 (n : (ZMod p)ˣ) (hn : ∀ a : (ZMod p)ˣ, -(a ^ 2) ≠ n) : R n = 0 := by
    change fourier z x n ^ p = 0
    have hx : x = fun t => ∑ a : (ZMod p)ˣ, v a *
        z ^ (t * ((a ^ 2 : (ZMod p)ˣ) : ZMod p)).val := funext hxdiag
    rw [hx, fourier_diag hz v]
    simp only [if_neg (hn _), Finset.sum_const_zero, zero_pow hp.ne_zero]
  have hgoodinj : Set.InjOn R (good : Set (ZMod p)ˣ) := by
    intro n hn m hm he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hm
    rw [hR, hR] at he
    have hne : (2 * p : L) ^ p ≠ 0 := pow_ne_zero _ hscale
    exact congrArg Neg.neg ((hstab a b).mp (f.injective (mul_left_cancel₀ hne he)))
  have hOrbQ (y : L) : y ∈ good.image R ↔ ∃ g : Gal(L/ℚ), g w = y := by
    have hg (g : Gal(L/ℚ)) : g w = (2 * p : L) ^ p * f (r g u) := by
      dsimp only [w]
      rw [map_mul, map_pow, map_mul, map_ofNat, map_natCast, hact]
    constructor
    · intro hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
      exact ⟨γ a, by rw [hg, hγ, hR]⟩
    · rintro ⟨g, rfl⟩
      let a := σ.symm (r g)
      refine Finset.mem_image.mpr ⟨-(a ^ 2), Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hR, hg, σ.apply_symm_apply]
  obtain ⟨hQdeg, hQprod⟩ := orbit_minpoly w (good.image R) hOrbQ
  have hQdegree : Q.natDegree = (p - 1) / 2 := by
    rw [hQdeg, Finset.card_image_of_injOn hgoodinj]
    exact card_neg_squares hp2
  have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hscale) (_root_.map_ne_zero f |>.mpr hu0)
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro he
    have hmap : (Q.map (algebraMap ℚ L)).eval 0 = 0 := by
      rw [← map_zero (algebraMap ℚ L), eval_map, eval₂_at_apply, he, map_zero]
    rw [hQprod, eval_prod] at hmap
    obtain ⟨y, hy, hy0⟩ := Finset.prod_eq_zero_iff.mp hmap
    obtain ⟨g, rfl⟩ := (hOrbQ y).mp hy
    have hgy : g w ≠ 0 := (_root_.map_ne_zero g).mpr hw
    exact hgy (by simpa [eval_sub, eval_X, eval_C] using hy0)
  have hfactor : (∏ n : (ZMod p)ˣ, (X - C (R n))) =
      (X : L[X]) ^ ((p - 1) / 2) * Q.map (algebraMap ℚ L) := by
    rw [product_split_support hp2 R hR0, hQprod, Finset.prod_image hgoodinj]
  exact ⟨L, inferInstance, inferInstance, inferInstance, P, Q, z, x,
    minpoly.monic hPint, minpoly.irreducible hPint, hPdeg, hPsolvable, hz, hxinj, hProot,
    minpoly.monic (IsGalois.integral ℚ w), minpoly.irreducible (IsGalois.integral ℚ w),
    hQdegree, hQ0, hfactor⟩

private theorem answer :
    ∀ (p : ℕ) (hp : p.Prime), 2 < p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ (P Q : ℚ[X]) (ζ : ℂ) (x : ZMod p → ℂ),
        P.Monic ∧ Irreducible P ∧ P.natDegree = p ∧ Group.IsSolvable P.Gal ∧
        IsPrimitiveRoot ζ p ∧ Function.Injective x ∧ (∀ t, aeval (x t) P = 0) ∧
        Q.Monic ∧ Irreducible Q ∧ Q.natDegree = (p - 1) / 2 ∧ Q.eval 0 ≠ 0 ∧
        (∏ n : (ZMod p)ˣ, (X - C (fourier ζ x n ^ p))) =
          X ^ ((p - 1) / 2) * Q.map (algebraMap ℚ ℂ) := by
  intro p hp hp2
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, _, _, _, P, Q, z, x, hPm, hPi, hPd, hPs, hz, hxi, hxp, hQm, hQi, hQd, hQ0, hfactor⟩ :=
    answer_field p hp2
  let ι : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨P, Q, ι z, ι ∘ x, hPm, hPi, hPd, hPs, hz.map_of_injective ι.injective,
    ι.injective.comp hxi, ?_, hQm, hQi, hQd, hQ0, ?_⟩
  · intro t
    change aeval (ι (x t)) P = 0
    rw [aeval_algHom_apply ι, hxp, map_zero]
  · have hFourier (n : (ZMod p)ˣ) :
        ι (fourier z x n ^ p) = fourier (ι z) (ι ∘ x) n ^ p := by
      simp only [fourier, map_pow, map_sum, map_mul, Function.comp_apply]
    have h := congrArg (Polynomial.map ι.toRingHom) hfactor
    simpa only [Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_map, AlgHom.comp_algebraMap,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hFourier] using h

end Septic

theorem OMA.solution : type_of% @OMA.S_mo_151985.main := Septic.answer
