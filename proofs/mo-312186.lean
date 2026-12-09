import OMAStatements.S_mo_312186

namespace OMA.S_mo_312186

open MvPolynomial
open scoped Classical

noncomputable section

private abbrev K := GaloisField 2 2
private abbrev P := MvPolynomial ℕ K
private abbrev Stage (n : ℕ) := MvPolynomial (Fin n) K

private def includeStage (n : ℕ) : Stage n →+* P := (rename Fin.val).toRingHom

private lemma includeStage_inj (n : ℕ) : Function.Injective (includeStage n) :=
  rename_injective _ Fin.val_injective

private lemma stage_of_vars (p : P) {n : ℕ} (hp : ∀ i ∈ p.vars, i < n) :
    p ∈ Set.range (includeStage n) := by
  apply exists_rename_eq_of_vars_subset_range p Fin.val Fin.val_injective
  intro i hi
  exact ⟨⟨i, hp i hi⟩, rfl⟩

private lemma finite_stage (s : Finset P) : ∃ n, ∀ p ∈ s, p ∈ Set.range (includeStage n) := by
  refine ⟨(s.biUnion MvPolynomial.vars).sup (fun i => i + 1), ?_⟩
  intro p hp
  apply stage_of_vars
  intro i hi
  exact lt_of_lt_of_le (Nat.lt_succ_self i)
    (Finset.le_sup (f := fun i => i + 1) (Finset.mem_biUnion.mpr ⟨p, hp, hi⟩))

private def eraseVars {σ : Type} (s : Set σ) : MvPolynomial σ K →+* MvPolynomial σ K :=
  eval₂Hom C (fun i => if i ∈ s then 0 else X i)

private lemma erase_C {σ : Type} (s : Set σ) (c : K) : eraseVars s (C c) = C c := by
  simp [eraseVars]

private lemma erase_X {σ : Type} (s : Set σ) (i : σ) :
    eraseVars s (X i) = if i ∈ s then 0 else X i := by simp [eraseVars]

private lemma erase_ker {σ : Type} (s : Set σ) :
    RingHom.ker (eraseVars s) = Ideal.span (X '' s) := by
  let I : Ideal (MvPolynomial σ K) := Ideal.span (X '' s)
  apply le_antisymm
  · intro x hx
    have he : (Ideal.Quotient.mk I).comp (eraseVars s) = Ideal.Quotient.mk I := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [erase_C]
      · intro i
        simp only [RingHom.comp_apply, erase_X]
        split_ifs with hi
        · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span ⟨i, hi, rfl⟩
        · rfl
    have hx' := RingHom.congr_fun he x
    rw [RingHom.mem_ker] at hx
    rw [RingHom.comp_apply, hx, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hx'
    exact hx'
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    simp [RingHom.mem_ker, erase_X, hi]

private def coords (n : ℕ) : Ideal P := RingHom.ker (eraseVars (Set.Iio n))

private instance coords_prime (n : ℕ) : (coords n).IsPrime := RingHom.ker_isPrime _

private lemma X_mem_coords (n i : ℕ) : X i ∈ coords n ↔ i < n := by
  simp [coords, RingHom.mem_ker, erase_X, Set.mem_Iio, MvPolynomial.X_ne_zero]

private lemma comap_coords (n m : ℕ) :
    (coords n).comap (includeStage m) = Ideal.span (X '' {i : Fin m | (i : ℕ) < n}) := by
  have he : (eraseVars (Set.Iio n)).comp (includeStage m) =
      (includeStage m).comp (eraseVars {i : Fin m | (i : ℕ) < n}) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [includeStage, erase_C]
    · intro i
      simp only [RingHom.comp_apply, includeStage, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_X, erase_X, Set.mem_Iio, Set.mem_ofPred_eq]
      split_ifs <;> simp
  rw [coords, RingHom.comap_ker, he, RingHom.ker_comp_of_injective _ (includeStage_inj m), erase_ker]

private lemma coords_comap_height (n m : ℕ) :
    ((coords n).comap (includeStage m)).height ≤ n := by
  let s := (Finset.univ.filter fun i : Fin m => (i : ℕ) < n).image (X : Fin m → Stage m)
  have hs : ((s : Finset (Stage m)) : Set (Stage m)) = (X : Fin m → Stage m) '' {i : Fin m | (i : ℕ) < n} := by
    ext x
    simp [s]
  let Q := (coords n).comap (includeStage m)
  have : Q.IsPrime := Ideal.comap_isPrime _ (coords n)
  have he : Q = Ideal.span (s : Set (Stage m)) := (comap_coords n m).trans (congrArg Ideal.span hs.symm)
  have hp : Q ∈ (Ideal.span (s : Set (Stage m))).minimalPrimes := by
    rw [← he]
    exact ⟨⟨‹Q.IsPrime›, le_rfl⟩, fun _ h _ => h.2⟩
  apply (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans
  have hc : s.card ≤ n := by
    calc
      s.card ≤ (Finset.univ.filter fun i : Fin m => (i : ℕ) < n).card := Finset.card_image_le
      _ = ((Finset.univ.filter fun i : Fin m => (i : ℕ) < n).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card (by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      _ = n := Finset.card_range n
  exact_mod_cast hc

private lemma coords_height (n : ℕ) : (coords n).height ≤ n := by
  change (show PrimeSpectrum P from ⟨coords n, inferInstance⟩).asIdeal.height ≤ n
  rw [PrimeSpectrum.height_eq_orderHeight, Order.height_le_iff]
  intro l hl
  have hw (i : Fin l.length) : ∃ p : P,
      p ∈ (l (i.succ)).asIdeal ∧ p ∉ (l (i.castSucc)).asIdeal := by
    have hlt := l.step i
    exact SetLike.exists_of_lt hlt
  choose witness hw using hw
  obtain ⟨m, hm⟩ := finite_stage (Finset.univ.image witness)
  let lc : LTSeries (PrimeSpectrum (Stage m)) :=
    ⟨l.length, fun i => PrimeSpectrum.comap (includeStage m) (l i), fun i => by
      refine lt_of_le_of_ne (Ideal.comap_mono (l.step i).le) ?_
      intro he
      obtain ⟨p, hp⟩ := hm (witness i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hmem : p ∈ (PrimeSpectrum.comap (includeStage m) (l i.succ)).asIdeal := by
        change includeStage m p ∈ (l i.succ).asIdeal
        rw [hp]
        exact (hw i).1
      change p ∈ (l i.succ).asIdeal.comap (includeStage m) at hmem
      change p ∈ (l i.succ).asIdeal.comap (includeStage m) at hmem
      rw [← he] at hmem
      exact (hw i).2 (hp ▸ hmem)⟩
  have hlast : lc.last ≤ PrimeSpectrum.comap (includeStage m) ⟨coords n, inferInstance⟩ :=
    Ideal.comap_mono hl
  refine (Order.length_le_height hlast).trans ?_
  rw [← PrimeSpectrum.height_eq_orderHeight]
  exact coords_comap_height n m

private def stageSplit (n : ℕ) : P ≃ₐ[K] MvPolynomial ℕ (Stage n) :=
  (renameEquiv K ((finSumNatEquiv n).symm.trans (Equiv.sumComm (Fin n) ℕ))).trans
    (sumAlgEquiv K ℕ (Fin n))

private lemma stageSplit_includes (n : ℕ) :
    (stageSplit n).toRingHom.comp (includeStage n) = C := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [stageSplit, includeStage, sumAlgEquiv_C_inl]
  · intro i
    simp [stageSplit, includeStage, sumAlgEquiv_X_inr]

private lemma map_C_prime {σ R : Type} [CommRing R] (Q : Ideal R) [Q.IsPrime] :
    (Q.map (C : R →+* MvPolynomial σ R)).IsPrime := by
  let f : MvPolynomial σ R →+* MvPolynomial σ (R ⧸ Q) := MvPolynomial.map (Ideal.Quotient.mk Q)
  have h : Q.map (C : R →+* MvPolynomial σ R) = RingHom.ker f := by
    ext p
    simp only [MvPolynomial.mem_map_C_iff, RingHom.mem_ker, f, MvPolynomial.ext_iff, coeff_map,
      coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  rw [h]
  exact RingHom.ker_isPrime f

private def extendStage (Q : Ideal P) (n : ℕ) : Ideal P :=
  (Q.comap (includeStage n)).map (includeStage n)

private lemma extendStage_prime (Q : Ideal P) [Q.IsPrime] (n : ℕ) : (extendStage Q n).IsPrime := by
  let A := Q.comap (includeStage n)
  have : A.IsPrime := Ideal.comap_isPrime _ Q
  have he : ((extendStage Q n).map (stageSplit n).toRingHom) = A.map C := by
    rw [extendStage, Ideal.map_map, stageSplit_includes]
  have hp : (A.map (C : Stage n →+* MvPolynomial ℕ (Stage n))).IsPrime := map_C_prime A
  have hc := Ideal.comap_isPrime ((stageSplit n).toRingHom) (A.map C)
  rwa [← he, Ideal.comap_map_of_bijective (stageSplit n).toRingHom (stageSplit n).bijective] at hc

private lemma extendStage_le (Q : Ideal P) (n : ℕ) : extendStage Q n ≤ Q :=
  Ideal.map_le_iff_le_comap.mpr le_rfl

private lemma mem_extendStage (Q : Ideal P) {n : ℕ} {x : P} (hx : x ∈ Q)
    (hr : x ∈ Set.range (includeStage n)) : x ∈ extendStage Q n := by
  obtain ⟨y, rfl⟩ := hr
  exact Ideal.mem_map_of_mem _ hx

private lemma extendStage_mono (Q : Ideal P) : Monotone (extendStage Q) := by
  intro n m h
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  apply mem_extendStage Q hf
  let i : Fin n → Fin m := fun j => ⟨j.val, j.isLt.trans_le h⟩
  refine ⟨rename i f, ?_⟩
  change rename Fin.val (rename i f) = rename Fin.val f
  rw [rename_rename]
  rfl

private lemma prime_fg_poly (Q : Ideal P) [Q.IsPrime] (hQ : Q.height < ⊤) : Q.FG := by
  by_contra hn
  have hne (n : ℕ) : extendStage Q n ≠ Q := by
    intro he
    exact hn (he ▸ Ideal.FG.map (IsNoetherian.noetherian (Q.comap (includeStage n))) (includeStage n))
  have step (n : ℕ) : ∃ m, extendStage Q n < extendStage Q m := by
    obtain ⟨x, hx, hx'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (extendStage_le Q n) (hne n))
    obtain ⟨r, hr⟩ := finite_stage {x}
    have hrx := hr x (Finset.mem_singleton_self x)
    refine ⟨max r n, lt_of_le_of_ne (extendStage_mono Q (le_max_right _ _)) ?_⟩
    intro he
    exact hx' (he.symm ▸ extendStage_mono Q (le_max_left _ _) (mem_extendStage Q hx hrx))
  have hbig (a : ℕ) : ∃ n, (a : ℕ∞) ≤ (extendStage Q n).height := by
    induction a with
    | zero => exact ⟨0, bot_le⟩
    | succ a ih =>
      obtain ⟨n, hn'⟩ := ih
      obtain ⟨m, hnm⟩ := step n
      have := extendStage_prime Q n
      have := extendStage_prime Q m
      refine ⟨m, ?_⟩
      rw [Nat.cast_succ]
      exact (add_le_add_left hn' 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hnm)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hQ.ne
  obtain ⟨n, hn'⟩ := hbig (a + 1)
  have hh := hn'.trans (Ideal.height_mono (extendStage_le Q n))
  exact (not_le_of_gt (Nat.lt_succ_self a)) (by exact_mod_cast (ha ▸ hh))


private def pMax : Ideal P := RingHom.ker MvPolynomial.constantCoeff
private instance : pMax.IsPrime := RingHom.ker_isPrime _
private abbrev T := Localization.AtPrime pMax
private abbrev toT : P →+* T := algebraMap P T

private def liftConstant : K →+* T := toT.comp MvPolynomial.C

private def residue : T →+* K := IsLocalization.lift (M := pMax.primeCompl)
  (g := MvPolynomial.constantCoeff) (fun y => isUnit_iff_ne_zero.mpr y.2)

private lemma residue_toT (p : P) : residue (toT p) = MvPolynomial.constantCoeff p :=
  IsLocalization.lift_eq _ p

private lemma residue_constant (c : K) : residue (liftConstant c) = c := by
  simp [liftConstant, residue_toT]

private lemma ker_residue : RingHom.ker residue = IsLocalRing.maximalIdeal T :=
  IsLocalRing.ker_eq_maximalIdeal residue (fun c => ⟨liftConstant c, residue_constant c⟩)

private instance : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
  (le_nonZeroDivisors_of_noZeroDivisors (show (0 : P) ∉ pMax.primeCompl from fun hz => hz pMax.zero_mem))

private lemma coords_le_max (n : ℕ) : coords n ≤ pMax := by
  rw [coords, erase_ker]
  apply Ideal.span_le.mpr
  rintro p ⟨i, _, rfl⟩
  simp [pMax]

private lemma coords_disjoint (n : ℕ) : Disjoint (pMax.primeCompl : Set P) ↑(coords n) :=
  Set.disjoint_left.mpr (fun _ hc hp => hc (coords_le_max n hp))

private def localCoords (n : ℕ) : Ideal T := (coords n).map toT

private instance (n : ℕ) : (localCoords n).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint pMax.primeCompl T _ (coords_prime n) (coords_disjoint n)

private lemma comap_localCoords (n : ℕ) : (localCoords n).comap toT = coords n :=
  IsLocalization.under_map_of_isPrime_disjoint pMax.primeCompl T (coords_prime n) (coords_disjoint n)

private lemma localCoords_height (n : ℕ) : (localCoords n).height ≤ n := by
  rw [← IsLocalization.height_under pMax.primeCompl (localCoords n)]
  change ((localCoords n).comap toT).height ≤ n
  rw [comap_localCoords]
  exact coords_height n

private lemma finiteHeightPrime_fg_T (Q : Ideal T) [Q.IsPrime] (hQ : Q.height < ⊤) : Q.FG := by
  have hh := IsLocalization.height_under pMax.primeCompl Q
  have hh' : (Q.comap toT).height < ⊤ := hh.trans_lt hQ
  have : (Q.comap toT).IsPrime := Ideal.comap_isPrime _ Q
  have hfg := Ideal.FG.map (prime_fg_poly (Q.comap toT) hh') toT
  rwa [IsLocalization.map_under pMax.primeCompl T Q] at hfg

private lemma p_mem_coords_of_stage {p : P} {n : ℕ} (hp : p ∈ pMax)
    (hr : p ∈ Set.range (includeStage n)) : p ∈ coords n := by
  obtain ⟨f, rfl⟩ := hr
  change eraseVars (Set.Iio n) (includeStage n f) = 0
  have he : (eraseVars (Set.Iio n)).comp (includeStage n) =
      (MvPolynomial.C : K →+* P).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [includeStage, erase_C]
    · intro i
      simp [includeStage, erase_X, i.isLt]
  have hconst : MvPolynomial.constantCoeff f = 0 := by
    simpa [pMax, includeStage, RingHom.mem_ker, constantCoeff_rename] using hp
  simp [← RingHom.comp_apply, he, hconst]

private lemma fg_T_le_coords (J : Ideal T) (hJ : J ≠ ⊤) (hf : J.FG) :
    ∃ n, J ≤ localCoords n := by
  obtain ⟨s, hs⟩ := hf
  have hnum (x : T) (hx : x ∈ s) : ∃ p : P, p ∈ pMax ∧ ∃ y : pMax.primeCompl,
      x = IsLocalization.mk' T p y := by
    obtain ⟨⟨p,y⟩, he⟩ := IsLocalization.surj pMax.primeCompl x
    have hxJ : x ∈ J := hs ▸ Ideal.subset_span hx
    have hpT : toT p ∈ IsLocalRing.maximalIdeal T :=
      he ▸ (IsLocalRing.maximalIdeal T).mul_mem_right _ (IsLocalRing.le_maximalIdeal hJ hxJ)
    have hp : p ∈ pMax := by
      rw [← Localization.AtPrime.under_maximalIdeal (I := pMax)]
      exact hpT
    exact ⟨p, hp, y, IsLocalization.eq_mk'_iff_mul_eq.2 he⟩
  choose p hp y hy using fun x : s => hnum x.1 x.2
  obtain ⟨n, hn⟩ := finite_stage (Finset.univ.image p)
  refine ⟨n, ?_⟩
  rw [← hs]
  apply Ideal.span_le.mpr
  intro x hx
  let xs : s := ⟨x, hx⟩
  have hf' := p_mem_coords_of_stage (hp xs) (hn (p xs) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  change xs.1 ∈ localCoords n
  rw [hy xs, IsLocalization.mk'_mem_iff]
  exact Ideal.mem_map_of_mem _ hf'

private lemma localMax_not_fg : ¬ (IsLocalRing.maximalIdeal T).FG := by
  intro hf
  obtain ⟨n, hn⟩ := fg_T_le_coords _ (Ideal.IsMaximal.ne_top inferInstance) hf
  have hmem : toT (X n) ∈ IsLocalRing.maximalIdeal T := by
    rw [← ker_residue, RingHom.mem_ker, residue_toT, constantCoeff_X]
  have hh : X n ∈ (localCoords n).comap toT := hn hmem
  rw [comap_localCoords, X_mem_coords] at hh
  exact (lt_irrefl n) hh


private def smallResidueRing : Subring T := ((algebraMap (ZMod 2) K).range).comap residue
private abbrev R := smallResidueRing
private abbrev includeR : R →+* T := smallResidueRing.subtype

private lemma mem_smallResidueRing (t : T) : t ∈ smallResidueRing ↔ residue t = 0 ∨ residue t = 1 := by
  change (∃ a : ZMod 2, algebraMap (ZMod 2) K a = residue t) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact Or.inl ((map_zero (algebraMap (ZMod 2) K)).symm.trans ha |>.symm)
    · exact Or.inr ((map_one (algebraMap (ZMod 2) K)).symm.trans ha |>.symm)
  · rintro (h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩

private lemma residue_zero_mem (t : T) (ht : residue t = 0) : t ∈ smallResidueRing :=
  (mem_smallResidueRing t).2 (Or.inl ht)

private lemma includeR_isUnit_iff (a : R) : IsUnit a ↔ residue (includeR a) ≠ 0 := by
  constructor
  · intro h
    exact isUnit_iff_ne_zero.mp (h.map (residue.comp includeR))
  · intro h
    have h1 : residue a.1 = 1 := ((mem_smallResidueRing _).1 a.2).resolve_left h
    have hu : IsUnit a.1 := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← ker_residue, RingHom.mem_ker]
      exact h
    obtain ⟨u, hu⟩ := hu
    have hinv : residue (↑u⁻¹ : T) = 1 := by
      calc
        _ = residue (↑u * (↑u⁻¹ : T)) := by rw [map_mul, hu, h1, one_mul]
        _ = 1 := by simp
    apply IsUnit.of_mul_eq_one (b := (⟨↑u⁻¹, (mem_smallResidueRing _).2 (Or.inr hinv)⟩ : R))
    apply Subtype.ext
    change a.1 * (↑u⁻¹ : T) = 1
    rw [← hu, Units.mul_inv]

private instance : IsLocalRing R := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rw [mem_nonunits_iff, includeR_isUnit_iff, not_ne_iff] at ha hb ⊢
  rw [map_add, map_add, ha, hb, add_zero]

private instance : Module.Finite R T := by
  let := Fintype.ofFinite K
  let s : Finset T := Finset.univ.image liftConstant
  refine ⟨⟨s, eq_top_iff.mpr ?_⟩⟩
  intro t _
  let b : R := ⟨t - liftConstant (residue t), residue_zero_mem _ (by simp [residue_constant])⟩
  have hc (c : K) : liftConstant c ∈ Submodule.span R (s : Set T) :=
    Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have hs : b • liftConstant 1 ∈ Submodule.span R (s : Set T) := Submodule.smul_mem _ b (hc 1)
  have he : b • liftConstant 1 = t - liftConstant (residue t) := by
    change (t - liftConstant (residue t)) * liftConstant 1 = _
    rw [map_one, mul_one]
  rw [he] at hs
  convert (Submodule.span R (s : Set T)).add_mem hs (hc (residue t)) using 1
  simp

private lemma prime_mem_R (Q : Ideal T) [Q.IsPrime] {t : T} (ht : t ∈ Q) : t ∈ smallResidueRing :=
  residue_zero_mem t (show t ∈ RingHom.ker residue from ker_residue.symm ▸ IsLocalRing.le_maximalIdeal_of_isPrime Q ht)

private lemma prime_comap_le (a b : PrimeSpectrum T) :
    PrimeSpectrum.comap includeR a ≤ PrimeSpectrum.comap includeR b ↔ a ≤ b := by
  constructor
  · intro hab t ht
    exact hab (show (⟨t, prime_mem_R a.asIdeal ht⟩ : R) ∈ a.asIdeal.comap includeR from ht)
  · exact Ideal.comap_mono

private def primeIso : PrimeSpectrum T ≃o PrimeSpectrum R where
  toEquiv := Equiv.ofBijective (PrimeSpectrum.comap includeR) ⟨by
    intro a b hab
    exact le_antisymm ((prime_comap_le a b).1 hab.le) ((prime_comap_le b a).1 hab.symm.le),
    by
      intro a
      have hinj : Function.Injective (algebraMap R T) := Subtype.val_injective
      have hk : RingHom.ker (algebraMap R T) ≤ a.asIdeal := by
        intro x hx
        have hx' : algebraMap R T x = 0 := hx
        have he : x = 0 := hinj (hx'.trans (map_zero _).symm)
        exact he.symm ▸ a.asIdeal.zero_mem
      obtain ⟨Q, hQ, he⟩ := a.asIdeal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := T) hk
      exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext he⟩⟩
  map_rel_iff' := prime_comap_le _ _

private lemma height_comap_R (Q : Ideal T) [Q.IsPrime] : (Q.comap includeR).height = Q.height := by
  let p : PrimeSpectrum T := ⟨Q, ‹Q.IsPrime›⟩
  change (primeIso p).asIdeal.height = p.asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight, Order.height_orderIso]

private lemma fg_comap_prime (Q : Ideal T) [Q.IsPrime] (hQ : Q.FG) : (Q.comap includeR).FG := by
  let P' := Q.comap includeR
  let Q' : Submodule R T := Q.restrictScalars R
  have hfg : Q'.FG := Submodule.FG.restrictScalars hQ
  have : Module.Finite R Q' := Module.Finite.of_fg hfg
  let f : Q' →ₗ[R] P' := {
    toFun := fun t => ⟨⟨t.1, prime_mem_R Q t.2⟩, t.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun t => ⟨⟨t.1.1, t.2⟩, rfl⟩
  have : Module.Finite R P' := Module.Finite.of_surjective f hf
  exact Module.Finite.iff_fg.mp inferInstance

private lemma fg_proper_R_height (I : Ideal R) (hI : I ≠ ⊤) (hfg : I.FG) : I.height < ⊤ := by
  have hmap : I.map includeR ≤ IsLocalRing.maximalIdeal T := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have hx' := IsLocalRing.le_maximalIdeal hI hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, includeR_isUnit_iff, not_ne_iff] at hx'
    exact ker_residue ▸ hx'
  obtain ⟨n, hn⟩ := fg_T_le_coords (I.map includeR)
    (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance) hmap) (Ideal.FG.map hfg _)
  have hle : I ≤ (localCoords n).comap includeR := Ideal.map_le_iff_le_comap.mp hn
  exact ((Ideal.height_mono hle).trans_eq (height_comap_R (localCoords n))).trans_lt
    ((localCoords_height n).trans_lt (ENat.natCast_lt_top n))

private lemma exists_other_residue : ∃ b : K, b ≠ 0 ∧ b ≠ 1 := by
  by_contra h
  push Not at h
  let f : K → Bool := fun x => decide (x = 1)
  have hf : Function.Injective f := by
    intro x y hxy
    rcases eq_or_ne x 0 with hx | hx <;> rcases eq_or_ne y 0 with hy | hy
    · exact hx.trans hy.symm
    · simp [f, hx, h y hy, zero_ne_one] at hxy
    · simp [f, hy, h x hx, zero_ne_one] at hxy
    · exact (h x hx).trans (h y hy).symm
  have hc := Nat.card_le_card_of_injective f hf
  rw [GaloisField.card 2 2 (by decide : 2 ≠ 0)] at hc
  norm_num at hc

private def maxR : Ideal R := (IsLocalRing.maximalIdeal T).comap includeR

private lemma maxR_not_fg : ¬ maxR.FG := by
  intro hf
  apply localMax_not_fg
  have he : maxR.map includeR = IsLocalRing.maximalIdeal T := by
    apply le_antisymm Ideal.map_comap_le
    intro t ht
    let r : R := ⟨t, prime_mem_R (IsLocalRing.maximalIdeal T) ht⟩
    exact Ideal.mem_map_of_mem includeR (show r ∈ maxR from ht)
  exact he ▸ Ideal.FG.map hf includeR

private lemma bad_intersection : ∃ I J : Ideal R, I.FG ∧ J.FG ∧ ¬ (I ⊓ J).FG := by
  obtain ⟨b, hb0, hb1⟩ := exists_other_residue
  let x : T := toT (X 0)
  have hx : residue x = 0 := by simp [x, residue_toT]
  have hxne : x ≠ 0 := by simp [x]
  let a : R := ⟨x, residue_zero_mem _ hx⟩
  let c : R := ⟨liftConstant b * x, residue_zero_mem _ (by simp [hx])⟩
  let I : Ideal R := Ideal.span {a}
  let J : Ideal R := Ideal.span {c}
  refine ⟨I, J, Submodule.fg_span_singleton _, Submodule.fg_span_singleton _, ?_⟩
  let f : R →ₗ[R] R := LinearMap.mulLeft R a
  have hf : Function.Injective f := mul_right_injective₀ (show a ≠ 0 from fun h => hxne (congrArg Subtype.val h))
  have he : Submodule.map f maxR = I ⊓ J := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : residue r.1 = 0 := by
        change r.1 ∈ IsLocalRing.maximalIdeal T at hr
        rw [← ker_residue] at hr
        exact hr
      let t : R := ⟨liftConstant b⁻¹ * r.1, residue_zero_mem _ (by simp [hr'])⟩
      change a * r ∈ I ⊓ J
      refine ⟨Ideal.mem_span_singleton.mpr ⟨r, rfl⟩, Ideal.mem_span_singleton.mpr ⟨t, ?_⟩⟩
      apply Subtype.ext
      change x * r.1 = liftConstant b * x * (liftConstant b⁻¹ * r.1)
      rw [show liftConstant b * x * (liftConstant b⁻¹ * r.1) =
        liftConstant b * liftConstant b⁻¹ * (x * r.1) by ring,
        ← map_mul, mul_inv_cancel₀ hb0, map_one, one_mul]
    · rintro ⟨hzI, hzJ⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hzI
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hzJ
      have hprod : x * r.1 = x * (liftConstant b * s.1) := by
        have h := congrArg Subtype.val (hr.symm.trans hs)
        change x * r.1 = liftConstant b * x * s.1 at h
        simpa only [mul_left_comm, mul_assoc] using h
      have hres := congrArg residue (mul_left_cancel₀ hxne hprod)
      rw [map_mul, residue_constant] at hres
      have hr0 : residue r.1 = 0 := by
        rcases (mem_smallResidueRing _).1 s.2 with hs0 | hs1
        · simpa [hs0] using hres
        · rcases (mem_smallResidueRing _).1 r.2 with hr0 | hr1
          · exact hr0
          · exact False.elim (hb1 (by simpa [hs1, hr1] using hres.symm))
      refine ⟨r, ?_, hr.symm⟩
      change r.1 ∈ IsLocalRing.maximalIdeal T
      rw [← ker_residue]
      exact hr0
  intro hfg
  apply maxR_not_fg
  exact Submodule.fg_of_fg_map_injective f hf (he.symm ▸ hfg)

end
end OMA.S_mo_312186

open OMA.S_mo_312186

theorem OMA.solution : type_of% @OMA.S_mo_312186.main := by
  refine ⟨R, inferInstance, inferInstance, inferInstance, ?_, ?_, fg_proper_R_height, bad_intersection⟩
  · intro h
    exact maxR_not_fg (IsNoetherian.noetherian maxR)
  · intro Q hQ hheight
    obtain ⟨P', hp⟩ := primeIso.surjective ⟨Q, hQ⟩
    have hcomap : P'.asIdeal.comap includeR = Q := congrArg PrimeSpectrum.asIdeal hp
    rw [← hcomap] at hheight ⊢
    have : P'.asIdeal.IsPrime := P'.isPrime
    exact fg_comap_prime P'.asIdeal
      (finiteHeightPrime_fg_T P'.asIdeal (height_comap_R P'.asIdeal ▸ hheight))
