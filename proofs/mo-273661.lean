import OMAStatements.S_mo_273661
import Mathlib

namespace OMA.S_mo_273661

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

section Series

variable {R T : Type*} [CommRing R] [CommRing T]

def retainedProduct {m : ℕ} (d : Fin m → ℕ) (c : Vars d → R) : Polynomial R :=
  ∏ b : Fin m, factor (fun i : Fin (d b) => c ⟨b, i⟩)

lemma factor_coeff_zero {n : ℕ} (c : Fin n → R) : (factor c).coeff 0 = 1 := by
  simp [factor]

lemma factor_coeff_index {n : ℕ} (c : Fin n → R) (i : Fin n) :
    (factor c).coeff (i.val + 1) = c i := by
  classical
  simp only [factor, Polynomial.coeff_add, Polynomial.coeff_one, Nat.succ_ne_zero,
    if_false, zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Nat.add_right_cancel_iff, ← Fin.ext_iff]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (by simp)

lemma factor_coeff_large {n k : ℕ} (c : Fin n → R) (hk : n < k) :
    (factor c).coeff k = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp only [factor, Polynomial.coeff_add, Polynomial.coeff_one, hk0, if_false, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  rw [if_neg (by omega)]

lemma map_factor {n : ℕ} (f : R →+* T) (c : Fin n → R) :
    Polynomial.map f (factor c) = factor (f ∘ c) := by
  simp [factor, Polynomial.map_sum]

lemma map_retainedProduct {m : ℕ} (d : Fin m → ℕ) (f : R →+* T) (c : Vars d → R) :
    Polynomial.map f (retainedProduct d c) = retainedProduct d (f ∘ c) := by
  simp [retainedProduct, Polynomial.map_prod, map_factor, Function.comp_def]

lemma map_retainedProduct_congr {m : ℕ} (d : Fin m → ℕ) (f : R →+* T)
    (c : Vars d → R) (y : Vars d → T) (h : ∀ i, f (c i) = y i) :
    Polynomial.map f (retainedProduct d c) = retainedProduct d y := by
  rw [map_retainedProduct, show f ∘ c = y from _root_.funext h]

lemma map_factor_congr {n : ℕ} (f : R →+* T) (c : Fin n → R) (y : Fin n → T)
    (h : ∀ i, f (c i) = y i) : Polynomial.map f (factor c) = factor y := by
  rw [map_factor, show f ∘ c = y from _root_.funext h]

lemma retainedProduct_coeff_zero {m : ℕ} (d : Fin m → ℕ) (c : Vars d → R) :
    (retainedProduct d c).coeff 0 = 1 := by
  change Polynomial.constantCoeff (retainedProduct d c) = 1
  rw [retainedProduct, map_prod]
  exact Finset.prod_eq_one fun b _ => factor_coeff_zero _

def geometricSeries (a : R) : PowerSeries R := PowerSeries.mk fun k => (-a) ^ k

lemma linear_mul_geom (a : R) :
    (1 + PowerSeries.monomial 1 a) * geometricSeries a = 1 := by
  have ha : PowerSeries.monomial 1 a = PowerSeries.C a * PowerSeries.X := by
    change _ = PowerSeries.C a * PowerSeries.monomial 1 1
    simpa using (PowerSeries.monomial_mul_monomial 0 1 a (1 : R)).symm
  apply PowerSeries.ext
  intro k
  rw [ha, add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]
  cases k with
  | zero => simp [geometricSeries, PowerSeries.coeff_one]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [geometricSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
    rw [pow_succ']
    ring

lemma coeff_prod_geometricSeries {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → R) (k : ℕ) :
    PowerSeries.coeff k (∏ i, geometricSeries (x i)) =
      (-1) ^ k * ∑ s : Sym σ k, (s.1.map x).prod := by
  classical
  rw [PowerSeries.coeff_prod, Finset.mul_sum, ← Finset.sum_attach]
  let e : Sym σ k ≃ ↥((Finset.univ : Finset σ).finsuppAntidiag k) :=
    (Sym.equivNatSum σ k).trans (Equiv.subtypeEquivRight fun a => by
      simp [Finset.mem_finsuppAntidiag, Finsupp.sum_fintype])
  refine (Fintype.sum_equiv e _ _ fun s => ?_).symm
  have he (i : σ) : (e s).val i = s.1.count i := by
    exact Sym.coe_equivNatSum_apply_apply σ k s i
  have hk : ∑ i : σ, (e s).val i = k := (Finset.mem_finsuppAntidiag.mp (e s).property).1
  calc
    (-1) ^ k * (s.1.map x).prod =
        (-1) ^ k * ∏ i : σ, x i ^ (e s).val i := by
          congr 1
          rw [Finset.prod_multiset_map_count]
          simp_rw [he]
          refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hn : i ∉ s.1 := fun h => hi (Multiset.mem_toFinset.mpr h)
          rw [Multiset.count_eq_zero_of_notMem hn, pow_zero]
    _ = ∏ i : σ, PowerSeries.coeff ((e s).val i) (geometricSeries (x i)) := by
          simp only [geometricSeries, PowerSeries.coeff_mk, ← neg_one_mul (x _), mul_pow,
            Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]

lemma coeff_prod_linear {σ : Type*} [Fintype σ] (x : σ → R) (k : ℕ) :
    PowerSeries.coeff k (∏ i, (1 + PowerSeries.monomial 1 (x i))) =
      ∑ s ∈ (Finset.univ : Finset σ).powersetCard k, ∏ i ∈ s, x i := by
  classical
  rw [Finset.prod_one_add, map_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  have hh : (∏ i ∈ s, PowerSeries.monomial 1 (x i)) =
      PowerSeries.monomial s.card (∏ i ∈ s, x i) := by
    simpa using PowerSeries.prod_monomial (fun _ : σ => 1) x s
  rw [hh, PowerSeries.coeff_monomial]
  by_cases h : k = s.card <;> simp [h, eq_comm]

lemma factor_esymm {σ : Type*} (n : ℕ) (v : Fin n → σ) :
    ((factor (fun i : Fin n => rename (R := ℚ) v (esymm (Fin n) ℚ (i.val + 1))) :
      Polynomial (MvPolynomial σ ℚ)) : PowerSeries (MvPolynomial σ ℚ)) =
      ∏ i : Fin n, (1 + PowerSeries.monomial 1 (X (v i))) := by
  classical
  apply PowerSeries.ext
  intro k
  rw [Polynomial.coeff_coe, coeff_prod_linear]
  have hk : rename (R := ℚ) v (esymm (Fin n) ℚ k) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, X (v i) := by
    simp [esymm]
  rw [← hk]
  cases k with
  | zero => simp [factor_coeff_zero]
  | succ k =>
    by_cases h : k < n
    · exact factor_coeff_index _ ⟨k, h⟩
    · rw [factor_coeff_large _ (by omega), hk]
      rw [Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_succ_of_le (Nat.le_of_not_gt h)),
        Finset.sum_empty]

lemma retainedProduct_esymm {m : ℕ} (d : Fin m → ℕ) :
    ((retainedProduct d (elem d) : Polynomial (MvPolynomial (Vars d) ℚ)) :
      PowerSeries (MvPolynomial (Vars d) ℚ)) =
      ∏ i : Vars d, (1 + PowerSeries.monomial 1 (X i)) := by
  classical
  rw [retainedProduct, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, elem, factor_esymm]
  exact (Fintype.prod_sigma fun i : Vars d => 1 + PowerSeries.monomial 1 (X i)).symm

end Series

section Blocks

variable {m : ℕ} (d : Fin m → ℕ)

abbrev Retained := MvPolynomial (Vars d) ℚ

def fiberEquiv (b : Fin m) : Fin (d b) ≃ {i : Vars d // i.1 = b} where
  toFun j := ⟨⟨b, j⟩, rfl⟩
  invFun := fun ⟨⟨_, j⟩, h⟩ => h ▸ j
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, j⟩, rfl⟩; rfl

def splitBlock (b : Fin m) : Fin (d b) ⊕ {i : Vars d // i.1 ≠ b} ≃ Vars d :=
  ((fiberEquiv d b).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (fun i : Vars d => i.1 = b))

@[simp] lemma splitBlock_inl (b : Fin m) (j : Fin (d b)) :
    splitBlock d b (.inl j) = ⟨b, j⟩ := rfl

@[simp] lemma splitBlock_inr (b : Fin m) (i : {i : Vars d // i.1 ≠ b}) :
    splitBlock d b (.inr i) = i.val := rfl

@[simp] lemma splitBlock_symm_in (b : Fin m) (j : Fin (d b)) :
    (splitBlock d b).symm ⟨b, j⟩ = .inl j :=
  (splitBlock d b).symm_apply_eq.mpr (splitBlock_inl d b j).symm

@[simp] lemma splitBlock_symm_out (b : Fin m) (i : {i : Vars d // i.1 ≠ b}) :
    (splitBlock d b).symm i.val = .inr i :=
  (splitBlock d b).symm_apply_eq.mpr (splitBlock_inr d b i).symm

def blockPerm (b : Fin m) (e : Equiv.Perm (Fin (d b))) : Equiv.Perm (Vars d) :=
  (splitBlock d b).permCongr (e.sumCongr (Equiv.refl _))

@[simp] lemma blockPerm_in {b : Fin m} (e : Equiv.Perm (Fin (d b))) (j : Fin (d b)) :
    blockPerm d b e ⟨b, j⟩ = ⟨b, e j⟩ := by
  rw [← splitBlock_inl d b j]
  simp [blockPerm]

lemma blockPerm_fst {b : Fin m} (e : Equiv.Perm (Fin (d b))) (i : Vars d) :
    (blockPerm d b e i).1 = i.1 := by
  obtain ⟨i, rfl⟩ := (splitBlock d b).surjective i
  cases i <;> simp [blockPerm]

lemma blockPerm_out {b : Fin m} (e : Equiv.Perm (Fin (d b))) {i : Vars d} (hi : i.1 ≠ b) :
    blockPerm d b e i = i := by
  have h : (splitBlock d b).symm i = .inr ⟨i, hi⟩ := splitBlock_symm_out d b ⟨i, hi⟩
  rw [blockPerm, Equiv.permCongr_apply, h]
  rfl

lemma rename_elem_fixed (e : Equiv.Perm (Vars d)) (he : ∀ i, (e i).1 = i.1) (i : Vars d) :
    rename (R := ℚ) e (elem d i) = elem d i := by
  obtain ⟨b, j⟩ := i
  let e' : Equiv.Perm {i : Vars d // i.1 = b} :=
    e.subtypeEquiv (fun i => by rw [he i])
  let π : Equiv.Perm (Fin (d b)) := (fiberEquiv d b).symm.permCongr e'
  have hπ (u : Fin (d b)) : e ⟨b, u⟩ = ⟨b, π u⟩ := by
    exact (congrArg Subtype.val ((fiberEquiv d b).apply_symm_apply (e' (fiberEquiv d b u)))).symm
  have hc : (e : Vars d → Vars d) ∘ (fun u : Fin (d b) => (⟨b, u⟩ : Vars d)) =
      (fun u : Fin (d b) => (⟨b, u⟩ : Vars d)) ∘ (π : Fin (d b) → Fin (d b)) :=
    funext hπ
  simp only [elem]
  rw [rename_rename, hc, ← rename_rename, esymm_isSymmetric _ _ _ π]

def substituteBlocks (s : Finset (Fin m)) : Retained d →ₐ[ℚ] Retained d :=
  aeval fun i : Vars d => if i.1 ∈ s then elem d i else X i

@[simp] lemma substituteBlocks_X (s : Finset (Fin m)) (i : Vars d) :
    substituteBlocks d s (X i) = if i.1 ∈ s then elem d i else X i := aeval_X _ _

lemma substituteBlocks_elem_out (s : Finset (Fin m)) (i : Vars d) (hi : i.1 ∉ s) :
    substituteBlocks d s (elem d i) = elem d i := by
  unfold substituteBlocks
  rw [show elem d i = rename
    (fun j : Fin (d i.1) => (⟨i.1, j⟩ : Vars d))
    (esymm (Fin (d i.1)) ℚ (i.2.val + 1)) from rfl, aeval_rename]
  have hf : (fun u : Vars d => if u.1 ∈ s then elem d u else X u) ∘
      (fun j : Fin (d i.1) => (⟨i.1, j⟩ : Vars d)) =
      X ∘ (fun j : Fin (d i.1) => (⟨i.1, j⟩ : Vars d)) := by
    funext j
    simp [hi]
  rw [hf, ← rename_eq_aeval]

lemma substituteBlocks_insert {s : Finset (Fin m)} {b : Fin m} (hb : b ∉ s) :
    substituteBlocks d (insert b s) = (substituteBlocks d {b}).comp (substituteBlocks d s) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, substituteBlocks_X, Finset.mem_insert]
  by_cases hi : i.1 ∈ s
  · have hib : i.1 ≠ b := fun eq => hb (eq ▸ hi)
    simp [hi, substituteBlocks_elem_out d {b} i (by simpa using hib)]
  · simp [hi, substituteBlocks_X]

lemma commute_substituteBlock {a b : Fin m} (hab : a ≠ b)
    (e : Equiv.Perm (Fin (d a))) :
    (rename (R := ℚ) (blockPerm d a e)).comp (substituteBlocks d {b}) =
      (substituteBlocks d {b}).comp (rename (blockPerm d a e)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, rename_X, substituteBlocks_X, Finset.mem_singleton,
    blockPerm_fst]
  by_cases hi : i.1 = b
  · simp only [hi, if_true, rename_elem_fixed d _ (blockPerm_fst d e),
      blockPerm_out d e (hi.trans_ne hab.symm)]
  · simp [hi]

/-- Regard the variables outside the chosen block as coefficients. -/
def splitPolynomial (b : Fin m) :
    Retained d ≃ₐ[ℚ] MvPolynomial (Fin (d b)) (MvPolynomial {i : Vars d // i.1 ≠ b} ℚ) :=
  (renameEquiv ℚ (splitBlock d b).symm).trans (sumAlgEquiv _ _ _)

@[simp] lemma splitPolynomial_X_in (b : Fin m) (j : Fin (d b)) :
    splitPolynomial d b (X ⟨b, j⟩) = X j := by
  rw [← splitBlock_inl d b j]
  simp [splitPolynomial]

@[simp] lemma splitPolynomial_X_out (b : Fin m) (i : {i : Vars d // i.1 ≠ b}) :
    splitPolynomial d b (X i.val) = C (X i) := by
  rw [← splitBlock_inr d b i]
  simp [splitPolynomial]

lemma splitPolynomial_elem (b : Fin m) (j : Fin (d b)) :
    splitPolynomial d b (elem d ⟨b, j⟩) = esymm (Fin (d b))
      (MvPolynomial {i : Vars d // i.1 ≠ b} ℚ) (j.val + 1) := by
  let A := MvPolynomial {i : Vars d // i.1 ≠ b} ℚ
  let h : MvPolynomial (Fin (d b)) ℚ →ₐ[ℚ] MvPolynomial (Fin (d b)) A :=
    (splitPolynomial d b).toAlgHom.comp (rename (fun u : Fin (d b) => (⟨b, u⟩ : Vars d)))
  have hh : h = MvPolynomial.mapAlgHom (Algebra.ofId ℚ A) := by
    apply MvPolynomial.algHom_ext
    intro u
    simp [h]
  change h (esymm (Fin (d b)) ℚ (j.val + 1)) = _
  rw [hh]
  exact map_esymm _ _ _ _

lemma splitPolynomial_rename (b : Fin m) (e : Equiv.Perm (Fin (d b))) (p : Retained d) :
    splitPolynomial d b (rename (blockPerm d b e) p) = rename e (splitPolynomial d b p) := by
  let A := MvPolynomial {i : Vars d // i.1 ≠ b} ℚ
  have hc : (splitPolynomial d b).toAlgHom.comp (rename (blockPerm d b e)) =
      ((rename (R := A) e).restrictScalars ℚ).comp (splitPolynomial d b).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨i, rfl⟩ := (splitBlock d b).surjective i
    cases i with
    | inl j =>
      simp [AlgHom.comp_apply]
    | inr i =>
      simp [AlgHom.comp_apply, blockPerm_out d e i.property]
  exact DFunLike.congr_fun hc p

lemma splitPolynomial_substitute (b : Fin m) (p : Retained d) :
    splitPolynomial d b (substituteBlocks d {b} p) =
      (esymmAlgHom (Fin (d b)) (MvPolynomial {i : Vars d // i.1 ≠ b} ℚ) (d b)
        (splitPolynomial d b p)).val := by
  let A := MvPolynomial {i : Vars d // i.1 ≠ b} ℚ
  let h := (Subalgebra.val _).comp (esymmAlgHom (Fin (d b)) A (d b))
  have hc : (splitPolynomial d b).toAlgHom.comp (substituteBlocks d {b}) =
      (h.restrictScalars ℚ).comp (splitPolynomial d b).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨i, rfl⟩ := (splitBlock d b).surjective i
    cases i with
    | inl j =>
      simp [AlgHom.comp_apply, splitPolynomial_elem, h, esymmAlgHom_apply, A]
    | inr i =>
      simp [AlgHom.comp_apply, i.property, h]
  exact DFunLike.congr_fun hc p

lemma substituteBlock_injective (b : Fin m) : Function.Injective (substituteBlocks d {b}) := by
  intro p q hpq
  apply (splitPolynomial d b).injective
  apply esymmAlgHom_fin_injective _ le_rfl
  apply Subtype.ext
  simpa only [splitPolynomial_substitute] using congrArg (splitPolynomial d b) hpq

lemma exists_substituteBlock (b : Fin m) (p : Retained d)
    (hp : ∀ e : Equiv.Perm (Fin (d b)), rename (blockPerm d b e) p = p) :
    ∃ q, substituteBlocks d {b} q = p := by
  have hs : (splitPolynomial d b p).IsSymmetric := fun e => by rw [← splitPolynomial_rename, hp e]
  obtain ⟨q, hq⟩ := (esymmAlgHom_fin_bijective _ (d b)).2 ⟨splitPolynomial d b p, hs⟩
  refine ⟨(splitPolynomial d b).symm q, (splitPolynomial d b).injective ?_⟩
  rw [splitPolynomial_substitute, AlgEquiv.apply_symm_apply, hq]

lemma substituteBlocks_injective (s : Finset (Fin m)) :
    Function.Injective (substituteBlocks d s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hc : substituteBlocks d ∅ = AlgHom.id ℚ (Retained d) := by
      apply MvPolynomial.algHom_ext
      simp
    rw [hc]
    exact Function.injective_id
  | insert b s hb ih =>
    rw [substituteBlocks_insert d hb]
    exact (substituteBlock_injective d b).comp ih

/-- Use injectivity in one block to preserve invariance in the others when taking a preimage. -/
lemma exists_substituteBlocks (s : Finset (Fin m)) (p : Retained d)
    (hp : ∀ b ∈ s, ∀ e : Equiv.Perm (Fin (d b)), rename (blockPerm d b e) p = p) :
    ∃ q, substituteBlocks d s q = p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨p, ?_⟩
    have hc : substituteBlocks d ∅ = AlgHom.id ℚ (Retained d) := by
      apply MvPolynomial.algHom_ext
      simp
    rw [hc]
    rfl
  | insert b s hb ih =>
    obtain ⟨q, hq⟩ := exists_substituteBlock d b p (hp b (Finset.mem_insert_self _ _))
    have hq' (a : Fin m) (ha : a ∈ s) (e : Equiv.Perm (Fin (d a))) :
        rename (blockPerm d a e) q = q := by
      have hab : a ≠ b := fun eq => hb (eq ▸ ha)
      apply substituteBlock_injective d b
      have hc := DFunLike.congr_fun (commute_substituteBlock d hab e) q
      change rename (blockPerm d a e) (substituteBlocks d {b} q) =
        substituteBlocks d {b} (rename (blockPerm d a e) q) at hc
      rw [← hc, hq, hp a (Finset.mem_insert_of_mem ha) e]
    obtain ⟨t, ht⟩ := ih q hq'
    exact ⟨t, by rw [substituteBlocks_insert d hb, AlgHom.comp_apply, ht, hq]⟩

lemma blockSymmetric_invariant (p : Retained d) :
    p ∈ blockSymmetric d ↔
      ∀ e : Equiv.Perm (Vars d), (∀ i, (e i).1 = i.1) → rename e p = p := by
  have h := MvPolynomial.aeval_range (R := ℚ) (elem d)
  change p ∈ Algebra.adjoin ℚ (Set.range (elem d)) ↔ _
  rw [← h, AlgHom.mem_range]
  constructor
  · rintro ⟨q, rfl⟩ e he
    have hc : (rename (R := ℚ) e).comp (aeval (elem d)) = aeval (elem d) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [AlgHom.comp_apply, rename_elem_fixed d e he]
    exact DFunLike.congr_fun hc q
  · intro hp
    obtain ⟨q, hq⟩ := exists_substituteBlocks d Finset.univ p
      fun b _ e => hp _ (blockPerm_fst d e)
    exact ⟨q, by simpa [substituteBlocks] using hq⟩

def blockGenerator (i : Vars d) : blockSymmetric d :=
  ⟨elem d i, Algebra.subset_adjoin (Set.mem_range_self i)⟩

def blockEquiv : Retained d ≃ₐ[ℚ] blockSymmetric d := by
  let f : Retained d →ₐ[ℚ] blockSymmetric d := aeval (blockGenerator d)
  have hf : (blockSymmetric d).val.comp f = aeval (elem d) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, blockGenerator]
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · have hi := substituteBlocks_injective d Finset.univ
    have he : substituteBlocks d Finset.univ = (blockSymmetric d).val.comp f := by
      rw [hf]
      simp [substituteBlocks]
    rw [he] at hi
    intro p q hpq
    exact hi (congrArg (blockSymmetric d).val hpq)
  · intro p
    have hp := p.property
    change p.val ∈ Algebra.adjoin ℚ (Set.range (elem d)) at hp
    rw [← MvPolynomial.aeval_range, ← hf, AlgHom.mem_range] at hp
    obtain ⟨q, hq⟩ := hp
    exact ⟨q, Subtype.ext hq⟩

@[simp] lemma blockEquiv_X (i : Vars d) :
    blockEquiv d (X i) = blockGenerator d i := aeval_X _ _

end Blocks

section Elimination

variable {m : ℕ} (d : Fin m → ℕ)

def completeHomogeneous (j : ℕ) : blockSymmetric d :=
  ⟨hsymm (Vars d) ℚ j, (blockSymmetric_invariant d _).mpr fun e _ =>
    hsymm_isSymmetric (Vars d) ℚ j e⟩

def signedComplete : PowerSeries (blockSymmetric d) :=
  PowerSeries.mk fun j => (-1) ^ j * completeHomogeneous d j

/-- The signed complete homogeneous series inverts the product of the retained factors. -/
lemma retained_mul_signedComplete :
    (↑(retainedProduct d (blockGenerator d)) : PowerSeries (blockSymmetric d)) *
      signedComplete d = 1 := by
  classical
  let f := (blockSymmetric d).val.toRingHom
  apply PowerSeries.map_injective f Subtype.val_injective
  rw [map_mul, map_one]
  have h₁ : PowerSeries.map f (retainedProduct d (blockGenerator d)) =
      ∏ i : Vars d, (1 + PowerSeries.monomial 1 (X i)) := by
    rw [← Polynomial.polynomial_map_coe, map_retainedProduct]
    exact retainedProduct_esymm d
  have h₂ : PowerSeries.map f (signedComplete d) = ∏ i : Vars d, geometricSeries (X i) := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map, coeff_prod_geometricSeries, signedComplete, PowerSeries.coeff_mk]
    simp only [map_mul, map_pow, map_neg, map_one]
    rfl
  rw [h₁, h₂, ← Finset.prod_mul_distrib]
  simp only [linear_mul_geom, Finset.prod_const_one]

lemma signedComplete_coeff_zero : PowerSeries.coeff 0 (signedComplete d) = 1 := by
  apply Subtype.ext
  simp [signedComplete, completeHomogeneous]

lemma equations_in_A (r : ℕ) :
    Polynomial.map (Ideal.Quotient.mk (relationsA d r))
      (retainedProduct d (fun i => (X (.inl i) : Full d r)) *
        factor (fun i : Fin r => X (.inr i))) = 1 := by
  ext k
  rw [Polynomial.coeff_map]
  cases k with
  | zero =>
    rw [Polynomial.coeff_one, if_pos rfl]
    change Ideal.Quotient.mk (relationsA d r) (Polynomial.constantCoeff (_ * _)) = 1
    rw [map_mul]
    change Ideal.Quotient.mk (relationsA d r)
      ((retainedProduct d (fun i => (X (.inl i) : Full d r))).coeff 0 *
        (factor fun i : Fin r => (X (.inr i) : Full d r)).coeff 0) = 1
    rw [retainedProduct_coeff_zero, factor_coeff_zero, mul_one, map_one]
  | succ k =>
    rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero k)]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_range_self k)

set_option maxHeartbeats 3000000 in
lemma eliminateLast (r : ℕ) :
    let J : Ideal (blockSymmetric d) :=
      Ideal.span (Set.range fun j : ℕ => completeHomogeneous d (r + j + 1))
    ∃ f : (Full d r ⧸ relationsA d r) ≃ₐ[ℚ] (blockSymmetric d ⧸ J),
      (∀ i : Vars d, f (Ideal.Quotient.mk _ (X (.inl i))) =
        Ideal.Quotient.mk J (blockGenerator d i)) ∧
      (∀ i : Fin r, f (Ideal.Quotient.mk _ (X (.inr i))) =
        Ideal.Quotient.mk J ((-1) ^ (i.val + 1) * completeHomogeneous d (i.val + 1))) := by
  classical
  let I := relationsA d r
  let J : Ideal (blockSymmetric d) :=
    Ideal.span (Set.range fun j : ℕ => completeHomogeneous d (r + j + 1))
  change ∃ f : (Full d r ⧸ I) ≃ₐ[ℚ] (blockSymmetric d ⧸ J), _
  let A := Full d r ⧸ I
  let B := blockSymmetric d ⧸ J
  let mkA : Full d r →ₐ[ℚ] A := Ideal.Quotient.mkₐ ℚ I
  let mkB : blockSymmetric d →ₐ[ℚ] B := Ideal.Quotient.mkₐ ℚ J
  let c : Vars d → Full d r := fun i => X (.inl i)
  let b : Fin r → Full d r := fun i => X (.inr i)
  let a : blockSymmetric d →ₐ[ℚ] A :=
    (aeval (mkA ∘ c)).comp (blockEquiv d).symm.toAlgHom
  have ha (i : Vars d) : a (blockGenerator d i) = mkA (c i) := by
    change aeval (mkA ∘ c) ((blockEquiv d).symm (blockGenerator d i)) = mkA (c i)
    rw [← blockEquiv_X, AlgEquiv.symm_apply_apply, aeval_X]
    rfl
  let F := retainedProduct d (blockGenerator d)
  let G := signedComplete d
  have hFG : (F : PowerSeries (blockSymmetric d)) * G = 1 :=
    retained_mul_signedComplete d

  -- In (A), invert the retained product to identify the final factor.
  have hAprod : Polynomial.map mkA.toRingHom (retainedProduct d c * factor b) = 1 :=
    equations_in_A d r
  have hAret : Polynomial.map a.toRingHom F = Polynomial.map mkA.toRingHom (retainedProduct d c) := by
    simp only [F, map_retainedProduct]
    exact congrArg (retainedProduct d) (funext ha)
  have hAseries : PowerSeries.map a.toRingHom F *
      (↑(factor (mkA ∘ b)) : PowerSeries A) = 1 := by
    have hAb : Polynomial.map mkA.toRingHom (factor b) = factor (mkA ∘ b) :=
      map_factor mkA.toRingHom b
    rw [← Polynomial.polynomial_map_coe, hAret,
      ← hAb, ← Polynomial.coe_mul, ← Polynomial.map_mul,
      hAprod, Polynomial.coe_one]
  have hAG : PowerSeries.map a.toRingHom G = (↑(factor (mkA ∘ b)) : PowerSeries A) := by
    have hAinv : PowerSeries.map a.toRingHom F * PowerSeries.map a.toRingHom G = 1 := by
      rw [← map_mul, hFG, map_one]
    calc
      PowerSeries.map a.toRingHom G =
          (PowerSeries.map a.toRingHom F * ↑(factor (mkA ∘ b))) *
            PowerSeries.map a.toRingHom G := by rw [hAseries, one_mul]
      _ = (PowerSeries.map a.toRingHom F * PowerSeries.map a.toRingHom G) *
            ↑(factor (mkA ∘ b)) := mul_right_comm _ _ _
      _ = ↑(factor (mkA ∘ b)) := by rw [hAinv, one_mul]
  have hAcoeff (j : ℕ) :
      a ((-1) ^ j * completeHomogeneous d j) = (factor (mkA ∘ b)).coeff j := by
    simpa only [PowerSeries.coeff_map, G, signedComplete, PowerSeries.coeff_mk,
      Polynomial.coeff_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
      congrArg (PowerSeries.coeff j) hAG
  have hAindex (i : Fin r) :
      a ((-1) ^ (i.val + 1) * completeHomogeneous d (i.val + 1)) = mkA (b i) :=
    (hAcoeff _).trans (factor_coeff_index _ i)
  have hAJ : ∀ x ∈ J, a x = 0 := by
    have hh : J ≤ RingHom.ker a.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hk := (hAcoeff (r + j + 1)).trans (factor_coeff_large _ (by omega))
      rw [map_mul, map_pow, map_neg, map_one] at hk
      change a (completeHomogeneous d (r + j + 1)) = 0
      have hunit : IsUnit (-1 : A) := @isUnit_neg_one A inferInstance inferInstance
      apply (hunit.pow (r + j + 1)).mul_left_cancel
      rwa [mul_zero]
    exact fun x hx => hh hx
  let g : B →ₐ[ℚ] A := Ideal.Quotient.liftₐ J a hAJ

  -- In (B), the tail relations truncate the inverse to the required width.
  let v : Fin r → blockSymmetric d := fun i =>
    (-1) ^ (i.val + 1) * completeHomogeneous d (i.val + 1)
  let bMap : Full d r →ₐ[ℚ] B :=
    aeval (Sum.elim (mkB ∘ blockGenerator d) (mkB ∘ v))
  have hBc (i : Vars d) : bMap (c i) = mkB (blockGenerator d i) := by simp [bMap, c]
  have hBb (i : Fin r) : bMap (b i) = mkB (v i) := by simp [bMap, b]
  have hBG : PowerSeries.map mkB.toRingHom G = (↑(factor (mkB ∘ v)) : PowerSeries B) := by
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe]
    change mkB (PowerSeries.coeff j (signedComplete d)) = _
    cases j with
    | zero => rw [signedComplete_coeff_zero, factor_coeff_zero, map_one]
    | succ j =>
      rw [signedComplete, PowerSeries.coeff_mk]
      by_cases h : j < r
      · exact (factor_coeff_index (mkB ∘ v) ⟨j, h⟩).symm
      · rw [factor_coeff_large _ (by omega)]
        change mkB ((-1) ^ (j + 1) * completeHomogeneous d (j + 1)) = 0
        have he : j + 1 = r + (j - r) + 1 := by omega
        have hz : mkB (completeHomogeneous d (j + 1)) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [he]
          exact Ideal.subset_span (Set.mem_range_self (j - r))
        rw [map_mul, hz, mul_zero]
  let β : Full d r →+* B := bMap.toRingHom
  have hBret : Polynomial.map β (retainedProduct d c) = Polynomial.map mkB.toRingHom F := by
    have hret : Polynomial.map β (retainedProduct d c) =
        retainedProduct d (mkB ∘ blockGenerator d) :=
      map_retainedProduct_congr (R := Full d r) (T := B) d β c _ hBc
    have hm : Polynomial.map mkB.toRingHom F = retainedProduct d (mkB ∘ blockGenerator d) :=
      map_retainedProduct (R := blockSymmetric d) (T := B) d mkB.toRingHom (blockGenerator d)
    exact hret.trans hm.symm
  have hBlast : Polynomial.map β (factor b) = factor (mkB ∘ v) :=
    map_factor_congr (R := Full d r) (T := B) β b _ hBb
  have hBprod : Polynomial.map β (retainedProduct d c * factor b) = 1 := by
    have hc : (↑(Polynomial.map mkB.toRingHom F) : PowerSeries B) =
        PowerSeries.map mkB.toRingHom F :=
      @Polynomial.polynomial_map_coe (blockSymmetric d) B _ _ mkB.toRingHom F
    have hm : PowerSeries.map mkB.toRingHom F * PowerSeries.map mkB.toRingHom G = 1 := by
      rw [← map_mul, hFG, map_one]
    apply Polynomial.coe_injective B
    rw [Polynomial.map_mul, hBret, hBlast, Polynomial.coe_mul, hc, ← hBG, hm,
      Polynomial.coe_one]
  have hBI : ∀ x ∈ I, bMap x = 0 := by
    have hh : I ≤ RingHom.ker bMap.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have he := congrArg (fun p : Polynomial B => p.coeff (j + 1)) hBprod
      rw [Polynomial.coeff_map, Polynomial.coeff_one, if_neg (Nat.succ_ne_zero j)] at he
      exact he
    exact fun x hx => hh hx
  let f : A →ₐ[ℚ] B := Ideal.Quotient.liftₐ I bMap hBI

  have hf : f.comp mkA = bMap := Ideal.Quotient.liftₐ_comp I bMap hBI
  have hg : g.comp mkB = a := Ideal.Quotient.liftₐ_comp J a hAJ
  have hAcomp : g.comp f = AlgHom.id ℚ A := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i =>
      change g (f (mkA (c i))) = mkA (c i)
      rw [show f (mkA (c i)) = bMap (c i) from DFunLike.congr_fun hf _, hBc,
        show g (mkB (blockGenerator d i)) = a (blockGenerator d i) from DFunLike.congr_fun hg _, ha]
    | inr i =>
      change g (f (mkA (b i))) = mkA (b i)
      rw [show f (mkA (b i)) = bMap (b i) from DFunLike.congr_fun hf _, hBb,
        show g (mkB (v i)) = a (v i) from DFunLike.congr_fun hg _]
      exact hAindex i
  have hBcomp : f.comp g = AlgHom.id ℚ B := by
    apply Ideal.Quotient.algHom_ext
    have he : ((f.comp g).comp mkB).comp (blockEquiv d).toAlgHom =
        ((AlgHom.id ℚ B).comp mkB).comp (blockEquiv d).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, blockEquiv_X, AlgHom.id_apply]
      rw [show g (mkB (blockGenerator d i)) = a (blockGenerator d i) from DFunLike.congr_fun hg _,
        ha, show f (mkA (c i)) = bMap (c i) from DFunLike.congr_fun hf _, hBc]
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := (blockEquiv d).surjective x
    exact DFunLike.congr_fun he p
  refine ⟨AlgEquiv.ofAlgHom f g hBcomp hAcomp, ?_, ?_⟩
  · intro i
    exact (DFunLike.congr_fun hf (c i)).trans (hBc i)
  · intro i
    exact (DFunLike.congr_fun hf (b i)).trans (hBb i)

end Elimination

end
end OMA.S_mo_273661

open OMA.S_mo_273661

theorem OMA.solution : type_of% @OMA.S_mo_273661.main := by
  intro m r d
  exact ⟨blockSymmetric_invariant d, completeHomogeneous d, fun _ => rfl, eliminateLast d r⟩
