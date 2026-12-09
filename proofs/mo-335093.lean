import OMAStatements.S_mo_335093

namespace OMA.S_mo_335093

open scoped BigOperators
open MonoidAlgebra

variable {K X : Type*} [CommRing K]

private abbrev FreeRing (K X : Type*) [CommRing K] :=
  MonoidAlgebra K (FreeGroup X)

private noncomputable def augFree : FreeRing K X →ₐ[K] K :=
  MonoidAlgebra.lift K K (FreeGroup X) 1

private noncomputable def freeLetter (x : X) : FreeRing K X :=
  MonoidAlgebra.of K _ (FreeGroup.of x)

private noncomputable def signedLetter (x : X × Bool) : FreeRing K X :=
  MonoidAlgebra.of K _ (FreeGroup.mk [x])

-- Bundle the Fox derivatives to express the fundamental identity as a finite sum.
private noncomputable def allFoxWord : List (X × Bool) → X →₀ FreeRing K X
  | [] => 0
  | a :: rest =>
      Finsupp.single a.1 (if a.2 then 1 else -signedLetter a) +
        (allFoxWord rest).mapRange (signedLetter a * ·) (mul_zero _)

private noncomputable def allFox (f : FreeRing K X) : X →₀ FreeRing K X := by
  classical
  exact f.coeff.sum fun g c ↦ c • allFoxWord g.toWord

private theorem allFoxWord_apply (x : X) (L : List (X × Bool)) :
    (allFoxWord (K := K) L) x = foxWord K x L := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [allFoxWord, Finsupp.add_apply, Finsupp.mapRange_apply, ih, foxWord,
      signedLetter]
    by_cases h : a.1 = x <;> simp [h]

private theorem allFox_apply (x : X) (f : FreeRing K X) :
    allFox f x = foxDeriv K x f := by
  classical
  simp [allFox, foxDeriv, Finsupp.sum, Finset.sum_apply, allFoxWord_apply]

private noncomputable def delta (x : X) : FreeRing K X := freeLetter x - 1

private noncomputable def sumDelta (f : X →₀ FreeRing K X) : FreeRing K X :=
  f.sum fun x D ↦ D * delta x

private theorem sumDelta_add (f g : X →₀ FreeRing K X) :
    sumDelta (f + g) = sumDelta f + sumDelta g := by
  classical
  apply Finsupp.sum_add_index
  · simp
  · intro x _ a b
    exact add_mul a b (delta x)

private theorem sumDelta_left (a : FreeRing K X) (f : X →₀ FreeRing K X) :
    sumDelta (f.mapRange (a * ·) (mul_zero _)) = a * sumDelta f := by
  classical
  unfold sumDelta
  rw [Finsupp.sum_mapRange_index]
  · simp only [mul_assoc, Finsupp.sum, Finset.mul_sum]
  · simp

private theorem signed_delta (a : X × Bool) :
    (if a.2 then (1 : FreeRing K X) else -signedLetter a) * delta a.1 =
      signedLetter a - 1 := by
  rcases a with ⟨x, b⟩
  cases b
  · have hs : signedLetter (K := K) (x, false) * freeLetter x = 1 := by
      rw [signedLetter, freeLetter, ← map_mul]
      have h : FreeGroup.mk [(x, false)] * FreeGroup.of x = 1 := by
        change FreeGroup.mk [(x, false), (x, true)] = FreeGroup.mk []
        exact Quot.sound (FreeGroup.Red.Step.cons_not (b := false))
      rw [h, map_one]
    rw [delta]
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, mul_sub, hs, mul_one]
    abel
  · simp [signedLetter, delta, freeLetter, FreeGroup.of]

private theorem wordFund (L : List (X × Bool)) :
    sumDelta (allFoxWord (K := K) L) =
      MonoidAlgebra.of K _ (FreeGroup.mk L) - 1 := by
  classical
  induction L with
  | nil => simp [allFoxWord, sumDelta, ← FreeGroup.one_eq_mk, ← MonoidAlgebra.one_def]
  | cons a L ih =>
    rw [allFoxWord, sumDelta_add, sumDelta_left, ih]
    have hs : sumDelta (K := K) (Finsupp.single a.1 (if a.2 then 1 else -signedLetter a)) =
        (if a.2 then 1 else -signedLetter a) * delta a.1 := by
      exact Finsupp.sum_single_index (by simp)
    rw [hs, signed_delta]
    change signedLetter a - 1 + signedLetter a * (MonoidAlgebra.of K _ (FreeGroup.mk L) - 1) =
      MonoidAlgebra.of K _ (FreeGroup.mk [a] * FreeGroup.mk L) - 1
    rw [map_mul, ← signedLetter, mul_sub, mul_one]
    abel

private theorem foxFund (f : FreeRing K X) :
    f = algebraMap K _ (augFree f) + sumDelta (allFox f) := by
  classical
  have hsum (s : Finset (FreeGroup X)) :
      sumDelta (∑ g ∈ s, f.coeff g • allFoxWord (K := K) g.toWord) =
        ∑ g ∈ s, f.coeff g • sumDelta (allFoxWord (K := K) g.toWord) := by
    induction s using Finset.induction_on with
    | empty => simp [sumDelta]
    | insert g s hg ih =>
      simp only [Finset.sum_insert hg, sumDelta_add, ih]
      congr 1
      unfold sumDelta
      rw [Finsupp.sum_smul_index']
      · simp [Finsupp.sum, Finset.smul_sum]
      · simp
  rw [allFox, Finsupp.sum, hsum]
  simp only [wordFund, FreeGroup.mk_toWord, smul_sub, Finset.sum_sub_distrib]
  have hf : ∑ g ∈ f.coeff.support, f.coeff g • MonoidAlgebra.of K _ g = f := by
    simpa only [MonoidAlgebra.of_apply, smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
      MonoidAlgebra.sum_coeff_single f
  rw [hf]
  have ha : algebraMap K (FreeRing K X) (augFree f) =
      ∑ g ∈ f.coeff.support, f.coeff g • 1 := by
    simp [augFree, MonoidAlgebra.lift_apply', Finsupp.sum, Algebra.smul_def]
  rw [ha]
  abel


-- Deform each generator to a formal series with constant term one.
section Deformation

variable {A : Type*} [Ring A] [Algebra K A]

private noncomputable def deformationUnit (b : A) : (PowerSeries A)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (show
    IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.monomial 1 b)) from by
      rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_monomial]
      simpa using (isUnit_one : IsUnit (1 : A)))).unit

private theorem deformationUnit_val (b : A) :
    (deformationUnit b : PowerSeries A) = 1 + PowerSeries.monomial 1 b := by
  exact IsUnit.unit_spec _

private theorem deformationUnit_comm {b c : A} (h : Commute b c) :
    Commute (deformationUnit b) (deformationUnit c) := by
  apply Units.ext
  change (↑(deformationUnit b) : PowerSeries A) * ↑(deformationUnit c) =
    ↑(deformationUnit c) * ↑(deformationUnit b)
  rw [deformationUnit_val, deformationUnit_val]
  have hm : Commute (PowerSeries.monomial 1 b) (PowerSeries.monomial 1 c) := by
    simp only [PowerSeries.monomial_eq_C_mul_X_pow, pow_one]
    exact ((h.map PowerSeries.C).mul_right (PowerSeries.commute_X _)).mul_left
      ((PowerSeries.commute_X _).symm.mul_right (Commute.refl _))
  simp only [add_mul, mul_add, one_mul, mul_one, hm.eq]
  abel

private noncomputable def deformFree (a : X → A) :
    FreeRing K X →ₐ[K] PowerSeries A :=
  MonoidAlgebra.lift K _ _
    ((Units.coeHom (PowerSeries A)).comp (FreeGroup.lift (deformationUnit ∘ a)))

private noncomputable def deformGroup (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) :
    MonoidAlgebra K (GroupOf r) →ₐ[K] PowerSeries A :=
  MonoidAlgebra.lift K _ _
    ((Units.coeHom (PowerSeries A)).comp (PresentedGroup.toGroup (f := deformationUnit ∘ a) (by
      rintro _ ⟨x, y, hxy, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Function.comp_apply]
      rw [(deformationUnit_comm (ha x y hxy)).eq, mul_inv_cancel])))

private theorem deformFree_on_letter (a : X → A) (x : X) :
    deformFree (K := K) a (freeLetter x) = 1 + PowerSeries.monomial 1 (a x) := by
  simp [deformFree, freeLetter, deformationUnit_val]

private theorem deformFree_on_delta (a : X → A) (x : X) :
    deformFree (K := K) a (delta x) = PowerSeries.monomial 1 (a x) := by
  rw [delta, map_sub, map_one, deformFree_on_letter]
  abel

private theorem deformGroup_on_gen (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) (x : X) :
    deformGroup (K := K) r a ha (MonoidAlgebra.of K _ (PresentedGroup.of x)) =
      1 + PowerSeries.monomial 1 (a x) := by
  simp [deformGroup, deformationUnit_val]

private theorem deformGroup_forward (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) (f : FreeRing K X) :
    deformGroup r a ha (forward K r f) = deformFree a f := by
  change ((deformGroup r a ha).comp (forward K r)) f = deformFree a f
  congr 1
  apply MonoidAlgebra.algHom_ext
  · intro g
    have H : (deformGroup r a ha).toMonoidHom.comp
        ((forward K r).toMonoidHom.comp (MonoidAlgebra.of K (FreeGroup X))) =
        (deformFree (K := K) a).toMonoidHom.comp (MonoidAlgebra.of K (FreeGroup X)) := by
      apply FreeGroup.ext_hom
      intro x
      change deformGroup r a ha (forward K r (freeLetter x)) =
        deformFree (K := K) a (freeLetter x)
      have hf : forward K r (freeLetter x) =
          MonoidAlgebra.of K _ (PresentedGroup.of x) := by
        rw [forward, freeLetter, MonoidAlgebra.lift_of]
        rfl
      rw [hf, deformGroup_on_gen, deformFree_on_letter]
    exact DFunLike.congr_fun H g
  · ext

private theorem coeff_mul_monomial_one (p : PowerSeries A) (a : A) (n : ℕ) :
    PowerSeries.coeff (n + 1) (p * PowerSeries.monomial 1 a) =
      PowerSeries.coeff n p * a := by
  rw [PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc, PowerSeries.coeff_mul_X_pow,
    PowerSeries.coeff_mul_C]

end Deformation


-- The homogeneous Taylor coefficients, before collecting words into group classes.
private noncomputable def taylor : ℕ → FreeRing K X → MonoidAlgebra K (FreeMonoid X)
  | 0, f => single 1 (augFree f)
  | n + 1, f => (allFox f).sum fun x d =>
      taylor n d * MonoidAlgebra.of K _ (FreeMonoid.of x)

private theorem taylor_zero (n : ℕ) : taylor (K := K) (X := X) n 0 = 0 := by
  cases n <;> simp [taylor, allFox]

private theorem coeff_mul_last [DecidableEq X] (p : MonoidAlgebra K (FreeMonoid X))
    (w : List X) (x y : X) :
    (p * MonoidAlgebra.of K _ (FreeMonoid.of y)).coeff (FreeMonoid.ofList (w ++ [x])) =
      if x = y then p.coeff (FreeMonoid.ofList w) else 0 := by
  classical
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, MonoidAlgebra.of_apply, coeff_mul_single_eq_coeff_mul]
    · rw [mul_one]
    · intro z _
      change z.toList ++ [x] = w ++ [x] ↔ z = FreeMonoid.ofList w
      rw [List.append_cancel_right_eq, ← FreeMonoid.toList.injective.eq_iff,
        FreeMonoid.toList_ofList]
  · rw [if_neg h, MonoidAlgebra.of_apply, coeff_mul_single_of_forall_mul_ne]
    intro z he
    have hh : z.toList ++ [y] = w ++ [x] := congrArg FreeMonoid.toList he
    have hlen : z.toList.length = w.length := by
      have hl := congrArg List.length hh
      simpa using hl
    have hh' : [y] = [x] := List.append_inj_right hh hlen
    exact h (List.cons.inj hh').1.symm

private theorem coeff_taylor (n : ℕ) (f : FreeRing K X) (w : List X) :
    (taylor n f).coeff (FreeMonoid.ofList w) =
      if w.length = n then augFree (foxIter K w f) else 0 := by
  classical
  induction n generalizing f w with
  | zero =>
    cases w with
    | nil => exact Finsupp.single_eq_same
    | cons x w =>
      change (Finsupp.single (1 : FreeMonoid X) (augFree f)) (FreeMonoid.ofList (x :: w)) =
        if (x :: w).length = 0 then _ else 0
      rw [Finsupp.single_eq_of_ne (by
        intro he
        have hh : x :: w = ([] : List X) := congrArg FreeMonoid.toList he
        cases hh)]
      simp
  | succ n ih =>
    induction w using List.reverseRecOn with
    | nil =>
      simp [taylor, Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply]
    | append_singleton w x _ =>
      rw [taylor]
      simp only [Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply, coeff_mul_last]
      rw [Finset.sum_eq_single x]
      · rw [if_pos rfl, allFox_apply, ih]
        simp [foxIter, List.foldr_append]
      · intro y _ h
        simp [Ne.symm h]
      · intro hx
        have hz : allFox f x = 0 := Finsupp.notMem_support_iff.mp hx
        simp [hz, taylor_zero]


section Evaluate

variable {A : Type*} [Ring A] [Algebra K A]

private noncomputable def evalFree (a : X → A) : MonoidAlgebra K (FreeMonoid X) →ₐ[K] A :=
  MonoidAlgebra.lift K _ _ (FreeMonoid.lift a)

private theorem const_deform_free (a : X → A) (f : FreeRing K X) :
    PowerSeries.coeff 0 (deformFree a f) = algebraMap K A (augFree f) := by
  have h : (PowerSeries.constantCoeff.toMonoidHom.comp
      ((Units.coeHom (PowerSeries A)).comp (FreeGroup.lift (deformationUnit ∘ a)))) =
      (1 : FreeGroup X →* A) := by
    apply FreeGroup.ext_hom
    intro x
    change PowerSeries.constantCoeff
      ((FreeGroup.lift (deformationUnit ∘ a) (FreeGroup.of x) : (PowerSeries A)ˣ) :
        PowerSeries A) = 1
    rw [FreeGroup.lift_apply_of, Function.comp_apply, deformationUnit_val]
    rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_monomial]
    simp
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [deformFree, MonoidAlgebra.lift_apply', Finsupp.sum, map_sum,
    PowerSeries.algebraMap_apply, map_mul, PowerSeries.constantCoeff_C, augFree,
    MonoidHom.one_apply, mul_one]
  apply Finset.sum_congr rfl
  intro g _
  change algebraMap K A (f.coeff g) *
    (PowerSeries.constantCoeff.toMonoidHom.comp
      ((Units.coeHom (PowerSeries A)).comp (FreeGroup.lift (deformationUnit ∘ a)))) g =
    algebraMap K A (f.coeff g)
  rw [DFunLike.congr_fun h g, MonoidHom.one_apply, mul_one]

private theorem eval_taylor (a : X → A) (n : ℕ) (f : FreeRing K X) :
    PowerSeries.coeff n (deformFree a f) = evalFree a (taylor n f) := by
  induction n generalizing f with
  | zero =>
    rw [const_deform_free, taylor]
    simp [evalFree, MonoidAlgebra.lift_single, Algebra.smul_def]
  | succ n ih =>
    conv_lhs => rw [foxFund f]
    simp only [map_add, AlgHom.commutes, PowerSeries.algebraMap_apply, sumDelta, Finsupp.sum,
      map_sum, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add, map_mul,
      deformFree_on_delta, coeff_mul_monomial_one, ih, taylor, evalFree, MonoidAlgebra.lift_of,
      FreeMonoid.lift_eval_of]

end Evaluate

private theorem aug_forward (r : X → X → Prop) (f : FreeRing K X) :
    augmentation K r (forward K r f) = augFree f := by
  change ((augmentation K r).comp (forward K r)) f = augFree f
  congr 1
  apply MonoidAlgebra.algHom_ext
  · intro m
    change augmentation K r (forward K r (MonoidAlgebra.of K _ m)) =
      augFree (MonoidAlgebra.of K _ m)
    simp [forward, augmentation, augFree]
  · ext

private theorem positive_comm (r : X → X → Prop) {x y : X} (h : r x y) :
    Commute (letter r x) (letter r y) := by
  apply Subtype.ext
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨x, y, h, rfl⟩

private def positiveHom (r : X → X → Prop) : FreeMonoid X →* positive r :=
  FreeMonoid.lift (letter r)

private theorem positiveHom_on_list (r : X → X → Prop) (w : List X) :
    positiveHom r (FreeMonoid.ofList w) = positiveWord r w := by
  exact FreeMonoid.lift_ofList _ _

private theorem positive_surj (r : X → X → Prop) : Function.Surjective (positiveHom r) := by
  rintro ⟨g, hg⟩
  refine Submonoid.closure_induction
    (motive := fun a ha ↦ ∃ w, positiveHom r w = ⟨a, ha⟩) ?_ ?_ ?_ hg
  · rintro _ ⟨x, rfl⟩
    exact ⟨FreeMonoid.of x, FreeMonoid.lift_eval_of _ _⟩
  · exact ⟨1, map_one _⟩
  · intro a b ha hb
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by rw [map_mul, hu, hv]; rfl⟩

private theorem degree_length (r : X → X → Prop) (w : List X) :
    Multiplicative.toAdd (degree r (positiveWord r w).1) = (w.length : ℤ) := by
  induction w with
  | nil => simp [positiveWord]
  | cons x w ih =>
    change Multiplicative.toAdd (degree r ((PresentedGroup.of x : GroupOf r) *
      (positiveWord r w).1)) = ((w.length + 1 : ℕ) : ℤ)
    rw [map_mul]
    change (degree r (PresentedGroup.of x)).toAdd +
      (degree r (positiveWord r w).1).toAdd = _
    rw [ih]
    simp [degree, add_comm]


-- The top coefficient on a positive word proves that evaluation factors through its group class.
section PositiveEvaluation

variable {A : Type*} [Ring A] [Algebra K A]

private theorem deform_positiveWord (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) (w : List X) :
    deformGroup r a ha (MonoidAlgebra.of K _ (positiveWord r w).1) =
      (w.map fun x ↦ 1 + PowerSeries.monomial 1 (a x)).prod := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    change deformGroup r a ha (MonoidAlgebra.of K _
      ((PresentedGroup.of x : GroupOf r) * (positiveWord r w).1)) = _
    rw [map_mul, map_mul, deformGroup_on_gen, ih, List.map_cons, List.prod_cons]

private theorem highest_positive (a : X → A) (w : List X) :
    let p := (w.map fun x ↦ 1 + PowerSeries.monomial 1 (a x)).prod
    PowerSeries.coeff w.length p = (w.map a).prod ∧
      ∀ j, w.length < j → PowerSeries.coeff j p = 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    constructor
    · simp [PowerSeries.coeff_one]
    · intro j hj
      simpa [PowerSeries.coeff_one] using (if_neg (Nat.ne_of_gt hj) :
        (if j = 0 then (1 : A) else 0) = 0)
  | append_singleton w x ih =>
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.length_append, List.length_cons,
      List.length_nil, zero_add] at *
    constructor
    · rw [mul_add, map_add, mul_one, coeff_mul_monomial_one, ih.1,
        ih.2 _ (Nat.lt_succ_self _), zero_add]
    · intro j hj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [mul_add, map_add, mul_one, coeff_mul_monomial_one, ih.2 _ (by omega),
        ih.2 _ (by omega), zero_mul, add_zero]

private noncomputable def positiveEvalFunction (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) (u : positive r) : A :=
  PowerSeries.coeff (degree r u.1).toAdd.toNat
    (deformGroup r a ha (MonoidAlgebra.of K _ u.1))

private theorem positiveEvalFunction_word (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) (w : List X) :
    positiveEvalFunction (K := K) r a ha (positiveWord r w) = (w.map a).prod := by
  rw [positiveEvalFunction, degree_length, Int.toNat_natCast, deform_positiveWord]
  exact (highest_positive a w).1

private noncomputable def positiveEval (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) : positive r →* A where
  toFun := positiveEvalFunction (K := K) r a ha
  map_one' := by
    change positiveEvalFunction (K := K) r a ha (positiveWord r []) = _
    rw [positiveEvalFunction_word]
    rfl
  map_mul' := by
    intro u v
    obtain ⟨w, hw⟩ := positive_surj r u
    obtain ⟨z, hz⟩ := positive_surj r v
    rw [← FreeMonoid.ofList_toList w, positiveHom_on_list] at hw
    rw [← FreeMonoid.ofList_toList z, positiveHom_on_list] at hz
    rw [← hw, ← hz]
    have h : positiveWord r w.toList * positiveWord r z.toList =
        positiveWord r (w.toList ++ z.toList) := by
      simp [positiveWord, List.map_append, List.prod_append]
    rw [h, positiveEvalFunction_word, positiveEvalFunction_word, positiveEvalFunction_word,
      List.map_append, List.prod_append]

private theorem evalFree_factor (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) (p : MonoidAlgebra K (FreeMonoid X)) :
    evalFree a p =
      (MonoidAlgebra.lift K A _ (positiveEval (K := K) r a ha))
        (MonoidAlgebra.mapDomainAlgHom K K (positiveHom r) p) := by
  change evalFree a p =
    ((MonoidAlgebra.lift K A _ (positiveEval (K := K) r a ha)).comp
      (MonoidAlgebra.mapDomainAlgHom K K (positiveHom r))) p
  congr 1
  apply MonoidAlgebra.algHom_ext
  · intro w
    rw [← FreeMonoid.ofList_toList w]
    change evalFree a (MonoidAlgebra.of K _ (FreeMonoid.ofList w.toList)) =
      (MonoidAlgebra.lift K A _ (positiveEval (K := K) r a ha))
        (MonoidAlgebra.mapDomainAlgHom K K (positiveHom r)
          (MonoidAlgebra.of K _ (FreeMonoid.ofList w.toList)))
    rw [evalFree, MonoidAlgebra.lift_of, FreeMonoid.lift_ofList]
    change (w.toList.map a).prod =
      (MonoidAlgebra.lift K A _ (positiveEval (K := K) r a ha))
        (MonoidAlgebra.mapDomain (positiveHom r)
          (MonoidAlgebra.single (FreeMonoid.ofList w.toList) 1))
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, one_smul,
      positiveHom_on_list]
    exact (positiveEvalFunction_word (K := K) r a ha w.toList).symm
  · ext

end PositiveEvaluation


private noncomputable def bucket (r : X → X → Prop) (n : ℕ) (f : FreeRing K X) :
    MonoidAlgebra K (positive r) :=
  MonoidAlgebra.mapDomainAlgHom K K (positiveHom r) (taylor n f)

private theorem degree_of_rep (r : X → X → Prop) {w : FreeMonoid X} {u : positive r}
    (h : positiveHom r w = u) :
    (degree r u.1).toAdd = (w.toList.length : ℤ) := by
  rw [← h, ← FreeMonoid.ofList_toList w, positiveHom_on_list, degree_length,
    FreeMonoid.toList_ofList]

private theorem bucket_coeff (r : X → X → Prop) (n : ℕ) (f : FreeRing K X) (u : positive r) :
    (bucket r n f).coeff u =
      if (degree r u.1).toAdd = (n : ℤ) then groupedFox K r f u else 0 := by
  classical
  let t := (taylor n f).coeff.support.filter (fun w => positiveHom r w = u)
  have ht : (bucket r n f).coeff u = ∑ w ∈ t, (taylor n f).coeff w := by
    change (Finsupp.mapDomain (positiveHom r) (taylor n f).coeff) u = _
    obtain ⟨w, hw⟩ := positive_surj r u
    simpa only [← hw, t] using Finsupp.mapDomain_apply_eq_sum
      (positiveHom r) (taylor n f).coeff (a := w)
  have hl (w : FreeMonoid X) (hw : positiveHom r w = u) :
      (taylor n f).coeff w =
        if (degree r u.1).toAdd = (n : ℤ) then augFree (foxIter K w.toList f) else 0 := by
    simp only [degree_of_rep r hw, Int.ofNat_inj]
    conv_lhs => rw [← FreeMonoid.ofList_toList w]
    exact coeff_taylor n f w.toList
  rw [ht]
  by_cases h : (degree r u.1).toAdd = (n : ℤ)
  · rw [if_pos h, groupedFox]
    simp_rw [aug_forward]
    have H := finsum_subtype_eq_finsum_cond
      (f := fun w : List X ↦ augFree (foxIter K w f)) (fun w ↦ positiveWord r w = u)
    rw [H, finsum_cond_eq_sum_of_cond_iff (fun w : List X ↦ augFree (foxIter K w f))
      (t := t.map FreeMonoid.toList.toEmbedding)]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro w hw
      rw [hl w (Finset.mem_filter.mp hw).2, if_pos h]
      rfl
    · intro w hw
      constructor
      · intro hp
        have hp' : positiveHom r (FreeMonoid.ofList w) = u := by
          rw [positiveHom_on_list, hp]
        apply Finset.mem_map.mpr
        refine ⟨FreeMonoid.ofList w, Finset.mem_filter.mpr ⟨?_, hp'⟩, rfl⟩
        rw [Finsupp.mem_support_iff, hl _ hp', if_pos h, FreeMonoid.toList_ofList]
        exact hw
      · intro hv
        obtain ⟨v, hv', he⟩ := Finset.mem_map.mp hv
        change v.toList = w at he
        rw [← he, ← positiveHom_on_list, FreeMonoid.ofList_toList]
        exact (Finset.mem_filter.mp hv').2
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w hw
    rw [hl w (Finset.mem_filter.mp hw).2, if_neg h]

section Order

variable {A : Type*} [Ring A] [Algebra K A]

private def lowerZero (n : ℕ) (p : PowerSeries A) : Prop :=
  ∀ j, j < n → PowerSeries.coeff j p = 0

private theorem lowerZero_mul {m n : ℕ} {p q : PowerSeries A}
    (hp : lowerZero m p) (hq : lowerZero n q) :
    lowerZero (m + n) (p * q) := by
  intro j hj
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro uv huv
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  by_cases h : uv.1 < m
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private def lowerZeroIdeal (A : Type*) [Ring A] (n : ℕ) : Ideal (PowerSeries A) where
  carrier := {p | lowerZero n p}
  zero_mem' := by intro j hj; exact map_zero _
  add_mem' hp hq := by intro j hj; rw [map_add, hp _ hj, hq _ hj, add_zero]
  smul_mem' x p hp := by
    have hx : lowerZero 0 x := by intro j hj; omega
    exact zero_add n ▸ lowerZero_mul hx hp

private theorem forward_surj (r : X → X → Prop) :
    Function.Surjective (forward K r) := by
  intro v
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' + g', map_add _ _ _⟩
  | single g c =>
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (relations r) g
    refine ⟨MonoidAlgebra.single w c, ?_⟩
    simp [forward, MonoidAlgebra.lift_single, Algebra.smul_def]

private theorem deform_order (r : X → X → Prop) (a : X → A)
    (ha : ∀ x y, r x y → Commute (a x) (a y)) (n : ℕ) :
    (RingHom.ker (augmentation K r).toRingHom) ^ n ≤
      Ideal.comap (deformGroup r a ha).toRingHom (lowerZeroIdeal A n) := by
  induction n with
  | zero => intro p hp j hj; omega
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ]
    apply Ideal.mul_le.mpr
    intro p hp q hq
    have hp' : lowerZero 1 (deformGroup r a ha p) := by
      obtain ⟨f, rfl⟩ := forward_surj r p
      change augmentation K r (forward K r f) = 0 at hp
      intro j hj
      have hj' : j = 0 := by omega
      subst j
      rw [deformGroup_forward, const_deform_free, ← aug_forward r f, hp, map_zero]
    have hq' : lowerZero n (deformGroup r a ha q) := ih hq
    change lowerZero (n + 1) (deformGroup r a ha (p * q))
    rw [map_mul, Nat.add_comm n 1]
    exact lowerZero_mul hp' hq'

end Order

private theorem eval_basis (r : X → X → Prop) (p : MonoidAlgebra K (FreeMonoid X)) :
    evalFree (fun x ↦ MonoidAlgebra.of K _ (letter r x)) p =
      MonoidAlgebra.mapDomainAlgHom K K (positiveHom r) p := by
  congr 1
  apply MonoidAlgebra.algHom_ext
  · intro w
    change evalFree (fun x ↦ MonoidAlgebra.of K _ (letter r x))
        (MonoidAlgebra.of K _ w) =
      MonoidAlgebra.mapDomain (positiveHom r) (MonoidAlgebra.single w 1)
    rw [evalFree, MonoidAlgebra.lift_of, MonoidAlgebra.mapDomain_single]
    change FreeMonoid.lift (fun x ↦ MonoidAlgebra.of K _ (letter r x)) w =
      ((MonoidAlgebra.of K _).comp (positiveHom r)) w
    rw [positiveHom, FreeMonoid.comp_lift]
    rfl
  · ext


private noncomputable def increase (r : X → X → Prop) (x : X) :
    MonoidAlgebra K (GroupOf r) :=
  MonoidAlgebra.of K _ (PresentedGroup.of x) - 1

private theorem increase_mem (r : X → X → Prop) (x : X) :
    increase (K := K) r x ∈ RingHom.ker (augmentation K r).toRingHom := by
  change augmentation K r (increase r x) = 0
  simp [increase, augmentation]

private theorem increase_comm (r : X → X → Prop) {x y : X} (h : r x y) :
    Commute (increase (K := K) r x) (increase r y) := by
  have h' : Commute (PresentedGroup.of x : GroupOf r) (PresentedGroup.of y) :=
    congrArg Subtype.val (positive_comm r h).eq
  have hm := h'.map (MonoidAlgebra.of K (GroupOf r))
  simp only [Commute, SemiconjBy, increase, sub_mul, mul_sub, mul_one, one_mul, hm.eq]
  abel

private theorem forward_delta (r : X → X → Prop) (x : X) :
    forward K r (delta x) = increase r x := by
  simp only [delta, map_sub, map_one, forward, freeLetter, MonoidAlgebra.lift_of,
    MonoidHom.comp_apply]
  rfl

section PartialSum

variable {A : Type*} [Ring A] [Algebra K A]

private noncomputable def partialEval (a : X → A) (n : ℕ) (f : FreeRing K X) : A :=
  ∑ j ∈ Finset.range n, evalFree a (taylor j f)

private theorem partial_succ (a : X → A) (n : ℕ) (f : FreeRing K X) :
    partialEval a (n + 1) f = algebraMap K A (augFree f) +
      (allFox f).sum (fun x d ↦ partialEval a n d * a x) := by
  rw [partialEval, Finset.sum_range_succ', add_comm]
  simp only [taylor, Finsupp.sum, map_sum, map_mul, evalFree,
    MonoidAlgebra.lift_single, Algebra.smul_def, map_one, mul_one,
    MonoidAlgebra.lift_of, FreeMonoid.lift_eval_of]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [partialEval, Finset.sum_mul]
  rfl

end PartialSum

private theorem forward_fund (r : X → X → Prop) (f : FreeRing K X) :
    forward K r f = algebraMap K _ (augFree f) +
      (allFox f).sum (fun x d ↦ forward K r d * increase r x) := by
  have h := congrArg (forward K r) (foxFund f)
  simpa only [map_add, AlgHom.commutes, sumDelta, Finsupp.sum, map_sum, map_mul,
    forward_delta] using h

-- Evaluating the Taylor expansion at the generator differences leaves a remainder in the next power.
private theorem reconstruct (r : X → X → Prop) (n : ℕ) (f : FreeRing K X) :
    forward K r f - partialEval (increase r) n f ∈
      (RingHom.ker (augmentation K r).toRingHom) ^ n := by
  induction n generalizing f with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [partial_succ, Submodule.pow_succ]
    nth_rw 1 [forward_fund r f]
    rw [add_sub_add_left_eq_sub]
    simp only [Finsupp.sum, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Submodule.sum_mem _ ?_
    intro x hx
    exact Ideal.mul_mem_mul (ih _) (increase_mem r x)

private theorem criterion (r : X → X → Prop) (n : ℕ) (f : FreeRing K X) :
    forward K r f ∈ (RingHom.ker (augmentation K r).toRingHom) ^ n ↔
      ∀ w : positive r, Multiplicative.toAdd (degree r w.1) < (n : ℤ) →
        groupedFox K r f w = 0 := by
  constructor
  · intro hf w hw
    obtain ⟨v, hv⟩ := positive_surj r w
    let j := v.toList.length
    have hdeg : (degree r w.1).toAdd = (j : ℤ) := degree_of_rep r hv
    have hj : j < n := by omega
    let a : X → MonoidAlgebra K (positive r) := fun x ↦ MonoidAlgebra.of K _ (letter r x)
    have ha : ∀ x y, r x y → Commute (a x) (a y) :=
      fun x y hxy ↦ (positive_comm r hxy).map (MonoidAlgebra.of K _)
    have hzero : lowerZero n (deformGroup r a ha (forward K r f)) :=
      deform_order r a ha n hf
    have hval := hzero j hj
    rw [deformGroup_forward, eval_taylor, eval_basis] at hval
    have hc : (bucket r j f).coeff w = 0 := by
      change (MonoidAlgebra.mapDomainAlgHom K K (positiveHom r) (taylor j f)).coeff w = 0
      rw [hval]
      rfl
    rwa [bucket_coeff, if_pos hdeg] at hc
  · intro hf
    have h := reconstruct r n f
    have hzero : partialEval (increase (K := K) r) n f = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [evalFree_factor r (increase (K := K) r) (fun x y hxy ↦ increase_comm r hxy)]
      have hb : bucket r j f = 0 := by
        ext w
        rw [bucket_coeff]
        split
        · rename_i hdeg
          exact hf w (by omega)
        · simp
      change (MonoidAlgebra.lift K _ _ _) (bucket r j f) = 0
      rw [hb, map_zero]
    rwa [hzero, sub_zero] at h

end OMA.S_mo_335093

theorem OMA.solution : type_of% @OMA.S_mo_335093.main := by
  intro K X _ r n f
  exact OMA.S_mo_335093.criterion r n f
