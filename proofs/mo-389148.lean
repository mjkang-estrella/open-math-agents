import OMAStatements.S_mo_389148
import Mathlib

-- Problem: Degree of polynomials describing projection of algebraic set
-- Statement: statements/mo-389148.lean (declaration OMA.S_mo_389148.main)
-- Credit: @mjkang-estrella

/-!
Proof outline (all steps below are proved in this file):
* `g = Σ f_i^2` (after moving the last variable to the front) has total degree at most `D = 2d`;
  write `g = Σ_j a_j(x) t^j` with `a_j` of total degree at most `D`, and `x ∈ π(V)` iff the real
  polynomial `F_x = Σ_j a_j(x) t^j` has a real root.
* On the stratum where `F_x` has degree `m ≥ 1`, the monic rescaling `resc` has the same real roots
  up to the scaling `t ↦ lc * t`; its Newton sums `newt` (Newton's identities) give the Hermite
  matrix `(u_(i+j))`, whose quadratic form is `Σ_ρ (Σ_i v_i ρ^i)^2` over the complex roots.
* `hermite_iff`: a real root exists iff `sigNeg < sigPos` for that form (four subspace-dimension
  bounds and Sylvester's law of inertia from Mathlib).
* `sig_eq_countP`: `sigPos`, `sigNeg` are the numbers of positive / negative eigenvalues, i.e. of
  positive / negative roots of the characteristic polynomial `χ`; `descartes_exact`: for the
  real-rooted `χ` these are the sign variations of `χ(X)` and `χ(-X)` (Descartes' rule is exact).
* The sign polynomials are the `a_j` and the coefficients of `χ` for every stratum; their total
  degree is at most `m * (2 m D) ≤ 2 D^3 = 16 d^3`. Membership depends only on their signs, so the
  set of sign vectors realised on `π(V)` describes `π(V)`.
-/

open Polynomial ComplexConjugate

namespace OMA.S_mo_389148

lemma coeff_comp_negX (P : ℝ[X]) (l : ℕ) : (P.comp (-X)).coeff l = (-1) ^ l * P.coeff l := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial k a =>
    have : (monomial k a).comp (-X) = monomial k (a * (-1) ^ k) := by
      rw [monomial_comp, neg_pow, ← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [this, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring

lemma signVariations_congr {P R : ℝ[X]}
    (h : ∀ l, SignType.sign (P.coeff l) = SignType.sign (R.coeff l)) :
    P.signVariations = R.signVariations := by
  have hs : P.support = R.support := by
    ext l
    simp only [mem_support_iff, ne_eq]
    rw [← sign_eq_zero_iff, h l, sign_eq_zero_iff]
  have hd : P.degree = R.degree := by simp only [degree, hs]
  have hf : (SignType.sign ∘ P.coeff) = SignType.sign ∘ R.coeff := funext h
  simp only [signVariations, coeffList, List.map_map, hd, hf]

lemma support_eq_of_coeff_rel {P P' : ℝ[X]} (hc : ∀ l, P'.coeff l = (-1) ^ l * P.coeff l) :
    P'.support = P.support := by
  ext l
  simp only [mem_support_iff, ne_eq, hc l]
  constructor
  · intro h h'; exact h (by rw [h', mul_zero])
  · intro h h'
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact pow_ne_zero _ (by norm_num) h''
    · exact h h''

lemma natDegree_eq_of_coeff_rel {P P' : ℝ[X]} (hc : ∀ l, P'.coeff l = (-1) ^ l * P.coeff l) :
    P'.natDegree = P.natDegree := by
  simp only [natDegree, degree, support_eq_of_coeff_rel hc]

lemma natTrail_eraseLead {P : ℝ[X]} (hE : P.eraseLead ≠ 0) :
    P.eraseLead.natTrailingDegree = P.natTrailingDegree := by
  have hlt : P.eraseLead.natDegree < P.natDegree :=
    (eraseLead_natDegree_lt_or_eraseLead_eq_zero P).resolve_right hE
  have h1 : P.eraseLead.natTrailingDegree ≤ P.eraseLead.natDegree := natTrailingDegree_le_natDegree _
  have h2 : P.natTrailingDegree ≤ P.eraseLead.natTrailingDegree := by
    apply natTrailingDegree_le_of_ne_zero
    rw [← eraseLead_coeff_of_ne _ (by omega : P.eraseLead.natTrailingDegree ≠ P.natDegree)]
    exact trailingCoeff_nonzero_iff_nonzero.mpr hE
  apply le_antisymm _ h2
  apply natTrailingDegree_le_of_ne_zero
  rw [eraseLead_coeff_of_ne _ (by omega)]
  have hP : P ≠ 0 := fun h => hE (by simp [h])
  exact trailingCoeff_nonzero_iff_nonzero.mpr hP

lemma signType_key (a b s : SignType) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) :
    (if a = -b then 1 else 0) + (if s * -1 * a = -(s * b) then 1 else 0) ≤ 1 := by
  revert a b s; decide

lemma sv_add_le : ∀ (N : ℕ) (P P' : ℝ[X]), P.natDegree = N →
    (∀ l, P'.coeff l = (-1) ^ l * P.coeff l) → P ≠ 0 →
    P.signVariations + P'.signVariations + P.natTrailingDegree ≤ P.natDegree := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P P' hN hc hP
  have hnd : P'.natDegree = P.natDegree := natDegree_eq_of_coeff_rel hc
  have hP' : P' ≠ 0 := by
    intro h
    have := hc P.natDegree
    rw [h, coeff_zero] at this
    have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    exact hl (by
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' (pow_ne_zero _ (by norm_num))
      · exact h')
  have hcE : ∀ l, P'.eraseLead.coeff l = (-1) ^ l * P.eraseLead.coeff l := by
    intro l
    rw [eraseLead_coeff, eraseLead_coeff, hnd]
    split_ifs <;> simp [hc]
  rw [signVariations_eq_eraseLead_add_ite hP, signVariations_eq_eraseLead_add_ite hP']
  have htr : P.natTrailingDegree ≤ P.natDegree := natTrailingDegree_le_natDegree _
  by_cases hE : P.eraseLead = 0
  · have hE' : P'.eraseLead = 0 := by
      ext l; simp [hcE, hE]
    have hl : SignType.sign P.leadingCoeff ≠ 0 := by
      rw [ne_eq, sign_eq_zero_iff]; exact leadingCoeff_ne_zero.mpr hP
    have hl' : SignType.sign P'.leadingCoeff ≠ 0 := by
      rw [ne_eq, sign_eq_zero_iff]; exact leadingCoeff_ne_zero.mpr hP'
    simp only [hE, hE', signVariations_zero, leadingCoeff_zero, sign_zero, neg_zero, hl, hl',
      if_false]
    omega
  · have hE' : P'.eraseLead ≠ 0 := by
      intro h
      apply hE
      ext l
      have := hcE l
      rw [h, coeff_zero] at this
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' (pow_ne_zero _ (by norm_num))
      · simpa using h'
    have hlt : P.eraseLead.natDegree < P.natDegree :=
      (eraseLead_natDegree_lt_or_eraseLead_eq_zero P).resolve_right hE
    have ihE := ih P.eraseLead.natDegree (hN ▸ hlt) P.eraseLead P'.eraseLead rfl hcE hE
    have htrE := natTrail_eraseLead hE
    have hndE : P'.eraseLead.natDegree = P.eraseLead.natDegree := natDegree_eq_of_coeff_rel hcE
    have hlc : P'.leadingCoeff = (-1) ^ P.natDegree * P.leadingCoeff := by
      rw [leadingCoeff, hnd, hc]; rfl
    have hlcE : P'.eraseLead.leadingCoeff = (-1) ^ P.eraseLead.natDegree * P.eraseLead.leadingCoeff := by
      rw [leadingCoeff, hndE, hcE]; rfl
    have hgap : (if SignType.sign P.leadingCoeff = -SignType.sign P.eraseLead.leadingCoeff
          then 1 else 0) +
        (if SignType.sign P'.leadingCoeff = -SignType.sign P'.eraseLead.leadingCoeff
          then 1 else 0) ≤ P.natDegree - P.eraseLead.natDegree := by
      by_cases hg : P.natDegree = P.eraseLead.natDegree + 1
      · have ha : SignType.sign P.leadingCoeff ≠ 0 := by
          rw [ne_eq, sign_eq_zero_iff]; exact leadingCoeff_ne_zero.mpr hP
        have hb : SignType.sign P.eraseLead.leadingCoeff ≠ 0 := by
          rw [ne_eq, sign_eq_zero_iff]; exact leadingCoeff_ne_zero.mpr hE
        have hs : ((-1 : SignType)) ^ P.eraseLead.natDegree ≠ 0 :=
          pow_ne_zero _ (by decide)
        have key := signType_key _ _ _ ha hb hs
        have e1 : SignType.sign P'.leadingCoeff =
            (-1) ^ P.natDegree * SignType.sign P.leadingCoeff := by
          rw [hlc, sign_mul, sign_pow]; simp
        have e2 : SignType.sign P'.eraseLead.leadingCoeff =
            (-1) ^ P.eraseLead.natDegree * SignType.sign P.eraseLead.leadingCoeff := by
          rw [hlcE, sign_mul, sign_pow]; simp
        rw [e1, e2, hg, pow_succ, Nat.add_sub_cancel_left]
        exact key
      · have : P.eraseLead.natDegree + 2 ≤ P.natDegree := by omega
        split_ifs <;> omega
    omega

lemma descartes_exact (P : ℝ[X]) (hP : P ≠ 0) (hs : P.roots.card = P.natDegree) :
    P.roots.countP (fun x => 0 < x) = P.signVariations ∧
      P.roots.countP (fun x => x < 0) = (P.comp (-X)).signVariations := by
  have d1 := roots_countP_pos_le_signVariations P
  have d2 := roots_countP_pos_le_signVariations (P.comp (-X))
  rw [roots_comp_neg_X, Multiset.countP_map] at d2
  have hneg : (P.roots.filter fun x => 0 < -x).card = P.roots.countP (fun x => x < 0) := by
    rw [← Multiset.countP_eq_card_filter]
    congr 1
    funext x
    simp
  rw [hneg] at d2
  have hsum := sv_add_le _ P (P.comp (-X)) rfl (coeff_comp_negX P) hP
  have h0 : P.roots.count 0 = P.natTrailingDegree := by
    rw [count_roots, rootMultiplicity_eq_natTrailingDegree']
  have hcount : ∀ r : Multiset ℝ, r.countP (fun x => 0 < x) + r.countP (fun x => x < 0) +
      r.count 0 = Multiset.card r := by
    intro r
    induction r using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, Multiset.card_cons]
      rcases lt_trichotomy a 0 with h | h | h
      · rw [if_neg (by intro h'; linarith), if_pos h, if_neg (by intro h'; linarith)]; omega
      · rw [if_neg (by intro h'; linarith), if_neg (by intro h'; linarith), if_pos h.symm]; omega
      · rw [if_pos h, if_neg (by intro h'; linarith), if_neg (by intro h'; linarith)]; omega
  have := hcount P.roots
  omega

lemma equiv_wss {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) :
    (Matrix.toQuadraticForm' H).Equivalent
      (QuadraticMap.weightedSumSquares ℝ hH.eigenvalues) := by
  obtain ⟨U, hU1, hU2, hspec⟩ : ∃ U : Matrix (Fin m) (Fin m) ℝ, star U * U = 1 ∧ U * star U = 1 ∧
      H = U * Matrix.diagonal hH.eigenvalues * star U :=
    ⟨(hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ), Unitary.coe_star_mul_self _,
      Unitary.coe_mul_star_self _, by
      conv_lhs => rw [hH.spectral_theorem]
      simp⟩
  generalize hH.eigenvalues = w at hspec ⊢
  subst hspec
  have hstar : U.transpose = star U := by
    ext i j; simp [Matrix.star_apply]
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinear (Matrix.toLin' (star U)) (Matrix.toLin' U)
      (by rw [← Matrix.toLin'_mul, hU1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hU2, Matrix.toLin'_one])
  refine ⟨{ toLinearEquiv := e, map_app' := fun v => ?_ }⟩
  show QuadraticMap.weightedSumSquares ℝ w ((star U).mulVec v) =
    Matrix.toQuadraticForm' (U * Matrix.diagonal w * star U) v
  rw [QuadraticMap.weightedSumSquares_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply',
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hstar]
  simp only [dotProduct, Matrix.mulVec_diagonal, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sig_eq_countP {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) :
    sigPos (Matrix.toQuadraticForm' H) =
        H.charpoly.roots.countP (fun x => 0 < x) ∧
      sigNeg (Matrix.toQuadraticForm' H) =
        H.charpoly.roots.countP (fun x => x < 0) := by
  have he := equiv_wss H hH
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares he, hH.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.countP_map]
  constructor
  · rw [show {i | 0 < hH.eigenvalues i} = ((Finset.univ.filter fun i => 0 < hH.eigenvalues i :
      Finset (Fin m)) : Set (Fin m)) by ext; simp, Set.ncard_coe_finset,
      Finset.card_def, Finset.filter_val]
    simp [RCLike.ofReal_real_eq_id]
  · rw [show {i | hH.eigenvalues i < 0} = ((Finset.univ.filter fun i => hH.eigenvalues i < 0 :
      Finset (Fin m)) : Set (Fin m)) by ext; simp, Set.ncard_coe_finset,
      Finset.card_def, Finset.filter_val]
    simp [RCLike.ofReal_real_eq_id]

/-- Newton sums of a monic polynomial `X^m + c 1 X^(m-1) + ... + c m`, by Newton's recursion
(with `c j = 0` for `j > m`). -/
noncomputable def newt {S : Type*} [CommRing S] (c : ℕ → S) (m : ℕ) : ℕ → S
  | 0 => (m : S)
  | k + 1 => -((k + 1 : ℕ) : S) * c (k + 1) -
      ∑ j ∈ Finset.range k, c (j + 1) * newt c m (k - j)
decreasing_by omega

lemma newt_zero {S : Type*} [CommRing S] (c : ℕ → S) (m : ℕ) : newt c m 0 = m := by
  rw [newt]

lemma newt_succ {S : Type*} [CommRing S] (c : ℕ → S) (m k : ℕ) :
    newt c m (k + 1) = -((k + 1 : ℕ) : S) * c (k + 1) -
      ∑ j ∈ Finset.range k, c (j + 1) * newt c m (k - j) := by
  rw [newt]

lemma newt_map {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (c : ℕ → S) (m : ℕ) :
    ∀ k, φ (newt c m k) = newt (φ ∘ c) m k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · simp [newt_zero]
  · rw [newt_succ, newt_succ, map_sub, map_mul, map_neg, map_natCast, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, ih (k - j) (by omega)]
    rfl

lemma antidiag_reindex {T : Type*} [AddCommMonoid T] (F : ℕ → ℕ → T) (k : ℕ) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (k + 1) with a.1 ∈ Set.Ioo 0 (k + 1), F a.1 a.2 =
      ∑ j ∈ Finset.range k, F (j + 1) (k - j) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, and_false, if_false, add_zero, not_lt_zero',
    false_and]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

/-- Newton sums equal power sums of the roots. -/
lemma newt_eq_psum {m : ℕ} (f : Fin m → ℂ) (c : ℕ → ℂ)
    (hc : ∀ j, 1 ≤ j → c j = (-1) ^ j * (Finset.univ.val.map f).esymm j) :
    ∀ k, newt c m k = ∑ i, f i ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · simp [newt_zero]
  · have hN := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ (k + 1) (by omega)
    have hA := congrArg (MvPolynomial.aeval f) hN
    simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one,
      map_natCast, MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at hA
    rw [hA, newt_succ, antidiag_reindex
      (fun a b => (-1) ^ a * (Finset.univ.val.map f).esymm a * ∑ i, f i ^ b)]
    have h1 : -((k + 1 : ℕ) : ℂ) * c (k + 1) =
        (-1) ^ (k + 1 + 1) * ((k + 1 : ℕ) : ℂ) * (Finset.univ.val.map f).esymm (k + 1) := by
      rw [hc (k + 1) (by omega)]
      ring
    rw [h1]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hc (j + 1) (by omega), ih (k - j) (by omega)]

/-- A multiset of size `m` is the image of a function on `Fin m`. -/
lemma exists_fin_map {α : Type*} : ∀ (s : Multiset α) (m : ℕ), Multiset.card s = m →
    ∃ f : Fin m → α, Finset.univ.val.map f = s := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro m hm
    simp only [Multiset.card_zero] at hm
    subst hm
    exact ⟨Fin.elim0, by simp⟩
  | cons a t ih =>
    intro m hm
    simp only [Multiset.card_cons] at hm
    subst hm
    obtain ⟨g, hg⟩ := ih _ rfl
    refine ⟨Fin.cons a g, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Fin.univ_val_map, hg]

/-- Vieta for a monic real polynomial, read over `ℂ`. -/
lemma vieta_monic {Q : ℝ[X]} (hQ : Q.Monic) {m : ℕ} (hm : Q.natDegree = m)
    (f : Fin m → ℂ) (hf : Finset.univ.val.map f = (Q.map (algebraMap ℝ ℂ)).roots) :
    ∀ j, 1 ≤ j → j ≤ m →
      ((Q.coeff (m - j) : ℝ) : ℂ) = (-1) ^ j * (Finset.univ.val.map f).esymm j := by
  intro j hj1 hjm
  set Qc := Q.map (algebraMap ℝ ℂ)
  have hdeg : Qc.natDegree = m := by rw [natDegree_map, hm]
  have hcard : Multiset.card Qc.roots = Qc.natDegree :=
    (splits_iff_card_roots.mp (IsAlgClosed.splits Qc))
  have hmon : Qc.Monic := hQ.map _
  have := coeff_eq_esymm_roots_of_card hcard (k := m - j) (by omega)
  rw [hmon.leadingCoeff, hdeg, one_mul, show m - (m - j) = j by omega, ← hf] at this
  rw [← this, coeff_map]
  rfl

lemma esymm_eq_zero_of_lt {m : ℕ} (f : Fin m → ℂ) (j : ℕ) (hj : m < j) :
    (Finset.univ.val.map f).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty]
  · simp
  · simpa using hj

/-- evaluation of the polynomial with real coefficient vector `v` at `z` -/
noncomputable def evL {m : ℕ} (z : ℂ) : (Fin m → ℝ) →ₗ[ℝ] ℂ where
  toFun v := ∑ i, (v i : ℂ) * z ^ (i : ℕ)
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.mul_sum, mul_assoc, Complex.real_smul]

lemma evL_apply {m : ℕ} (z : ℂ) (v : Fin m → ℝ) : evL z v = ∑ i, (v i : ℂ) * z ^ (i : ℕ) := rfl

lemma evL_conj {m : ℕ} (z : ℂ) (v : Fin m → ℝ) : evL (conj z) v = conj (evL z v) := by
  simp [evL_apply, map_sum, map_mul, map_pow, Complex.conj_ofReal]

lemma evL_im_of_real {m : ℕ} (z : ℂ) (hz : z.im = 0) (v : Fin m → ℝ) : (evL z v).im = 0 := by
  have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  rw [evL_apply, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [hz', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- the polynomial with coefficient vector `v` -/
noncomputable def polv {m : ℕ} (v : Fin m → ℝ) : ℂ[X] := ∑ i : Fin m, monomial (i : ℕ) ((v i : ℝ) : ℂ)

lemma polv_eval {m : ℕ} (v : Fin m → ℝ) (z : ℂ) : (polv v).eval z = evL z v := by
  simp [polv, evL_apply, eval_finsetSum, eval_monomial]

lemma polv_coeff {m : ℕ} (v : Fin m → ℝ) (l : ℕ) :
    (polv v).coeff l = ∑ i : Fin m, if (i : ℕ) = l then (v i : ℂ) else 0 := by
  simp [polv, finsetSum_coeff, coeff_monomial]

lemma eq_zero_of_vanish {m N : ℕ} (v : Fin m → ℝ) (hv : ∀ i : Fin m, N ≤ (i : ℕ) → v i = 0)
    (Z : Finset ℂ) (hZ : Z.card = N) (h0 : ∀ z ∈ Z, evL z v = 0) : v = 0 := by
  have hp : polv v = 0 := by
    by_contra hne
    apply hne
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z
      (fun z hz => by rw [polv_eval]; exact h0 z hz)
    rw [hZ, natDegree_lt_iff_degree_lt hne, degree_lt_iff_coeff_zero]
    intro l hl
    rw [polv_coeff]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with h
    · rw [hv i (by omega)]; simp
    · rfl
  funext i
  have := congrArg (fun p => p.coeff (i : ℕ)) hp
  simp only [polv_coeff, coeff_zero, Fin.val_inj] at this
  rw [Finset.sum_ite_eq'] at this
  simpa using this

/-- constraint maps: imaginary / real parts of the evaluations at the points of `Zp` -/
noncomputable def Lim {m : ℕ} (Zp : Finset ℂ) : (Fin m → ℝ) →ₗ[ℝ] (Zp → ℝ) :=
  LinearMap.pi (fun z : Zp => Complex.imLm.comp (evL (z : ℂ)))

noncomputable def Lre {m : ℕ} (Zp : Finset ℂ) : (Fin m → ℝ) →ₗ[ℝ] (Zp → ℝ) :=
  LinearMap.pi (fun z : Zp => Complex.reLm.comp (evL (z : ℂ)))

lemma mem_ker_Lim {m : ℕ} (Zp : Finset ℂ) (v : Fin m → ℝ) :
    v ∈ LinearMap.ker (Lim Zp) ↔ ∀ z ∈ Zp, (evL z v).im = 0 := by
  simp only [LinearMap.mem_ker, Lim, funext_iff, LinearMap.pi_apply, LinearMap.coe_comp,
    Function.comp_apply, Complex.imLm_coe, Pi.zero_apply, Subtype.forall]

lemma mem_ker_Lre {m : ℕ} (Zp : Finset ℂ) (v : Fin m → ℝ) :
    v ∈ LinearMap.ker (Lre Zp) ↔ ∀ z ∈ Zp, (evL z v).re = 0 := by
  simp only [LinearMap.mem_ker, Lre, funext_iff, LinearMap.pi_apply, LinearMap.coe_comp,
    Function.comp_apply, Complex.reLm_coe, Pi.zero_apply, Subtype.forall]

lemma finrank_inf_ker {m : ℕ} {ι : Type*} [Fintype ι] (A : Submodule ℝ (Fin m → ℝ))
    (L : (Fin m → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    Module.finrank ℝ A ≤ Module.finrank ℝ ↥(A ⊓ LinearMap.ker L) + Fintype.card ι := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.ker L)
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 : Module.finrank ℝ (LinearMap.range L) ≤ Fintype.card ι := by
    have := Submodule.finrank_le (LinearMap.range L); simpa using this
  have h4 : Module.finrank ℝ ↥(A ⊔ LinearMap.ker L) ≤ m := by
    have := Submodule.finrank_le (A ⊔ LinearMap.ker L); simpa using this
  simp only [Module.finrank_fin_fun] at h2
  omega

lemma finrank_ker_ge {m : ℕ} {ι : Type*} [Fintype ι] (L : (Fin m → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    m ≤ Module.finrank ℝ ↥(LinearMap.ker L) + Fintype.card ι := by
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 : Module.finrank ℝ (LinearMap.range L) ≤ Fintype.card ι := by
    have := Submodule.finrank_le (LinearMap.range L); simpa using this
  simp only [Module.finrank_fin_fun] at h2
  omega

lemma finrank_trunc {m N : ℕ} (hN : N ≤ m) :
    Module.finrank ℝ ↥(Pi.spanSubset ℝ {i : Fin m | (i : ℕ) < N}) = N := by
  rw [Pi.dim_spanSubset]
  rw [show {i : Fin m | (i : ℕ) < N} = ((Finset.univ.filter fun i : Fin m => (i : ℕ) < N :
    Finset (Fin m)) : Set (Fin m)) by ext; simp, Set.ncard_coe_finset, Fin.card_filter_val_lt]
  omega

section Hermite

variable {m : ℕ} (f : Fin m → ℂ) (H : Matrix (Fin m) (Fin m) ℝ)

lemma form_eq (hH : ∀ i j, (H i j : ℂ) = ∑ l, f l ^ ((i : ℕ) + (j : ℕ))) (v : Fin m → ℝ) :
    Matrix.toQuadraticForm' H v = ∑ l, ((evL (f l) v).re ^ 2 - (evL (f l) v).im ^ 2) := by
  have hc : ((Matrix.toQuadraticForm' H v : ℝ) : ℂ) = ∑ l, (evL (f l) v) ^ 2 := by
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply']
    simp only [dotProduct, Matrix.mulVec, evL_apply]
    push_cast
    simp_rw [hH, sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have : Matrix.toQuadraticForm' H v = (∑ l, (evL (f l) v) ^ 2 : ℂ).re := by
    rw [← hc, Complex.ofReal_re]
  rw [this, Complex.re_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [sq, Complex.mul_re]; ring

/-- if the imaginary parts vanish at the roots in the upper half plane, they vanish at all roots -/
lemma im_vanish (hconj : ∀ l, ∃ l', f l' = conj (f l)) (v : Fin m → ℝ)
    (hv : ∀ z ∈ (Finset.univ.image f).filter (fun z => 0 < z.im), (evL z v).im = 0) :
    ∀ l, (evL (f l) v).im = 0 := by
  intro l
  rcases lt_trichotomy (f l).im 0 with h | h | h
  · obtain ⟨l', hl'⟩ := hconj l
    have h1 := hv (f l') (by
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨l', Finset.mem_univ _, rfl⟩, by rw [hl', Complex.conj_im]; linarith⟩)
    rw [hl', evL_conj, Complex.conj_im] at h1
    linarith
  · exact evL_im_of_real _ h v
  · exact hv (f l) (by
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨l, Finset.mem_univ _, rfl⟩, h⟩)

lemma re_vanish (hconj : ∀ l, ∃ l', f l' = conj (f l)) (hnr : ∀ l, (f l).im ≠ 0) (v : Fin m → ℝ)
    (hv : ∀ z ∈ (Finset.univ.image f).filter (fun z => 0 < z.im), (evL z v).re = 0) :
    ∀ l, (evL (f l) v).re = 0 := by
  intro l
  rcases lt_trichotomy (f l).im 0 with h | h | h
  · obtain ⟨l', hl'⟩ := hconj l
    have h1 := hv (f l') (by
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨l', Finset.mem_univ _, rfl⟩, by rw [hl', Complex.conj_im]; linarith⟩)
    rw [hl', evL_conj, Complex.conj_re] at h1
    exact h1
  · exact absurd h (hnr l)
  · exact hv (f l) (by
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨l, Finset.mem_univ _, rfl⟩, h⟩)

/-- the number of distinct roots in the lower half plane equals that in the upper half plane -/
lemma card_lower (hconj : ∀ l, ∃ l', f l' = conj (f l)) :
    ((Finset.univ.image f).filter (fun z => z.im < 0)).card =
      ((Finset.univ.image f).filter (fun z => 0 < z.im)).card := by
  refine Finset.card_bij' (fun z _ => conj z) (fun z _ => conj z) ?hi ?hj ?li ?ri
  case hi =>
    intro z hz
    rw [Finset.mem_filter, Finset.mem_image] at hz ⊢
    obtain ⟨⟨l, _, rfl⟩, h⟩ := hz
    obtain ⟨l', hl'⟩ := hconj l
    exact ⟨⟨l', Finset.mem_univ _, hl'⟩, by rw [Complex.conj_im]; linarith⟩
  case hj =>
    intro z hz
    rw [Finset.mem_filter, Finset.mem_image] at hz ⊢
    obtain ⟨⟨l, _, rfl⟩, h⟩ := hz
    obtain ⟨l', hl'⟩ := hconj l
    exact ⟨⟨l', Finset.mem_univ _, hl'⟩, by rw [Complex.conj_im]; linarith⟩
  case li => intro z _; simp
  case ri => intro z _; simp

lemma card_split (hconj : ∀ l, ∃ l', f l' = conj (f l)) :
    (Finset.univ.image f).card =
      ((Finset.univ.image f).filter (fun z => z.im = 0)).card +
        2 * ((Finset.univ.image f).filter (fun z => 0 < z.im)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.image f)
    (fun z : ℂ => z.im = 0)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.image f).filter (fun z : ℂ => ¬ z.im = 0)) (fun z : ℂ => 0 < z.im)
  have e1 : ((Finset.univ.image f).filter (fun z : ℂ => ¬ z.im = 0)).filter (fun z => 0 < z.im) =
      (Finset.univ.image f).filter (fun z => 0 < z.im) := by
    rw [Finset.filter_filter]; congr 1; ext z; constructor
    · exact fun h => h.2
    · exact fun h => ⟨ne_of_gt h, h⟩
  have e2 : ((Finset.univ.image f).filter (fun z : ℂ => ¬ z.im = 0)).filter
      (fun z => ¬ 0 < z.im) = (Finset.univ.image f).filter (fun z => z.im < 0) := by
    rw [Finset.filter_filter]; congr 1; ext z; constructor
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.mp h2) h1
    · intro h; exact ⟨ne_of_lt h, not_lt.mpr h.le⟩
  rw [e1, e2, card_lower f hconj] at h2
  omega

lemma sigNeg_le (hconj : ∀ l, ∃ l', f l' = conj (f l)) (hH : ∀ i j, (H i j : ℂ) = ∑ l, f l ^ ((i : ℕ) + (j : ℕ))) :
    sigNeg (Matrix.toQuadraticForm' H) ≤
      ((Finset.univ.image f).filter (fun z => 0 < z.im)).card := by
  set Zp := (Finset.univ.image f).filter (fun z => 0 < z.im)
  have hK := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Matrix.toQuadraticForm' H)
    (V := LinearMap.ker (Lim (m := m) Zp)) (by
      intro v hv
      rw [mem_ker_Lim] at hv
      have hi := im_vanish f hconj v hv
      rw [neg_apply, form_eq f H hH v, neg_nonpos]
      apply Finset.sum_nonneg; intro l _
      rw [hi l]; nlinarith [sq_nonneg (evL (f l) v).re])
  have hk := finrank_ker_ge (Lim (m := m) Zp)
  rw [sigPos_neg] at hK
  simp only [Module.finrank_fin_fun, Fintype.card_coe] at hK hk
  omega

lemma sigPos_ge (hconj : ∀ l, ∃ l', f l' = conj (f l)) (hH : ∀ i j, (H i j : ℂ) = ∑ l, f l ^ ((i : ℕ) + (j : ℕ))) :
    ((Finset.univ.image f).filter (fun z => z.im = 0)).card +
        ((Finset.univ.image f).filter (fun z => 0 < z.im)).card ≤
      sigPos (Matrix.toQuadraticForm' H) := by
  have hsplit := card_split f hconj
  have hNm : (Finset.univ.image f).card ≤ m := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hdim := finrank_inf_ker (Pi.spanSubset ℝ {i : Fin m | (i : ℕ) < (Finset.univ.image f).card})
    (Lim (m := m) ((Finset.univ.image f).filter (fun z => 0 < z.im)))
  rw [finrank_trunc hNm, Fintype.card_coe] at hdim
  set Z := Finset.univ.image f
  set Zp := Z.filter (fun z => 0 < z.im)
  set U := Pi.spanSubset ℝ {i : Fin m | (i : ℕ) < Z.card} ⊓ LinearMap.ker (Lim (m := m) Zp)
  have hpos : (QuadraticMap.restrict (Matrix.toQuadraticForm' H) U).PosDef := by
    intro x hx
    obtain ⟨v, hv⟩ := x
    have hv1 : v ∈ Pi.spanSubset ℝ {i : Fin m | (i : ℕ) < Z.card} := hv.1
    have hv2 : v ∈ LinearMap.ker (Lim (m := m) Zp) := hv.2
    rw [Pi.mem_spanSubset_iff] at hv1
    rw [mem_ker_Lim] at hv2
    have hi := im_vanish f hconj v hv2
    rw [QuadraticMap.restrict_apply, form_eq f H hH v]
    simp only [hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    by_contra hle
    push Not at hle
    have hz : ∀ l ∈ Finset.univ, (evL (f l) v).re ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp
        (le_antisymm hle (Finset.sum_nonneg (fun l _ => sq_nonneg _)))
    have hv0 : v = 0 := by
      apply eq_zero_of_vanish v (N := Z.card) (fun i hi' => hv1 i (by simp; omega)) Z rfl
      intro z hz'
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz'
      exact Complex.ext (by simpa using hz l (Finset.mem_univ _)) (by simpa using hi l)
    exact hx (by simp [hv0])
  have := le_sigPos_of_posDef _ hpos
  omega

lemma sigPos_le_of_noreal (hconj : ∀ l, ∃ l', f l' = conj (f l)) (hH : ∀ i j, (H i j : ℂ) = ∑ l, f l ^ ((i : ℕ) + (j : ℕ))) (hnr : ∀ l, (f l).im ≠ 0) :
    sigPos (Matrix.toQuadraticForm' H) ≤
      ((Finset.univ.image f).filter (fun z => 0 < z.im)).card := by
  set Zp := (Finset.univ.image f).filter (fun z => 0 < z.im)
  have hK := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Matrix.toQuadraticForm' H)
    (V := LinearMap.ker (Lre (m := m) Zp)) (by
      intro v hv
      rw [mem_ker_Lre] at hv
      have hr := re_vanish f hconj hnr v hv
      rw [form_eq f H hH v]
      apply Finset.sum_nonpos; intro l _
      rw [hr l]; nlinarith [sq_nonneg (evL (f l) v).im])
  have hk := finrank_ker_ge (Lre (m := m) Zp)
  simp only [Module.finrank_fin_fun, Fintype.card_coe] at hK hk
  omega

lemma sigNeg_ge_of_noreal (hconj : ∀ l, ∃ l', f l' = conj (f l)) (hH : ∀ i j, (H i j : ℂ) = ∑ l, f l ^ ((i : ℕ) + (j : ℕ))) (hnr : ∀ l, (f l).im ≠ 0) :
    ((Finset.univ.image f).filter (fun z => 0 < z.im)).card ≤
      sigNeg (Matrix.toQuadraticForm' H) := by
  have hsplit := card_split f hconj
  have hNm : (Finset.univ.image f).card ≤ m := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hdim := finrank_inf_ker (Pi.spanSubset ℝ {i : Fin m | (i : ℕ) < (Finset.univ.image f).card})
    (Lre (m := m) ((Finset.univ.image f).filter (fun z => 0 < z.im)))
  rw [finrank_trunc hNm, Fintype.card_coe] at hdim
  set Z := Finset.univ.image f
  set Zp := Z.filter (fun z => 0 < z.im)
  set U := Pi.spanSubset ℝ {i : Fin m | (i : ℕ) < Z.card} ⊓ LinearMap.ker (Lre (m := m) Zp)
  have hr0 : (Z.filter (fun z => z.im = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz
    exact hnr l
  have hpos : (QuadraticMap.restrict (-Matrix.toQuadraticForm' H) U).PosDef := by
    intro x hx
    obtain ⟨v, hv⟩ := x
    have hv1 : v ∈ Pi.spanSubset ℝ {i : Fin m | (i : ℕ) < Z.card} := hv.1
    have hv2 : v ∈ LinearMap.ker (Lre (m := m) Zp) := hv.2
    rw [Pi.mem_spanSubset_iff] at hv1
    rw [mem_ker_Lre] at hv2
    have hr := re_vanish f hconj hnr v hv2
    rw [QuadraticMap.restrict_apply, neg_apply, form_eq f H hH v]
    simp only [hr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      Finset.sum_neg_distrib, neg_neg]
    by_contra hle
    push Not at hle
    have hz : ∀ l ∈ Finset.univ, (evL (f l) v).im ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp
        (le_antisymm hle (Finset.sum_nonneg (fun l _ => sq_nonneg _)))
    have hv0 : v = 0 := by
      apply eq_zero_of_vanish v (N := Z.card) (fun i hi' => hv1 i (by simp; omega)) Z rfl
      intro z hz'
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz'
      exact Complex.ext (by simpa using hr l) (by simpa using hz l (Finset.mem_univ _))
    exact hx (by simp [hv0])
  have := le_sigPos_of_posDef _ hpos
  rw [sigPos_neg] at this
  omega

/-- **Hermite's criterion**, in the form used here: the polynomial with roots `f` has a real root
iff the Hermite form has more positive than negative squares. -/
lemma hermite_iff (hconj : ∀ l, ∃ l', f l' = conj (f l)) (hH : ∀ i j, (H i j : ℂ) = ∑ l, f l ^ ((i : ℕ) + (j : ℕ))) :
    (∃ l, (f l).im = 0) ↔ sigNeg (Matrix.toQuadraticForm' H) < sigPos (Matrix.toQuadraticForm' H) := by
  constructor
  · rintro ⟨l, hl⟩
    have h1 := sigNeg_le f H hconj hH
    have h2 := sigPos_ge f H hconj hH
    have h3 : 0 < ((Finset.univ.image f).filter (fun z => z.im = 0)).card := by
      apply Finset.card_pos.mpr
      exact ⟨f l, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hl⟩⟩
    omega
  · intro h
    by_contra hnr
    push Not at hnr
    have h1 := sigPos_le_of_noreal f H hconj hH hnr
    have h2 := sigNeg_ge_of_noreal f H hconj hH hnr
    omega

end Hermite

/-! ## Part E: degrees over `MvPolynomial`, the per-point criterion, and the assembly -/

/-- all coefficients of `p` have total degree at most `e` -/
def CD {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) (e : ℕ) : Prop :=
  ∀ l, (p.coeff l).totalDegree ≤ e

lemma CD_mul {n : ℕ} {p q : Polynomial (MvPolynomial (Fin n) ℝ)} {a b : ℕ} (hp : CD p a)
    (hq : CD q b) : CD (p * q) (a + b) := by
  intro l
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

lemma CD_one {n : ℕ} : CD (1 : Polynomial (MvPolynomial (Fin n) ℝ)) 0 := by
  intro l
  rw [coeff_one]
  split_ifs
  · exact (MvPolynomial.totalDegree_one).le
  · simp

lemma CD_prod {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Polynomial (MvPolynomial (Fin n) ℝ))
    (e : ℕ) (h : ∀ i ∈ s, CD (g i) e) : CD (∏ i ∈ s, g i) (s.card * e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CD_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := CD_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    intro l
    calc _ ≤ e + s.card * e := this l
      _ = (s.card + 1) * e := by ring

lemma CD_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Polynomial (MvPolynomial (Fin n) ℝ))
    (e : ℕ) (h : ∀ i ∈ s, CD (g i) e) : CD (∑ i ∈ s, g i) e := by
  intro l
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi l)

lemma CD_units_smul {n : ℕ} (u : ℤˣ) {p : Polynomial (MvPolynomial (Fin n) ℝ)} {e : ℕ}
    (h : CD p e) : CD (u • p) e := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · intro l
    rw [Units.neg_smul, one_smul, coeff_neg, MvPolynomial.totalDegree_neg]
    exact h l

lemma CD_charmatrix {n m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) (E : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ E) (i j : Fin m) : CD (Matrix.charmatrix M i j) E := by
  intro l
  rw [Matrix.charmatrix_apply, coeff_sub]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [Matrix.diagonal_apply]
    split_ifs
    · rw [coeff_X]
      split_ifs
      · simp
      · simp
    · simp
  · rw [coeff_C]
    split_ifs
    · exact hM i j
    · simp

lemma CD_charpoly {n m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) (E : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ E) : CD M.charpoly (m * E) := by
  rw [Matrix.charpoly, Matrix.det_apply]
  apply CD_sum
  intro σ _
  apply CD_units_smul
  have := CD_prod Finset.univ (fun i => Matrix.charmatrix M (σ i) i) E
    (fun i _ => CD_charmatrix M E hM (σ i) i)
  simpa using this

lemma totalDegree_natCast' {n : ℕ} (k : ℕ) : ((k : MvPolynomial (Fin n) ℝ)).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C (σ := Fin n) (R := ℝ)), MvPolynomial.totalDegree_C]

lemma newt_deg {n m : ℕ} (c : ℕ → MvPolynomial (Fin n) ℝ) (D : ℕ)
    (hc : ∀ j, (c j).totalDegree ≤ j * D) : ∀ k, (newt c m k).totalDegree ≤ k * D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · rw [newt_zero, totalDegree_natCast']; exact Nat.zero_le _
  · rw [newt_succ]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_neg, totalDegree_natCast', zero_add]
      exact hc _
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
      rw [Finset.mem_range] at hj
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := hc (j + 1)
      have h2 := ih (k - j) (by omega)
      calc _ ≤ (j + 1) * D + (k - j) * D := add_le_add h1 h2
        _ = (j + 1 + (k - j)) * D := by ring
        _ = (k + 1) * D := by congr 1; omega

/-! ### The per-point criterion -/

/-- coefficients `c 1, c 2, ...` of the monic rescaling of `F` (degree `m`, leading coeff `lc`) -/
noncomputable def cF (F : ℝ[X]) (m : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ m then F.coeff (m - j) * F.coeff m ^ (j - 1) else 0

/-- the monic rescaling `Q(T) = T^m + Σ_{i<m} F_i lc^(m-1-i) T^i`, so `Q (lc t) = lc^(m-1) F t` -/
noncomputable def resc (F : ℝ[X]) (m : ℕ) : ℝ[X] :=
  X ^ m + ∑ i ∈ Finset.range m, C (F.coeff i * F.coeff m ^ (m - 1 - i)) * X ^ i

lemma resc_coeff (F : ℝ[X]) (m l : ℕ) :
    (resc F m).coeff l =
      if l = m then 1 else if l < m then F.coeff l * F.coeff m ^ (m - 1 - l) else 0 := by
  rw [resc, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : l = m
  · subst h1; simp
  · by_cases h2 : l < m
    · simp [h1, h2]
    · simp [h1, h2]

lemma resc_natDegree (F : ℝ[X]) (m : ℕ) : (resc F m).natDegree = m := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro l hl
    rw [resc_coeff, if_neg (by omega), if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [resc_coeff, if_pos rfl]
    exact one_ne_zero

lemma resc_monic (F : ℝ[X]) (m : ℕ) : (resc F m).Monic := by
  rw [Monic, leadingCoeff, resc_natDegree, resc_coeff, if_pos rfl]

lemma resc_eval (F : ℝ[X]) (m : ℕ) (hm : F.natDegree = m) (hm1 : 1 ≤ m) (t : ℝ) :
    (resc F m).eval (F.coeff m * t) = F.coeff m ^ (m - 1) * F.eval t := by
  rw [eval_eq_sum_range, eval_eq_sum_range, resc_natDegree, hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [resc_coeff]
  by_cases h1 : i = m
  · subst h1
    rw [if_pos rfl, mul_pow, one_mul]
    rw [show F.coeff i ^ i = F.coeff i ^ (i - 1) * F.coeff i by
      rw [← pow_succ]; congr 1; omega]
    ring
  · rw [if_neg h1, if_pos (by omega), mul_pow]
    rw [show F.coeff m ^ (m - 1) = F.coeff m ^ (m - 1 - i) * F.coeff m ^ i by
      rw [← pow_add]; congr 1; omega]
    ring

lemma resc_root_iff (F : ℝ[X]) (m : ℕ) (hm : F.natDegree = m) (hm1 : 1 ≤ m) (hF : F ≠ 0) :
    (∃ t, F.eval t = 0) ↔ (∃ s, (resc F m).eval s = 0) := by
  have hlc : F.coeff m ≠ 0 := by
    rw [← hm]; exact leadingCoeff_ne_zero.mpr hF
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨F.coeff m * t, by rw [resc_eval F m hm hm1, ht, mul_zero]⟩
  · rintro ⟨s, hs⟩
    refine ⟨s / F.coeff m, ?_⟩
    have := resc_eval F m hm hm1 (s / F.coeff m)
    rw [mul_div_cancel₀ _ hlc, hs] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h (pow_ne_zero _ hlc)
    · exact h

lemma real_root_iff_im {Q : ℝ[X]} (hQ : Q.Monic) {m : ℕ} (f : Fin m → ℂ)
    (hf : Finset.univ.val.map f = (Q.map (algebraMap ℝ ℂ)).roots) :
    (∃ s : ℝ, Q.eval s = 0) ↔ ∃ l, (f l).im = 0 := by
  have hQc : Q.map (algebraMap ℝ ℂ) ≠ 0 := (hQ.map _).ne_zero
  have hev : ∀ t : ℝ, (Q.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((Q.eval t : ℝ) : ℂ) := by
    intro t
    rw [eval_map_algebraMap, ← Complex.coe_algebraMap, aeval_algebraMap_apply,
      coe_aeval_eq_eval]
  constructor
  · rintro ⟨s, hs⟩
    have hmem : (s : ℂ) ∈ (Q.map (algebraMap ℝ ℂ)).roots := by
      rw [mem_roots hQc, IsRoot, hev, hs, Complex.ofReal_zero]
    rw [← hf, Multiset.mem_map] at hmem
    obtain ⟨l, _, hl⟩ := hmem
    exact ⟨l, by rw [hl, Complex.ofReal_im]⟩
  · rintro ⟨l, hl⟩
    have hmem : f l ∈ (Q.map (algebraMap ℝ ℂ)).roots := by
      rw [← hf]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    have hz : f l = ((f l).re : ℂ) := Complex.ext rfl (by simp [hl])
    refine ⟨(f l).re, ?_⟩
    have := (mem_roots hQc).mp hmem
    rw [IsRoot, hz, hev] at this
    exact_mod_cast this

lemma roots_conj {Q : ℝ[X]} (hQ : Q.Monic) {m : ℕ} (f : Fin m → ℂ)
    (hf : Finset.univ.val.map f = (Q.map (algebraMap ℝ ℂ)).roots) :
    ∀ l, ∃ l', f l' = conj (f l) := by
  have hQc : Q.map (algebraMap ℝ ℂ) ≠ 0 := (hQ.map _).ne_zero
  intro l
  have hmem : f l ∈ (Q.map (algebraMap ℝ ℂ)).roots := by
    rw [← hf]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have h0 := (mem_roots hQc).mp hmem
  have hc : conj (f l) ∈ (Q.map (algebraMap ℝ ℂ)).roots := by
    rw [mem_roots hQc, IsRoot]
    rw [IsRoot, eval_map_algebraMap] at h0
    rw [eval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply Complex.conjAe (f l) Q
    rw [Complex.conjAe_coe] at this
    rw [this, h0, map_zero]
  rw [← hf, Multiset.mem_map] at hc
  obtain ⟨l', _, hl'⟩ := hc
  exact ⟨l', hl'⟩

/-- the per-point criterion: `F` (degree `m ≥ 1`) has a real root iff the characteristic
polynomial of the Hermite matrix of its monic rescaling has more sign variations than its
reflection `χ(-X)` -/
lemma crit (F : ℝ[X]) (hF : F ≠ 0) (m : ℕ) (hm : F.natDegree = m) (hm1 : 1 ≤ m) :
    (∃ t, F.eval t = 0) ↔
      ((Matrix.of fun i j : Fin m => newt (cF F m) m ((i : ℕ) + (j : ℕ))).charpoly.comp
          (-X)).signVariations <
        (Matrix.of fun i j : Fin m => newt (cF F m) m ((i : ℕ) + (j : ℕ))).charpoly.signVariations := by
  set Hr : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m => newt (cF F m) m ((i : ℕ) + (j : ℕ))
  have hQ := resc_monic F m
  have hQd := resc_natDegree F m
  have hcard : Multiset.card ((resc F m).map (algebraMap ℝ ℂ)).roots = m := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits _), natDegree_map, hQd]
  obtain ⟨f, hf⟩ := exists_fin_map _ m hcard
  have hconj := roots_conj hQ f hf
  have hc : ∀ j, 1 ≤ j → ((Complex.ofRealHom ∘ cF F m) j) =
      (-1) ^ j * (Finset.univ.val.map f).esymm j := by
    intro j hj
    by_cases hjm : j ≤ m
    · rw [← vieta_monic hQ hQd f hf j hj hjm, Function.comp_apply, Complex.ofRealHom_eq_coe,
        cF, resc_coeff, if_neg (by omega), if_pos hjm, if_neg (by omega), if_pos (by omega)]
      congr 3
      omega
    · rw [esymm_eq_zero_of_lt f j (by omega), mul_zero, Function.comp_apply, cF,
        if_neg (by omega), if_neg hjm, map_zero]
  have hH : ∀ i j : Fin m, (Hr i j : ℂ) = ∑ l, f l ^ ((i : ℕ) + (j : ℕ)) := by
    intro i j
    rw [← newt_eq_psum f _ hc, ← newt_map Complex.ofRealHom]
    rfl
  have hHerm : Hr.IsHermitian := by
    ext i j
    simp [Hr, Matrix.conjTranspose_apply, add_comm]
  have hherm := hermite_iff f Hr hconj hH
  obtain ⟨hpos, hneg⟩ := sig_eq_countP Hr hHerm
  have hchi0 : Hr.charpoly ≠ 0 := (Matrix.charpoly_monic Hr).ne_zero
  have hsplit : Multiset.card Hr.charpoly.roots = Hr.charpoly.natDegree :=
    splits_iff_card_roots.mp hHerm.splits_charpoly
  obtain ⟨d1, d2⟩ := descartes_exact Hr.charpoly hchi0 hsplit
  rw [resc_root_iff F m hm hm1 hF, real_root_iff_im hQ f hf, hherm, hpos, hneg, d1, d2]

/-! ### Assembly -/

lemma eval_snoc_eq {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval (Fin.snoc x t : Fin (n + 1) → ℝ) p =
      MvPolynomial.eval (Fin.cons t x : Fin (n + 1) → ℝ)
        (MvPolynomial.rename (finRotate (n + 1)) p) := by
  rw [MvPolynomial.eval_rename, Fin.snoc_eq_cons_rotate]
  rfl

theorem main_proof : ∀ (n s d : ℕ) (f : Fin s → MvPolynomial (Fin (n + 1)) ℝ),
    (∀ i, (f i).totalDegree ≤ d) →
    ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin n) ℝ) (good : Finset (Fin k → SignType)),
      (∀ j, (p j).totalDegree ≤ 16 * d ^ 3) ∧
      ∀ x : Fin n → ℝ,
        (∃ t : ℝ, ∀ i, MvPolynomial.eval (Fin.snoc x t : Fin (n + 1) → ℝ) (f i) = 0) ↔
          (fun j => SignType.sign (MvPolynomial.eval x (p j))) ∈ good := by
  intro n s d f hf
  classical
  set D := 2 * d with hD
  -- the sum of squares, with the last variable moved to the front
  set g : MvPolynomial (Fin (n + 1)) ℝ :=
    ∑ i, (MvPolynomial.rename (finRotate (n + 1)) (f i)) ^ 2 with hg
  set G := MvPolynomial.finSuccEquiv ℝ n g with hG
  have hgdeg : g.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    calc ((MvPolynomial.rename (finRotate (n + 1))) (f i) ^ 2).totalDegree
        ≤ 2 * ((MvPolynomial.rename (finRotate (n + 1))) (f i)).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ 2 * d := Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_rename_le _ _).trans (hf i))
      _ = D := hD.symm
  have hadeg : ∀ j, (G.coeff j).totalDegree ≤ D := by
    intro j
    by_cases h : G.coeff j = 0
    · rw [h, MvPolynomial.totalDegree_zero]; omega
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g j h
      rw [← hG] at this
      omega
  have hazero : ∀ j, D < j → G.coeff j = 0 := by
    intro j hj
    by_contra h
    have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g j h
    omega
  -- membership in the projection, through the univariate polynomial `F x`
  have hmem : ∀ x : Fin n → ℝ,
      (∃ t : ℝ, ∀ i, MvPolynomial.eval (Fin.snoc x t : Fin (n + 1) → ℝ) (f i) = 0) ↔
        ∃ t : ℝ, (G.map (MvPolynomial.eval x)).eval t = 0 := by
    intro x
    have key : ∀ t : ℝ, (G.map (MvPolynomial.eval x)).eval t =
        ∑ i, (MvPolynomial.eval (Fin.snoc x t : Fin (n + 1) → ℝ) (f i)) ^ 2 := by
      intro t
      rw [hG, ← MvPolynomial.eval_eq_eval_mv_eval', hg, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_pow, eval_snoc_eq]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [key]; simp [ht]⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, fun i => ?_⟩
      rw [key] at ht
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp ht i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  -- the polynomial-level Hermite matrices
  let cm : ℕ → ℕ → MvPolynomial (Fin n) ℝ := fun m j =>
    if j = 0 then 1 else if j ≤ m then G.coeff (m - j) * G.coeff m ^ (j - 1) else 0
  let Hm : (m : ℕ) → Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ) := fun m =>
    Matrix.of fun i j : Fin m => newt (cm m) m ((i : ℕ) + (j : ℕ))
  have hcmdeg : ∀ m j, (cm m j).totalDegree ≤ j * D := by
    intro m j
    simp only [cm]
    split_ifs with h1 h2
    · simp
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (add_le_add (hadeg _) ((MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hadeg _)))).trans ?_
      apply le_of_eq
      calc D + (j - 1) * D = (1 + (j - 1)) * D := by ring
        _ = j * D := by congr 1; omega
    · simp
  have hHdeg : ∀ m (i j : Fin m), ((Hm m) i j).totalDegree ≤ 2 * m * D := by
    intro m i j
    refine (newt_deg (cm m) D (hcmdeg m) _).trans ?_
    have hi := i.isLt
    have hj := j.isLt
    calc ((i : ℕ) + (j : ℕ)) * D ≤ (2 * m) * D := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * m * D := rfl
  -- the sign polynomials
  let I := Fin (D + 1) ⊕ (Fin (D + 1) × Fin (D + 2))
  let P : I → MvPolynomial (Fin n) ℝ :=
    Sum.elim (fun j => G.coeff j) (fun ml => ((Hm ml.1).charpoly).coeff ml.2)
  have hPdeg : ∀ ι, (P ι).totalDegree ≤ 16 * d ^ 3 := by
    intro ι
    rcases ι with j | ⟨m, l⟩
    · refine (hadeg j).trans ?_
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp [hD]
      · have : d ≤ d ^ 3 := Nat.le_self_pow (by norm_num) d
        omega
    · have h1 := CD_charpoly (Hm m) (2 * m * D) (hHdeg m) l
      refine h1.trans ?_
      have hm : (m : ℕ) ≤ D := by have := m.isLt; omega
      calc (m : ℕ) * (2 * m * D) ≤ D * (2 * D * D) := by
            apply Nat.mul_le_mul hm
            apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) le_rfl
        _ = 16 * d ^ 3 := by rw [hD]; ring
  -- the evaluated matrices are the per-point Hermite matrices
  have hHeval : ∀ (x : Fin n → ℝ) (m : ℕ), (G.map (MvPolynomial.eval x)).natDegree = m →
      (Hm m).map (MvPolynomial.eval x) =
        Matrix.of fun i j : Fin m => newt (cF (G.map (MvPolynomial.eval x)) m) m
          ((i : ℕ) + (j : ℕ)) := by
    intro x m _
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Hm]
    rw [newt_map]
    congr 1
    funext j'
    simp only [Function.comp_apply, cm, cF, coeff_map]
    split_ifs <;> simp
  -- invariance: the sign vector of `P` decides membership
  have hinv : ∀ x y : Fin n → ℝ,
      (∀ ι, SignType.sign (MvPolynomial.eval y (P ι)) = SignType.sign (MvPolynomial.eval x (P ι))) →
      (∃ t, (G.map (MvPolynomial.eval y)).eval t = 0) →
      (∃ t, (G.map (MvPolynomial.eval x)).eval t = 0) := by
    intro x y hsign hy
    set Fx := G.map (MvPolynomial.eval x) with hFx
    set Fy := G.map (MvPolynomial.eval y) with hFy
    have hco : ∀ j, SignType.sign (Fy.coeff j) = SignType.sign (Fx.coeff j) := by
      intro j
      rw [hFx, hFy, coeff_map, coeff_map]
      by_cases hj : j ≤ D
      · exact hsign (Sum.inl ⟨j, by omega⟩)
      · rw [hazero j (by omega)]; simp
    have hsupp : Fy.support = Fx.support := by
      ext l
      simp only [mem_support_iff, ne_eq]
      rw [← sign_eq_zero_iff, hco l, sign_eq_zero_iff]
    have hnd : Fy.natDegree = Fx.natDegree := by
      simp only [natDegree, degree, hsupp]
    by_cases hx0 : Fx = 0
    · exact ⟨0, by rw [hx0, eval_zero]⟩
    have hy0 : Fy ≠ 0 := by
      intro h
      apply hx0
      rw [← support_eq_empty, ← hsupp, h, support_zero]
    set m := Fx.natDegree with hm
    have hmD : m ≤ D := by
      rw [hm, natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [hFx, coeff_map, hazero l hl, map_zero]
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · exfalso
      obtain ⟨t, ht⟩ := hy
      have hc : Fy = C (Fy.coeff 0) := eq_C_of_natDegree_eq_zero (by rw [hnd]; exact hm0)
      rw [hc, eval_C] at ht
      have : Fy.leadingCoeff = 0 := by
        rw [leadingCoeff, hnd, hm0]; exact ht
      exact hy0 (leadingCoeff_eq_zero.mp this)
    have hcx := crit Fx hx0 m rfl hm1
    have hcy := crit Fy hy0 m (by rw [hnd]) hm1
    rw [← hHeval x m rfl, Matrix.charpoly_map] at hcx
    rw [← hHeval y m (by rw [hnd]), Matrix.charpoly_map] at hcy
    have hcoef : ∀ l, SignType.sign (((Hm m).charpoly.map (MvPolynomial.eval y)).coeff l) =
        SignType.sign (((Hm m).charpoly.map (MvPolynomial.eval x)).coeff l) := by
      intro l
      rw [coeff_map, coeff_map]
      by_cases hl : l ≤ D + 1
      · exact hsign (Sum.inr (⟨m, by omega⟩, ⟨l, by omega⟩))
      · have hdeg : (Hm m).charpoly.natDegree = m := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have hv1 := signVariations_congr hcoef
    have hv2 : (((Hm m).charpoly.map (MvPolynomial.eval y)).comp (-X)).signVariations =
        (((Hm m).charpoly.map (MvPolynomial.eval x)).comp (-X)).signVariations := by
      apply signVariations_congr
      intro l
      rw [coeff_comp_negX, coeff_comp_negX, sign_mul, sign_mul, hcoef l]
    rw [hcx, ← hv1, ← hv2, ← hcy]
    exact hy
  -- the final description
  let e := Fintype.equivFin I
  let p : Fin (Fintype.card I) → MvPolynomial (Fin n) ℝ := fun j => P (e.symm j)
  let sv : (Fin n → ℝ) → (Fin (Fintype.card I) → SignType) :=
    fun x j => SignType.sign (MvPolynomial.eval x (p j))
  refine ⟨Fintype.card I, p,
    Finset.univ.filter (fun σ => ∃ y, (∃ t, (G.map (MvPolynomial.eval y)).eval t = 0) ∧
      sv y = σ), fun j => hPdeg _, ?_⟩
  intro x
  rw [hmem x]
  constructor
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩
  · intro hx
    obtain ⟨_, y, hy, hyx⟩ := Finset.mem_filter.mp hx
    apply hinv x y _ hy
    intro ι
    have := congrFun hyx (e ι)
    simpa [sv, p] using this

end OMA.S_mo_389148

theorem OMA.solution : type_of% @OMA.S_mo_389148.main := OMA.S_mo_389148.main_proof
