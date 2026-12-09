import OMAStatements.S_mo_472235
import Mathlib

-- Credit: @mjkang-estrella

open CategoryTheory Limits

namespace OMA.S_mo_472235

universe u v w

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {K L : CochainComplex C ℤ} [K.IsKProjective]

lemma liftDerived (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by
  let e := DerivedCategory.quotientCompQhIso C
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).surjective (e.hom.app K ≫ f ≫ e.inv.app L)
  let g' := (HomotopyCategory.quotient C (.up ℤ)).preimage g
  refine ⟨g', (cancel_epi (e.hom.app K)).mp ?_⟩
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality]
  simp [g', hg, e]

noncomputable def homotopyOfDerivedEq (f g : K ⟶ L)
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) : Homotopy f g := by
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).injective
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app L)).mp
  rw [DerivedCategory.quotientCompQhIso_hom_naturality,
    DerivedCategory.quotientCompQhIso_hom_naturality, h]

end Derived

section Algebra

open Polynomial

variable {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)

lemma root_nilpotent : x k n ^ n = 0 := by
  simpa only [map_pow, AdjoinRoot.mk_X] using
    (AdjoinRoot.mk_self (f := (Polynomial.X : Polynomial k) ^ n))

lemma root_socle (hn : 3 ≤ n) : x k n * b k n = 0 := by
  change x k n * x k n ^ (n - 1) = 0
  rw [← pow_succ', show n - 1 + 1 = n by omega, root_nilpotent]

noncomputable def residue (h : 3 ≤ n) : A k n →ₐ[k] k :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id k k) 0 (by
    simp [zero_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) h))])

lemma residue_mk (p : k[X]) :
    residue hn (AdjoinRoot.mk ((X : k[X]) ^ n) p) = p.coeff 0 := by
  simp [residue, AdjoinRoot.liftAlgHom_mk, eval₂_at_zero]

@[simp] lemma residue_root : residue hn (x k n) = 0 := by
  simp [residue]

@[simp] lemma residue_socle : residue hn (b k n) = 0 := by
  change residue hn (x k n ^ (n - 1)) = 0
  simp [zero_pow (show n - 1 ≠ 0 by omega)]

lemma splitConstant (r : A k n) : ∃ q : A k n,
    r = x k n * q + algebraMap k (A k n) (residue hn r) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨AdjoinRoot.mk _ p.divX, ?_⟩
  rw [residue_mk]
  simpa only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq] using
    congrArg (AdjoinRoot.mk ((X : k[X]) ^ n)) (X_mul_divX_add p).symm

lemma residue_eq_zero_iff (r : A k n) :
    residue hn r = 0 ↔ ∃ q : A k n, r = x k n * q := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := splitConstant hn r
    exact ⟨q, by simpa [h] using hq⟩
  · rintro ⟨q, rfl⟩
    simp

lemma socle_mul (r : A k n) :
    b k n * r = b k n * algebraMap k (A k n) (residue hn r) := by
  obtain ⟨q, hq⟩ := splitConstant hn r
  calc
    b k n * r = b k n * (x k n * q + algebraMap k (A k n) (residue hn r)) :=
      congrArg (b k n * ·) hq
    _ = _ := by simp [mul_add, ← mul_assoc, mul_comm (b k n) (x k n), root_socle hn]

noncomputable def truncCoeff (j : ℕ) : A k n →ₗ[k] k :=
  (lcoeff k j).comp (AdjoinRoot.modByMonicHom (monic_X_pow n))

lemma truncCoeff_mk (j : ℕ) (hj : j < n) (p : k[X]) :
    truncCoeff (n := n) j (AdjoinRoot.mk ((X : k[X]) ^ n) p) = p.coeff j := by
  change (AdjoinRoot.modByMonicHom (monic_X_pow n) (AdjoinRoot.mk _ p)).coeff j = _
  rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_sub_mul_div, coeff_sub,
    coeff_X_pow_mul', if_neg (by omega), sub_zero]

lemma truncCoeff_pow_mul (j e : ℕ) (hj : j < n) (r : A k n) :
    truncCoeff j (x k n ^ e * r) =
      if e ≤ j then truncCoeff (j - e) r else 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  change truncCoeff j (AdjoinRoot.root ((X : k[X]) ^ n) ^ e * AdjoinRoot.mk _ p) = _
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, truncCoeff_mk j hj, coeff_X_pow_mul']
  split_ifs with he
  · rw [truncCoeff_mk (j - e) (by omega)]
  · rfl

lemma truncCoeff_zero (r : A k n) : truncCoeff 0 r = residue hn r := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  rw [truncCoeff_mk 0 (by omega), residue_mk]

lemma truncCoeff_one_x (r : A k n) : truncCoeff 1 (x k n * r) = residue hn r := by
  simpa only [pow_one, if_pos (le_refl 1), Nat.sub_self, truncCoeff_zero hn] using
    truncCoeff_pow_mul 1 1 (by omega) r

lemma truncCoeff_one_b (hn : 3 ≤ n) (r : A k n) : truncCoeff 1 (b k n * r) = 0 := by
  change truncCoeff 1 (x k n ^ (n - 1) * r) = 0
  rw [truncCoeff_pow_mul 1 (n - 1) (by omega), if_neg (by omega)]

lemma truncCoeff_top_b (r : A k n) :
    truncCoeff (n - 1) (b k n * r) = residue hn r := by
  change truncCoeff (n - 1) (x k n ^ (n - 1) * r) = _
  rw [truncCoeff_pow_mul (n - 1) (n - 1) (by omega), if_pos le_rfl, Nat.sub_self,
    truncCoeff_zero hn]

lemma b_ne_zero (hn : 3 ≤ n) : b k n ≠ 0 := by
  intro h
  have hb := truncCoeff_top_b hn (1 : A k n)
  rw [h, zero_mul, map_zero, map_one] at hb
  exact zero_ne_one hb

lemma finiteA : FiniteDimensional k (A k n) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis' (monic_X_pow n)).basis

lemma finrankA : Module.finrank k (A k n) = n := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (monic_X_pow n)).basis]
  simp [AdjoinRoot.powerBasis']

end Algebra

section Complex

variable {k : Type u} [Field k] {n : ℕ} {hn : 3 ≤ n}

noncomputable abbrev freeTerm (k : Type u) [Field k] (n : ℕ) (j : ℤ) : ModuleCat.{u} (A k n) :=
  ModuleCat.of (A k n) (Fin (termRank j) → A k n)

noncomputable abbrev restrictK (k : Type u) [Field k] (n : ℕ) :=
  ModuleCat.restrictScalars.{u} (algebraMap k (A k n))

lemma rankOutside {j : ℤ} (hj : j < 0 ∨ 5 < j) : termRank j = 0 := by
  simp [termRank, show j ≠ 0 by omega, show j ≠ 5 by omega,
    show ¬(1 ≤ j ∧ j ≤ 4) by omega]

lemma isZeroOutside (a : k) (j : ℤ) (hj : j < 0 ∨ 5 < j) :
    IsZero ((P hn a).X j) := by
  change IsZero (freeTerm k n j)
  apply ModuleCat.isZero_of_iff_subsingleton.mpr
  have : IsEmpty (Fin (termRank j)) := by rw [rankOutside hj]; infer_instance
  infer_instance

noncomputable def termScalarEquiv (a : k) (j : ℤ) :
    ((restrictK k n).obj ((P hn a).X j)) ≃ₗ[k] (Fin (termRank j) → A k n) :=
  { Equiv.refl (Fin (termRank j) → A k n) with
    map_add' := fun _ _ => rfl
    map_smul' := fun r m => by
      change (show Fin (termRank j) → A k n from r • m) = (r •
        (show Fin (termRank j) → A k n from m))
      rw [ModuleCat.restrictScalars.smul_def]
      funext i
      exact (Algebra.smul_def _ _).symm }

lemma finiteTerm (a : k) (j : ℤ) :
    FiniteDimensional k ((restrictK k n).obj ((P hn a).X j)) := by
  let := finiteA (k := k) (n := n)
  exact Module.Finite.of_injective (termScalarEquiv (hn := hn) a j).toLinearMap
    (termScalarEquiv (hn := hn) a j).injective

instance projectiveTerm (a : k) (j : ℤ) : Projective ((P hn a).X j) := by
  change Projective (freeTerm k n j)
  exact ModuleCat.projective_of_free (Pi.basisFun (A k n) (Fin (termRank j)))

instance familyKProjective (a : k) : (P hn a).IsKProjective := by
  let : (P hn a).IsStrictlyLE 5 := ((P hn a).isStrictlyLE_iff 5).mpr
    (fun j hj => isZeroOutside a j (Or.inr hj))
  exact CochainComplex.isKProjective_of_projective (P hn a) 5

lemma dAdjacent (a : k) (j : ℤ) : (P hn a).d j (j + 1) =
    ModuleCat.ofHom (Matrix.toLin' (differentialMatrix (n := n) a j)) :=
  by
    change CochainComplex.of.d (fun i => freeTerm k n i)
      (fun i => ModuleCat.ofHom (Matrix.toLin' (differentialMatrix (n := n) a i))) j (j + 1) = _
    exact CochainComplex.of_d _ _ _

noncomputable def homMatrix {i j : ℤ} (f : freeTerm k n i ⟶ freeTerm k n j) :
    Matrix (Fin (termRank j)) (Fin (termRank i)) (A k n) :=
  LinearMap.toMatrix' f.hom

lemma homMatrix_injective {i j : ℤ} :
    Function.Injective (homMatrix (k := k) (n := n) (i := i) (j := j)) :=
  fun _ _ h => ModuleCat.hom_ext (LinearMap.toMatrix'.injective h)

@[simp] lemma homMatrix_ofHom {i j : ℤ}
    (M : Matrix (Fin (termRank j)) (Fin (termRank i)) (A k n)) :
    homMatrix (ModuleCat.ofHom (Matrix.toLin' M)) = M :=
  LinearMap.toMatrix'_toLin' M

@[simp] lemma homMatrix_id (j : ℤ) :
    homMatrix (𝟙 (freeTerm k n j)) = 1 :=
  LinearMap.toMatrix'_id

@[simp] lemma homMatrix_zero (i j : ℤ) :
    homMatrix (0 : freeTerm k n i ⟶ freeTerm k n j) = 0 :=
  map_zero LinearMap.toMatrix'

@[simp] lemma homMatrix_comp {i j l : ℤ}
    (f : freeTerm k n i ⟶ freeTerm k n j) (g : freeTerm k n j ⟶ freeTerm k n l) :
    homMatrix (f ≫ g) = homMatrix g * homMatrix f :=
  LinearMap.toMatrix'_comp g.hom f.hom

@[simp] lemma homMatrix_add {i j : ℤ} (f g : freeTerm k n i ⟶ freeTerm k n j) :
    homMatrix (f + g) = homMatrix f + homMatrix g :=
  map_add LinearMap.toMatrix' _ _

@[simp] lemma homMatrix_sub {i j : ℤ} (f g : freeTerm k n i ⟶ freeTerm k n j) :
    homMatrix (f - g) = homMatrix f - homMatrix g :=
  map_sub LinearMap.toMatrix' _ _

noncomputable abbrev degreeMatrix {a c : k} (f : P hn a ⟶ P hn c) (j : ℤ) :
    Matrix (Fin (termRank j)) (Fin (termRank j)) (A k n) :=
  homMatrix (i := j) (j := j) (f.f j)

lemma degreeMatrix_comm {a c : k} (f : P hn a ⟶ P hn c) (j : ℤ) :
    (degreeMatrix f (j + 1) * differentialMatrix a j :
      Matrix (Fin (termRank (j + 1))) (Fin (termRank j)) (A k n)) =
      differentialMatrix c j * degreeMatrix f j := by
  let gj : freeTerm k n j ⟶ freeTerm k n j := f.f j
  let gnext : freeTerm k n (j + 1) ⟶ freeTerm k n (j + 1) := f.f (j + 1)
  have eq : ModuleCat.ofHom (Matrix.toLin' (differentialMatrix (n := n) a j)) ≫ gnext =
      gj ≫ ModuleCat.ofHom (Matrix.toLin' (differentialMatrix (n := n) c j)) := by
    have h := (f.comm j (j + 1)).symm
    rw [dAdjacent, dAdjacent] at h
    exact h
  have h := congrArg (homMatrix (k := k) (n := n) (i := j) (j := j + 1)) eq
  simp only [homMatrix_comp, homMatrix_ofHom] at h
  exact h

end Complex

section Rigidity

variable {k : Type u} [Field k] {n : ℕ} {hn : 3 ≤ n}

noncomputable def scalarOf {a c : k} (f : P hn a ⟶ P hn c) : k :=
  residue hn (degreeMatrix f 0 ⟨0, by decide⟩ ⟨0, by decide⟩)

lemma degreeMatrix_residues {a c : k} (f : P hn a ⟶ P hn c) :
    (∀ j (i : Fin (termRank j)), residue hn (degreeMatrix f j i i) = scalarOf f) ∧
    (∀ j (i l : Fin (termRank j)), l < i → residue hn (degreeMatrix f j i l) = 0) ∧
    scalarOf f * (a - c) = 0 := by
  let t := x k n
  let s := b k n
  let ra : A k n := algebraMap k (A k n) a
  let rc : A k n := algebraMap k (A k n) c
  let F₀ : Matrix (Fin 1) (Fin 1) (A k n) := degreeMatrix f 0
  let F₁ : Matrix (Fin 2) (Fin 2) (A k n) := degreeMatrix f 1
  let F₂ : Matrix (Fin 2) (Fin 2) (A k n) := degreeMatrix f 2
  let F₃ : Matrix (Fin 2) (Fin 2) (A k n) := degreeMatrix f 3
  let F₄ : Matrix (Fin 2) (Fin 2) (A k n) := degreeMatrix f 4
  let F₅ : Matrix (Fin 1) (Fin 1) (A k n) := degreeMatrix f 5
  have h₀ : (F₁ * !![t; 0] : Matrix (Fin 2) (Fin 1) (A k n)) = !![t; 0] * F₀ := degreeMatrix_comm f 0
  have h₁ : (F₂ * !![0, t; s, 0] : Matrix (Fin 2) (Fin 2) (A k n)) = !![0, t; s, 0] * F₁ := degreeMatrix_comm f 1
  have h₂ : (F₃ * !![s, 0; s, s] : Matrix (Fin 2) (Fin 2) (A k n)) = !![s, 0; s, s] * F₂ := degreeMatrix_comm f 2
  have h₃ : (F₄ * !![0, t; s, ra * s] : Matrix (Fin 2) (Fin 2) (A k n)) = !![0, t; s, rc * s] * F₃ := degreeMatrix_comm f 3
  have h₄ : (F₅ * !![0, t] : Matrix (Fin 1) (Fin 2) (A k n)) = !![0, t] * F₄ := degreeMatrix_comm f 4

  have h₁₁ : residue hn (F₁ 0 0) = residue hn (F₀ 0 0) := by
    have he : t * F₁ 0 0 = t * F₀ 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₁ 0 0) t] using
        congrArg (fun M : Matrix (Fin 2) (Fin 1) (A k n) => M 0 0) h₀
    simpa only [t, s, truncCoeff_one_x hn] using congrArg (truncCoeff 1) he
  have inf₁ : t * F₁ 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₁ 1 0) t] using
      congrArg (fun M : Matrix (Fin 2) (Fin 1) (A k n) => M 1 0) h₀
  have low₁ : residue hn (F₁ 1 0) = 0 := by
    simpa only [t, s, truncCoeff_one_x hn, map_zero] using congrArg (truncCoeff 1) inf₁
  have inf₄ : t * F₄ 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      (congrArg (fun M : Matrix (Fin 1) (Fin 2) (A k n) => M 0 0) h₄).symm
  have low₄ : residue hn (F₄ 1 0) = 0 := by
    simpa only [t, s, truncCoeff_one_x hn, map_zero] using congrArg (truncCoeff 1) inf₄
  have last : residue hn (F₅ 0 0) = residue hn (F₄ 1 1) := by
    have he : t * F₅ 0 0 = t * F₄ 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₅ 0 0) t] using
        congrArg (fun M : Matrix (Fin 1) (Fin 2) (A k n) => M 0 1) h₄
    simpa only [t, s, truncCoeff_one_x hn] using congrArg (truncCoeff 1) he

  have middleLeft : residue hn (F₂ 0 0) = residue hn (F₁ 1 1) := by
    have he : t * F₂ 0 0 = t * F₁ 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₂ 0 0) t] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 0 1) h₁
    simpa only [t, s, truncCoeff_one_x hn] using congrArg (truncCoeff 1) he
  have low₂ : residue hn (F₂ 1 0) = 0 := by
    have he : t * F₂ 1 0 = s * F₁ 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₂ 1 0) t] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 1 1) h₁
    simpa only [t, s, truncCoeff_one_x hn, truncCoeff_one_b hn] using congrArg (truncCoeff 1) he
  have up₂ : residue hn (F₂ 0 1) = 0 := by
    have he : s * F₂ 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₂ 0 1) s, inf₁] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 0 0) h₁
    simpa only [t, s, truncCoeff_top_b hn, map_zero] using congrArg (truncCoeff (n - 1)) he
  have right₂ : residue hn (F₂ 1 1) = residue hn (F₁ 0 0) := by
    have he : s * F₂ 1 1 = s * F₁ 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₂ 1 1) s] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 1 0) h₁
    simpa only [t, s, truncCoeff_top_b hn] using congrArg (truncCoeff (n - 1)) he
  have low₃ : residue hn (F₃ 1 0) = 0 := by
    have he : s * F₄ 0 1 = t * F₃ 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₄ 0 1) s] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 0 0) h₃
    simpa only [t, s, truncCoeff_one_x hn, truncCoeff_one_b hn] using
      (congrArg (truncCoeff 1) he).symm

  have up₃ : residue hn (F₃ 0 1) = 0 := by
    have he : s * F₃ 0 1 = s * F₂ 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₃ 0 1) s] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 0 1) h₂
    simpa only [t, s, truncCoeff_top_b hn, up₂] using congrArg (truncCoeff (n - 1)) he
  have left₃ : residue hn (F₃ 0 0) = residue hn (F₂ 0 0) := by
    have he : s * F₃ 0 0 + s * F₃ 0 1 = s * F₂ 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₃ 0 0) s,
        mul_comm (F₃ 0 1) s] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 0 0) h₂
    simpa only [t, s, map_add, truncCoeff_top_b hn, up₃, add_zero] using
      congrArg (truncCoeff (n - 1)) he
  have middleRight : residue hn (F₃ 1 1) = residue hn (F₂ 0 0) := by
    have he : s * F₃ 1 0 + s * F₃ 1 1 = s * F₂ 0 0 + s * F₂ 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₃ 1 0) s,
        mul_comm (F₃ 1 1) s] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 1 0) h₂
    simpa only [t, s, map_add, truncCoeff_top_b hn, low₃, low₂, zero_add, add_zero] using
      congrArg (truncCoeff (n - 1)) he
  have right₃ : residue hn (F₃ 1 1) = residue hn (F₂ 1 1) := by
    have he : s * F₃ 1 1 = s * F₂ 0 1 + s * F₂ 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₃ 1 1) s] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 1 1) h₂
    simpa only [t, s, map_add, truncCoeff_top_b hn, up₂, zero_add] using
      congrArg (truncCoeff (n - 1)) he

  have left₄ : residue hn (F₄ 0 0) = residue hn (F₃ 1 1) := by
    have he : t * F₄ 0 0 + s * (ra * F₄ 0 1) = t * F₃ 1 1 := by
      have eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 0 1) h₃
      simp [Matrix.mul_apply, Fin.sum_univ_two] at eq
      linear_combination eq
    simpa only [t, s, map_add, truncCoeff_one_x hn, truncCoeff_one_b hn, add_zero] using
      congrArg (truncCoeff 1) he
  have right₄ : residue hn (F₄ 1 1) = residue hn (F₃ 0 0) := by
    have he : s * F₄ 1 1 = s * F₃ 0 0 + s * (rc * F₃ 1 0) := by
      have eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 1 0) h₃
      simp [Matrix.mul_apply, Fin.sum_univ_two] at eq
      linear_combination eq
    simpa only [t, s, map_add, truncCoeff_top_b hn, map_mul, low₃, mul_zero, add_zero] using
      congrArg (truncCoeff (n - 1)) he
  have parameter : residue hn (F₄ 1 1) * a = residue hn (F₃ 1 1) * c := by
    have he : s * (F₄ 1 1 * ra) = s * F₃ 0 1 + s * (F₃ 1 1 * rc) := by
      have eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) (A k n) => M 1 1) h₃
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (F₄ 1 0) t, inf₄] at eq
      linear_combination eq
    simpa only [t, s, map_add, truncCoeff_top_b hn, map_mul, up₃, zero_add, ra, rc,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using
      congrArg (truncCoeff (n - 1)) he

  have dAll : ∀ j (i : Fin (termRank j)), residue hn (degreeMatrix f j i i) = scalarOf f := by
    intro j i
    by_cases hj : 0 ≤ j ∧ j ≤ 5
    · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · fin_cases i
        rfl
      · fin_cases i
        · exact h₁₁
        · exact middleLeft.symm.trans (middleRight.symm.trans (right₃.trans (right₂.trans h₁₁)))
      · fin_cases i
        · exact middleRight.symm.trans (right₃.trans (right₂.trans h₁₁))
        · exact right₂.trans h₁₁
      · fin_cases i
        · exact left₃.trans (middleRight.symm.trans (right₃.trans (right₂.trans h₁₁)))
        · exact right₃.trans (right₂.trans h₁₁)
      · fin_cases i
        · exact left₄.trans (right₃.trans (right₂.trans h₁₁))
        · exact right₄.trans (left₃.trans (middleRight.symm.trans (right₃.trans (right₂.trans h₁₁))))
      · fin_cases i
        exact last.trans (right₄.trans (left₃.trans
          (middleRight.symm.trans (right₃.trans (right₂.trans h₁₁)))))
    · exact Fin.elim0 (Fin.cast (rankOutside (by omega)) i)
  refine ⟨dAll, ?_, ?_⟩
  · intro j i l hlt
    by_cases hj : 1 ≤ j ∧ j ≤ 4
    · have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl
      · fin_cases i <;> fin_cases l <;> first | exact low₁ | contradiction
      · fin_cases i <;> fin_cases l <;> first | exact low₂ | contradiction
      · fin_cases i <;> fin_cases l <;> first | exact low₃ | contradiction
      · fin_cases i <;> fin_cases l <;> first | exact low₄ | contradiction
    · by_cases he : j = 0 ∨ j = 5
      · have heq : termRank j = 1 := if_pos he
        have : Subsingleton (Fin (termRank j)) := by rw [heq]; infer_instance
        exact (hlt.ne (Subsingleton.elim _ _)).elim
      · exact Fin.elim0 (Fin.cast (rankOutside (by omega)) i)
  · change residue hn (degreeMatrix f 4 ⟨1, by decide⟩ ⟨1, by decide⟩) * a =
      residue hn (degreeMatrix f 3 ⟨1, by decide⟩ ⟨1, by decide⟩) * c at parameter
    rw [dAll 4 ⟨1, by decide⟩, dAll 3 ⟨1, by decide⟩] at parameter
    rw [mul_sub, sub_eq_zero]
    exact parameter

end Rigidity

section DerivedFamily

variable {k : Type u} [Field k] {n : ℕ} {hn : 3 ≤ n}

lemma scalar_id (a : k) : scalarOf (𝟙 (P hn a)) = 1 := by
  change residue hn (homMatrix (𝟙 (freeTerm k n 0)) ⟨0, by decide⟩ ⟨0, by decide⟩) = 1
  rw [homMatrix_id, Matrix.one_apply_eq, map_one]

lemma scalar_zero (a c : k) : scalarOf (0 : P hn a ⟶ P hn c) = 0 := by
  change residue hn (homMatrix (0 : freeTerm k n 0 ⟶ freeTerm k n 0)
    ⟨0, by decide⟩ ⟨0, by decide⟩) = 0
  rw [homMatrix_zero]
  exact map_zero (residue hn)

lemma scalar_sub {a c : k} (f g : P hn a ⟶ P hn c) :
    scalarOf (f - g) = scalarOf f - scalarOf g := by
  let f₀ : freeTerm k n 0 ⟶ freeTerm k n 0 := f.f 0
  let g₀ : freeTerm k n 0 ⟶ freeTerm k n 0 := g.f 0
  change residue hn (homMatrix (f₀ - g₀) ⟨0, by decide⟩ ⟨0, by decide⟩) = _
  rw [homMatrix_sub]
  exact map_sub (residue hn) _ _

lemma scalar_comp {a c d : k} (f : P hn a ⟶ P hn c) (g : P hn c ⟶ P hn d) :
    scalarOf (f ≫ g) = scalarOf g * scalarOf f := by
  let f₀ : freeTerm k n 0 ⟶ freeTerm k n 0 := f.f 0
  let g₀ : freeTerm k n 0 ⟶ freeTerm k n 0 := g.f 0
  change residue hn (homMatrix (f₀ ≫ g₀) ⟨0, by decide⟩ ⟨0, by decide⟩) = _
  rw [homMatrix_comp]
  let F : Matrix (Fin 1) (Fin 1) (A k n) := homMatrix f₀
  let G : Matrix (Fin 1) (Fin 1) (A k n) := homMatrix g₀
  change residue hn ((G * F : Matrix (Fin 1) (Fin 1) (A k n)) 0 0) =
    residue hn (G 0 0) * residue hn (F 0 0)
  rw [Matrix.mul_apply, Fin.sum_univ_one, map_mul]

lemma scalar_homotopy {a c : k} {f g : P hn a ⟶ P hn c} (h : Homotopy f g) :
    scalarOf f = scalarOf g := by
  have hprev : prevD 0 h.hom = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)]
    rw [(isZeroOutside c (-1) (by omega)).eq_of_src ((P hn c).d (-1) 0) 0, comp_zero]
  have hnext : dNext 0 h.hom = (P hn a).d 0 1 ≫ h.hom 1 0 :=
    dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 1 by decide)
  have he := h.comm 0
  rw [hprev, add_zero, hnext] at he
  let f₀ : freeTerm k n 0 ⟶ freeTerm k n 0 := f.f 0
  let g₀ : freeTerm k n 0 ⟶ freeTerm k n 0 := g.f 0
  let h₁ : freeTerm k n 1 ⟶ freeTerm k n 0 := h.hom 1 0
  have he' : f₀ = ModuleCat.ofHom (Matrix.toLin' (differentialMatrix (n := n) a 0)) ≫
      h₁ + g₀ := by
    rw [show (1 : ℤ) = 0 + 1 by rfl, dAdjacent] at he
    exact he
  have hm := congrArg (homMatrix (k := k) (n := n) (i := 0) (j := 0)) he'
  simp only [homMatrix_add, homMatrix_comp, homMatrix_ofHom] at hm
  let H : Matrix (Fin 1) (Fin 2) (A k n) := homMatrix h₁
  let F : Matrix (Fin 1) (Fin 1) (A k n) := homMatrix f₀
  let G : Matrix (Fin 1) (Fin 1) (A k n) := homMatrix g₀
  have hm' : F = (H * !![x k n; 0] : Matrix (Fin 1) (Fin 1) (A k n)) + G := hm
  have hh := congrArg (fun N : Matrix (Fin 1) (Fin 1) (A k n) => residue hn (N 0 0)) hm'
  change residue hn (F 0 0) = residue hn (G 0 0)
  simpa [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] using hh

lemma termRank_le_two (j : ℤ) : termRank j ≤ 2 := by
  unfold termRank
  split <;> first | decide | (split <;> decide)

lemma degreeMatrix_pow {a : k} (f : End (P hn a)) (j : ℤ) (m : ℕ) :
    degreeMatrix (f ^ m) j = (degreeMatrix f j) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact homMatrix_id (k := k) (n := n) j
  | succ m ih =>
    rw [pow_succ, pow_succ, End.mul_def]
    let fj : freeTerm k n j ⟶ freeTerm k n j := f.f j
    let pj : freeTerm k n j ⟶ freeTerm k n j := (f ^ m).f j
    change homMatrix (fj ≫ pj) = _
    rw [homMatrix_comp]
    exact congrArg (fun M : Matrix (Fin (termRank j)) (Fin (termRank j)) (A k n) =>
      M * degreeMatrix f j) ih

lemma power_zero_of_scalar_zero {a : k} (f : End (P hn a)) (hf : scalarOf f = 0) :
    f ^ (2 * n) = 0 := by
  obtain ⟨hd, hl, _⟩ := degreeMatrix_residues f
  apply HomologicalComplex.Hom.ext
  funext j
  apply homMatrix_injective (k := k) (n := n) (i := j) (j := j)
  change degreeMatrix (f ^ (2 * n)) j = homMatrix (0 : freeTerm k n j ⟶ freeTerm k n j)
  rw [homMatrix_zero, degreeMatrix_pow, pow_mul]
  let M := degreeMatrix f j
  have hz (i l : Fin (termRank j)) (h : ¬i < l) : residue hn (M i l) = 0 := by
    rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | rfl
    · exact hl _ _ _ hlt
    · exact (hd _ _).trans hf
  have hz₂ (i l : Fin (termRank j)) : residue hn ((M ^ 2) i l) = 0 := by
    rw [pow_two, Matrix.mul_apply, map_sum]
    apply Finset.sum_eq_zero
    intro r _
    rw [map_mul]
    by_cases h : i < r
    · have hr : ¬r < l := by
        have hmax := termRank_le_two j
        have hlmax := l.isLt
        change (i : ℕ) < (r : ℕ) at h
        change ¬(r : ℕ) < (l : ℕ)
        omega
      rw [hz r l hr, mul_zero]
    · rw [hz i r h, zero_mul]
  classical
  choose N hN using fun i l => (residue_eq_zero_iff hn ((M ^ 2) i l)).mp (hz₂ i l)
  have he : M ^ 2 = x k n • (Matrix.of N) := by
    ext i l
    exact hN i l
  change (M ^ 2) ^ n = 0
  rw [he, smul_pow, root_nilpotent, zero_smul]

section Localization

variable [HasDerivedCategory.{w} (ModuleCat.{u} (A k n))]

lemma scalar_congr {a c : k} {f g : P hn a ⟶ P hn c}
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) : scalarOf f = scalarOf g :=
  scalar_homotopy (homotopyOfDerivedEq f g h)

lemma derived_noniso {a c : k} (hac : a ≠ c) :
    ¬ Nonempty (DerivedCategory.Q.obj (P hn a) ≅ DerivedCategory.Q.obj (P hn c)) := by
  rintro ⟨e⟩
  obtain ⟨f, hf⟩ := liftDerived e.hom
  obtain ⟨g, hg⟩ := liftDerived e.inv
  have hzero : scalarOf f = 0 :=
    (mul_eq_zero.mp (degreeMatrix_residues f).2.2).resolve_right (sub_ne_zero.mpr hac)
  have he : DerivedCategory.Q.map (f ≫ g) = DerivedCategory.Q.map (𝟙 (P hn a)) := by
    rw [Functor.map_comp, hf, hg, e.hom_inv_id]
    exact (DerivedCategory.Q.map_id _).symm
  have e' := scalar_congr he
  rw [scalar_comp, hzero, mul_zero, scalar_id] at e'
  exact zero_ne_one e'

lemma derived_idempotent_zero_of_scalar_zero {a : k} (f : End (P hn a))
    (hf : scalarOf f = 0) (hi : IsIdempotentElem (DerivedCategory.Q.mapEnd _ f)) :
    DerivedCategory.Q.mapEnd _ f = 0 := by
  have he := congrArg (DerivedCategory.Q.mapEnd (P hn a)) (power_zero_of_scalar_zero f hf)
  rw [map_pow] at he
  change (DerivedCategory.Q.mapEnd _ f) ^ (2 * n) = DerivedCategory.Q.map 0 at he
  rw [Functor.map_zero] at he
  rwa [hi.pow_eq (by omega : 2 * n ≠ 0)] at he

lemma derived_idempotents (a : k) (e : End (DerivedCategory.Q.obj (P hn a)))
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨f, hf⟩ := liftDerived (K := P hn a) (L := P hn a) e
  have hi : IsIdempotentElem (DerivedCategory.Q.mapEnd (P hn a) f) := by
    have hfm : DerivedCategory.Q.mapEnd (P hn a) f = e := hf
    rwa [hfm]
  have hq : DerivedCategory.Q.map (f ≫ f) = DerivedCategory.Q.map f := by
    rw [Functor.map_comp, hf]
    exact he.eq
  have hscalar := scalar_congr hq
  rw [scalar_comp] at hscalar
  have hprod : scalarOf f * (scalarOf f - 1) = 0 := by
    rw [mul_sub, mul_one, hscalar, sub_self]
  rcases mul_eq_zero.mp hprod with hz | ho
  · exact Or.inl (hf.symm.trans (derived_idempotent_zero_of_scalar_zero f hz hi))
  · have ho := sub_eq_zero.mp ho
    right
    let g : End (P hn a) := 𝟙 (P hn a) - f
    have hg : scalarOf g = 0 := by
      dsimp only [g]
      rw [scalar_sub, scalar_id, ho, sub_self]
    have hgm : DerivedCategory.Q.mapEnd (P hn a) g = 1 - e := by
      change DerivedCategory.Q.map (𝟙 (P hn a) - f) = _
      simp only [Functor.map_sub, DerivedCategory.Q.map_id, hf, End.one_def]
    have hi' : IsIdempotentElem (DerivedCategory.Q.mapEnd (P hn a) g) := by
      rw [hgm]
      exact he.one_sub
    have hgz := derived_idempotent_zero_of_scalar_zero g hg hi'
    rw [hgm, sub_eq_zero] at hgz
    exact hgz.symm

lemma familyIndecomposable (a : k) : Indecomposable (DerivedCategory.Q.obj (P hn a)) := by
  refine ⟨?_, ?_⟩
  · intro hz
    have hq : DerivedCategory.Q.map (0 : P hn a ⟶ P hn a) =
        DerivedCategory.Q.map (𝟙 (P hn a)) := by
      rw [Functor.map_zero, DerivedCategory.Q.map_id]
      exact ((IsZero.iff_id_eq_zero _).mp hz).symm
    have hs := scalar_congr hq
    rw [scalar_zero, scalar_id] at hs
    exact zero_ne_one hs
  · intro Y Z e
    let p : End (DerivedCategory.Q.obj (P hn a)) := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
    have hp : IsIdempotentElem p := by
      change p ≫ p = p
      simp [p, Category.assoc]
    rcases derived_idempotents a p hp with hp | hp
    · left
      apply (IsZero.iff_id_eq_zero _).2
      have h := congrArg (fun q : End (DerivedCategory.Q.obj (P hn a)) =>
        (biprod.inl : Y ⟶ Y ⊞ Z) ≫ e.inv ≫ q ≫ e.hom ≫ biprod.fst) hp
      simpa [p, Category.assoc] using h
    · right
      apply (IsZero.iff_id_eq_zero _).2
      have h := congrArg (fun q : End (DerivedCategory.Q.obj (P hn a)) =>
        (biprod.inr : Z ⟶ Y ⊞ Z) ≫ e.inv ≫ q ≫ e.hom ≫ biprod.snd) hp
      exact (by simpa [p, Category.assoc, End.one_def] using h.symm)

end Localization
end DerivedFamily

section Ranks

variable {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)

noncomputable def matrixLinear {p q : ℕ} (M : Matrix (Fin q) (Fin p) (A k n)) :
    (Fin p → A k n) →ₗ[k] (Fin q → A k n) := (Matrix.toLin' M).restrictScalars k

lemma matrixLinear_apply {p q : ℕ} (M : Matrix (Fin q) (Fin p) (A k n))
    (v : Fin p → A k n) (i : Fin q) :
    matrixLinear M v i = ∑ j : Fin p, M i j * v j := rfl

lemma pushRange {V W Z : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] (f : V →ₗ[k] W) (g : W →ₗ[k] Z)
    (hg : Function.Injective g) :
    Module.finrank k (LinearMap.range (g.comp f)) = Module.finrank k (LinearMap.range f) := by
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective g hg (LinearMap.range f)).finrank_eq.symm

lemma rankX (hn : 3 ≤ n) : Module.finrank k (LinearMap.range (LinearMap.mulLeft k (x k n))) = n - 1 := by
  have hker : LinearMap.range (LinearMap.mulLeft k (x k n)) =
      LinearMap.ker (residue (k := k) hn).toLinearMap := by
    ext r
    change (∃ q : A k n, x k n * q = r) ↔ residue hn r = 0
    exact ⟨fun ⟨q, hq⟩ => (residue_eq_zero_iff hn r).2 ⟨q, hq.symm⟩,
      fun hr => let ⟨q, hq⟩ := (residue_eq_zero_iff hn r).1 hr; ⟨q, hq.symm⟩⟩
  have hrange : LinearMap.range (residue (k := k) hn).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (fun r => ⟨algebraMap k (A k n) r, (residue hn).commutes r⟩)
  let := finiteA (k := k) (n := n)
  have h := (residue (k := k) hn).toLinearMap.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self, finrankA, ← hker] at h
  omega

lemma rankB (hn : 3 ≤ n) : Module.finrank k (LinearMap.range (LinearMap.mulLeft k (b k n))) = 1 := by
  have he : LinearMap.range (LinearMap.mulLeft k (b k n)) = k ∙ b k n := by
    ext r
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨residue hn q, (Algebra.smul_def _ _).trans ((mul_comm _ _).trans (socle_mul hn q).symm)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨algebraMap k (A k n) a, (mul_comm _ _).trans (Algebra.smul_def _ _).symm⟩
  rw [he, finrank_span_singleton (b_ne_zero hn)]

lemma evalRange {p : ℕ} (i : Fin p) (f : A k n →ₗ[k] A k n) :
    LinearMap.range (f.comp (LinearMap.proj i : (Fin p → A k n) →ₗ[k] A k n)) =
      LinearMap.range f :=
  LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (fun y => ⟨fun _ => y, rfl⟩))

lemma rankColumn (hn : 3 ≤ n) :
    Module.finrank k (LinearMap.range (matrixLinear (!![x k n; 0] :
      Matrix (Fin 2) (Fin 1) (A k n)))) = n - 1 := by
  let e := LinearEquiv.finTwoArrow k (A k n)
  let M : Matrix (Fin 2) (Fin 1) (A k n) := !![x k n; 0]
  have he : e.toLinearMap.comp (matrixLinear M) =
      (LinearMap.inl k (A k n) (A k n)).comp
        ((LinearMap.mulLeft k (x k n)).comp (LinearMap.proj (0 : Fin 1))) := by
    apply LinearMap.ext
    intro v
    change (matrixLinear M v 0, matrixLinear M v 1) = (x k n * v 0, 0)
    simp [matrixLinear_apply, M]
  change Module.finrank k (LinearMap.range (matrixLinear M)) = n - 1
  rw [← pushRange (matrixLinear M) e.toLinearMap e.injective, he,
    pushRange _ _ (fun a b h => congrArg Prod.fst h), evalRange, rankX hn]

lemma rankRow (hn : 3 ≤ n) :
    Module.finrank k (LinearMap.range (matrixLinear (!![0, x k n] :
      Matrix (Fin 1) (Fin 2) (A k n)))) = n - 1 := by
  let e := LinearEquiv.funUnique (Fin 1) k (A k n)
  let M : Matrix (Fin 1) (Fin 2) (A k n) := !![0, x k n]
  have he : e.toLinearMap.comp (matrixLinear M) =
      (LinearMap.mulLeft k (x k n)).comp (LinearMap.proj (1 : Fin 2)) := by
    apply LinearMap.ext
    intro v
    change matrixLinear M v 0 = x k n * v 1
    simp [matrixLinear_apply, M, Fin.sum_univ_two]
  change Module.finrank k (LinearMap.range (matrixLinear M)) = n - 1
  rw [← pushRange (matrixLinear M) e.toLinearMap e.injective, he, evalRange, rankX hn]

lemma finrank_prod_range (f g : A k n →ₗ[k] A k n) :
    Module.finrank k (LinearMap.range (f.prodMap g)) =
      Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) := by
  rw [LinearMap.range_prodMap]
  let := finiteA (k := k) (n := n)
  let e : ((LinearMap.range f).prod (LinearMap.range g) : Submodule k (A k n × A k n)) ≃ₗ[k]
      (LinearMap.range f × LinearMap.range g) :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

lemma rankSkew (hn : 3 ≤ n) (r : A k n) :
    Module.finrank k (LinearMap.range (matrixLinear (!![0, x k n; b k n, r * b k n] :
      Matrix (Fin 2) (Fin 2) (A k n)))) = n := by
  let e := LinearEquiv.finTwoArrow k (A k n)
  let M : Matrix (Fin 2) (Fin 2) (A k n) := !![0, x k n; b k n, r * b k n]
  let F := e.toLinearMap.comp (matrixLinear M)
  let G := (LinearMap.mulLeft k (x k n)).prodMap (LinearMap.mulLeft k (b k n))
  have hF (v : Fin 2 → A k n) :
      F v = (x k n * v 1, b k n * (v 0 + r * v 1)) := by
    change (matrixLinear M v 0, matrixLinear M v 1) = _
    simp [matrixLinear_apply, M, Fin.sum_univ_two, mul_add]
    ring
  have hRange : LinearMap.range F = LinearMap.range G := by
    ext z
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(v 1, v 0 + r * v 1), (hF v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨![v.2 - r * v.1, v.1], ?_⟩
      rw [hF]
      simp [G]
  change Module.finrank k (LinearMap.range (matrixLinear M)) = n
  rw [← pushRange (matrixLinear M) e.toLinearMap e.injective]
  change Module.finrank k (LinearMap.range F) = n
  rw [hRange, finrank_prod_range, rankX hn, rankB hn]
  omega

lemma rankMiddle (hn : 3 ≤ n) :
    Module.finrank k (LinearMap.range (matrixLinear (!![b k n, 0; b k n, b k n] :
      Matrix (Fin 2) (Fin 2) (A k n)))) = 2 := by
  let e := LinearEquiv.finTwoArrow k (A k n)
  let M : Matrix (Fin 2) (Fin 2) (A k n) := !![b k n, 0; b k n, b k n]
  let F := e.toLinearMap.comp (matrixLinear M)
  let G := (LinearMap.mulLeft k (b k n)).prodMap (LinearMap.mulLeft k (b k n))
  have hF (v : Fin 2 → A k n) :
      F v = (b k n * v 0, b k n * (v 0 + v 1)) := by
    change (matrixLinear M v 0, matrixLinear M v 1) = _
    simp [matrixLinear_apply, M, Fin.sum_univ_two, mul_add]
  have hRange : LinearMap.range F = LinearMap.range G := by
    ext z
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(v 0, v 0 + v 1), (hF v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨![v.1, v.2 - v.1], ?_⟩
      rw [hF]
      simp [G]
  change Module.finrank k (LinearMap.range (matrixLinear M)) = 2
  rw [← pushRange (matrixLinear M) e.toLinearMap e.injective]
  change Module.finrank k (LinearMap.range F) = 2
  rw [hRange, finrank_prod_range, rankB hn]

def differentialRank (n : ℕ) (j : ℤ) : ℕ :=
  if j = 0 ∨ j = 4 then n - 1 else if j = 1 ∨ j = 3 then n else if j = 2 then 2 else 0

set_option maxHeartbeats 1000000 in
lemma rankDifferentialMatrix (hn : 3 ≤ n) (a : k) (j : ℤ) :
    Module.finrank k (LinearMap.range (matrixLinear (differentialMatrix (n := n) a j))) =
      differentialRank n j := by
  by_cases hj : 0 ≤ j ∧ j ≤ 4
  · have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact rankColumn (k := k) hn
    · have h := rankSkew hn (0 : A k n)
      have he : (!![0, x k n; b k n, 0 * b k n] : Matrix (Fin 2) (Fin 2) (A k n)) =
          !![0, x k n; b k n, 0] := by rw [zero_mul]
      rw [he] at h
      exact h
    · exact rankMiddle (k := k) hn
    · exact rankSkew hn (algebraMap k (A k n) a)
    · exact rankRow (k := k) hn
  · have h₀ : j ≠ 0 := by omega
    have h₁ : j ≠ 1 := by omega
    have h₂ : j ≠ 2 := by omega
    have h₃ : j ≠ 3 := by omega
    have h₄ : j ≠ 4 := by omega
    have hd : differentialMatrix (n := n) a j = 0 := by
      unfold differentialMatrix
      rw [dif_neg h₀, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄]
    have hr : differentialRank n j = 0 := by
      simp [differentialRank, h₀, h₁, h₂, h₃, h₄]
    rw [hd, hr]
    have hz : matrixLinear (0 : Matrix (Fin (termRank (j + 1))) (Fin (termRank j)) (A k n)) =
        0 := by
      unfold matrixLinear
      rw [map_zero]
      rfl
    rw [hz, LinearMap.range_zero, finrank_bot]

end Ranks

section Homology

variable {k : Type u} [Field k] {n : ℕ} {hn : 3 ≤ n}

lemma termFinrank (a : k) (j : ℤ) :
    Module.finrank k ((restrictK k n).obj ((P hn a).X j)) = termRank j * n := by
  let := finiteA (k := k) (n := n)
  rw [(termScalarEquiv (hn := hn) a j).finrank_eq, Module.finrank_pi_fintype]
  simp [finrankA]

lemma adjacentRank (a : k) (j : ℤ) :
    Module.finrank k (LinearMap.range
      (((restrictK k n).map ((P hn a).d j (j + 1))).hom)) = differentialRank n j := by
  let e := termScalarEquiv (hn := hn) a j
  let e' := termScalarEquiv (hn := hn) a (j + 1)
  let f := ((restrictK k n).map ((P hn a).d j (j + 1))).hom
  let g := matrixLinear (differentialMatrix (n := n) a j)
  have he : e'.toLinearMap.comp f = g.comp e.toLinearMap := by
    apply LinearMap.ext
    intro v
    change e' ((restrictK k n).map ((P hn a).d j (j + 1)) v) = g (e v)
    rw [dAdjacent]
    rfl
  change Module.finrank k (LinearMap.range f) = _
  rw [← pushRange f e'.toLinearMap e'.injective, he,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)]
  exact rankDifferentialMatrix hn a j

lemma adjacentRank' (a : k) (i j : ℤ) (h : i + 1 = j) :
    Module.finrank k (LinearMap.range
      (((restrictK k n).map ((P hn a).d i j)).hom)) = differentialRank n i := by
  subst j
  exact adjacentRank (hn := hn) a i

lemma homologyRankBalance (S : ShortComplex (ModuleCat.{u} k))
    [FiniteDimensional k S.X₂] :
    Module.finrank k S.homology + Module.finrank k (LinearMap.range S.f.hom) +
      Module.finrank k (LinearMap.range S.g.hom) = Module.finrank k S.X₂ := by
  have he := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  change Module.finrank k S.homology =
    Module.finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) at he
  have hq := (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank
  have hg := S.g.hom.finrank_range_add_finrank_ker
  have hf := pushRange S.moduleCatToCycles (LinearMap.ker S.g.hom).subtype Subtype.val_injective
  change Module.finrank k (LinearMap.range S.f.hom) =
    Module.finrank k (LinearMap.range S.moduleCatToCycles) at hf
  omega

lemma familyHomology (a : k) (j : ℤ) :
    Module.finrank k ((restrictK k n).obj ((P hn a).homology j)) =
      if j = 2 ∨ j = 3 then n - 2 else if 0 ≤ j ∧ j ≤ 5 then 1 else 0 := by
  let K := P hn a
  let S := K.sc' (j - 1) j (j + 1)
  let T := S.map (restrictK k n)
  have hp : (ComplexShape.up ℤ).prev j = j - 1 :=
    (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (j - 1) j by
      change j - 1 + 1 = j
      omega)
  have hq : (ComplexShape.up ℤ).next j = j + 1 :=
    (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl)
  let e : (restrictK k n).obj (K.homology j) ≅ T.homology :=
    (restrictK k n).mapIso (K.homologyIsoSc' (j - 1) j (j + 1) hp hq) ≪≫
      (S.mapHomologyIso (restrictK k n)).symm
  have : FiniteDimensional k T.X₂ := finiteTerm (hn := hn) a j
  have he := homologyRankBalance T
  change Module.finrank k T.homology +
    Module.finrank k (LinearMap.range (((restrictK k n).map (K.d (j - 1) j)).hom)) +
    Module.finrank k (LinearMap.range (((restrictK k n).map (K.d j (j + 1))).hom)) =
      Module.finrank k ((restrictK k n).obj (K.X j)) at he
  have hr : Module.finrank k T.homology + differentialRank n (j - 1) + differentialRank n j =
      termRank j * n := by
    rw [← adjacentRank' (hn := hn) a (j - 1) j (by omega),
      ← adjacentRank (hn := hn) a j, ← termFinrank (hn := hn) a j]
    exact he
  rw [e.toLinearEquiv.finrank_eq]
  by_cases hj : 0 ≤ j ∧ j ≤ 5
  · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [differentialRank, termRank] at hr ⊢
    all_goals omega
  · rw [rankOutside (by omega), zero_mul] at hr
    rw [if_neg (by omega), if_neg hj]
    omega

end Homology

end OMA.S_mo_472235

open OMA.S_mo_472235 in
theorem OMA.solution : type_of% @OMA.S_mo_472235.main := by
  intro k _ _ n hn _
  exact ⟨fun a j => finiteTerm (hn := hn) a j,
    fun a j hj => isZeroOutside (hn := hn) a j hj,
    fun a => familyIndecomposable (hn := hn) a,
    fun _ _ h => derived_noniso (hn := hn) h,
    fun a j => familyHomology (hn := hn) a j⟩
