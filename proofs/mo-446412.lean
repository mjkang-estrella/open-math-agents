import OMAStatements.S_mo_446412
import Mathlib

-- Problem: Invariants for the Weyl group of $\mathrm{SO}_{2n}$ acting on a certain group scheme
-- Statement: statements/mo-446412.lean (declaration OMA.S_mo_446412.main)
-- Credit: @mjkang-estrella

/-!
Proof outline. Over `Base = ℤ[1/2][b]`, with `uᵢ = xᵢ²/(1+bxᵢ)` and `tᵢ = 2xᵢ - buᵢ`:
* `tᵢ² = 4uᵢ + b²uᵢ²`, `xᵢ = (tᵢ + buᵢ)/2`, `1/(1+bxᵢ) = 1 + b²uᵢ - bxᵢ`, so every element of `O n` is
  `∑_S aₛ(u) t_S` (`NF_all`);
* `O n` is integral over `Base[u]` and has transcendence degree `n`, so the `uᵢ` are algebraically
  independent (`aeval_u_injective`);
* a sign change fixes `uᵢ` and negates `tᵢ`; hence `a(u) + c(u) w = 0` forces `a = c = 0` (`uniq`), and an
  element fixed by the pair sign changes is `a(u) + c(u) w` (`proj_univ`);
* permutation invariance then makes `a`, `c` symmetric, i.e. polynomials in the `e_k` (`esA_surj`);
* `w² = eₙ ∑ 4^{n-k} b^{2k} e_k` (`rel_eval`), and the presented ring has the normal form `P + Q W`
  (`adj_nf`), which gives injectivity.
-/

namespace OMA.S_mo_446412

open MvPolynomial

noncomputable section

section Proof

variable {n : ℕ}

instance instIsDomainBase : IsDomain Base :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero : (2 : Polynomial ℤ) ≠ 0))

theorem isUnit_two_Base : IsUnit (2 : Base) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Base) (2 : Polynomial ℤ)
  rwa [map_ofNat] at this

theorem one_add_ne_zero (i : Fin n) : (1 + C b * X i : MvPolynomial (Fin n) Base) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

theorem D_ne_zero : D n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => one_add_ne_zero i)

instance instIsDomainO : IsDomain (O n) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors D_ne_zero)

theorem algebraMap_B_O_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin n) Base) (O n)) :=
  IsLocalization.injective (O n) (powers_le_nonZeroDivisors_of_noZeroDivisors D_ne_zero)

theorem algebraMap_C (r : Base) :
    algebraMap (MvPolynomial (Fin n) Base) (O n) (C r) = algebraMap Base (O n) r := by
  rw [IsScalarTower.algebraMap_apply Base (MvPolynomial (Fin n) Base) (O n), MvPolynomial.algebraMap_eq]

theorem algebraMap_Base_O_injective : Function.Injective (algebraMap Base (O n)) := by
  intro r s h
  rw [← algebraMap_C, ← algebraMap_C] at h
  exact MvPolynomial.C_injective _ _ (algebraMap_B_O_injective h)

/-- `b` in `O n`. -/
abbrev bb (n : ℕ) : O n := algebraMap Base (O n) b

/-- `1 + b xᵢ` in `O n`. -/
abbrev dd (n : ℕ) (i : Fin n) : O n := 1 + bb n * x n i

/-- `tᵢ = 2 xᵢ - b uᵢ`. -/
def t (n : ℕ) (i : Fin n) : O n := 2 * x n i - bb n * u n i

/-- `t_S = ∏_{i ∈ S} tᵢ`. -/
def tS (n : ℕ) (S : Finset (Fin n)) : O n := ∏ i ∈ S, t n i

theorem algebraMap_D : algebraMap (MvPolynomial (Fin n) Base) (O n) (D n) = ∏ i, dd n i := by
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_add, map_one, map_mul, algebraMap_C]

theorem isUnit_dd (i : Fin n) : IsUnit (dd n i) := by
  have h : IsUnit (algebraMap (MvPolynomial (Fin n) Base) (O n) (D n)) :=
    IsLocalization.Away.algebraMap_isUnit (D n)
  rw [algebraMap_D] at h
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) h

theorem inv_mul_dd (i : Fin n) : inv1bx n i * dd n i = 1 := Ring.inverse_mul_cancel _ (isUnit_dd i)

theorem isUnit_inv1bx (i : Fin n) : IsUnit (inv1bx n i) := IsUnit.of_mul_eq_one _ (inv_mul_dd i)

theorem isUnit_two_O : IsUnit (2 : O n) := by
  have := isUnit_two_Base.map (algebraMap Base (O n))
  rwa [map_ofNat] at this

/-! Identities in a commutative ring, from `e (1 + b x) = 1`. -/

theorem id_t_sq {R : Type*} [CommRing R] (bb x e : R) (h : e * (1 + bb * x) = 1) :
    (2 * x - bb * (x ^ 2 * e)) ^ 2 = 4 * (x ^ 2 * e) + bb ^ 2 * (x ^ 2 * e) ^ 2 := by
  linear_combination (-4 * x ^ 2) * h

theorem id_t_mul {R : Type*} [CommRing R] (bb x e : R) (h : e * (1 + bb * x) = 1) :
    (2 * x - bb * (x ^ 2 * e)) * (1 + bb * x) = x * (2 + bb * x) := by
  linear_combination (-bb * x ^ 2) * h

theorem id_inv {R : Type*} [CommRing R] (bb x e : R) (h : e * (1 + bb * x) = 1) :
    e = 1 + bb ^ 2 * (x ^ 2 * e) - bb * x := by
  linear_combination (1 - bb * x) * h

theorem id_flip_inv {R : Type*} [CommRing R] (bb x e E : R) (h : e * (1 + bb * x) = 1)
    (hE : E * (1 + bb * (-x * e)) = 1) : E = 1 + bb * x := by
  linear_combination (1 + bb * x) * hE + (E * bb * x) * h

theorem id_flip_u {R : Type*} [CommRing R] (bb x e : R) (h : e * (1 + bb * x) = 1) :
    (-x * e) ^ 2 * (1 + bb * x) = x ^ 2 * e := by
  linear_combination (x ^ 2 * e) * h

theorem id_flip_t {R : Type*} [CommRing R] (bb x e : R) (h : e * (1 + bb * x) = 1) :
    2 * (-x * e) - bb * (x ^ 2 * e) = -(2 * x - bb * (x ^ 2 * e)) := by
  linear_combination (-2 * x) * h

theorem id_flip_dd {R : Type*} [CommRing R] (bb x e : R) (h : e * (1 + bb * x) = 1) :
    1 + bb * (-x * e) = e := by
  linear_combination (-1 : R) * h

theorem t_sq (i : Fin n) : t n i ^ 2 = 4 * u n i + bb n ^ 2 * u n i ^ 2 :=
  id_t_sq _ _ _ (inv_mul_dd i)

theorem t_mul_dd (i : Fin n) : t n i * dd n i = x n i * (2 + bb n * x n i) :=
  id_t_mul _ _ _ (inv_mul_dd i)

theorem inv1bx_eq (i : Fin n) : inv1bx n i = 1 + bb n ^ 2 * u n i - bb n * x n i :=
  id_inv _ _ _ (inv_mul_dd i)



theorem isUnit_finset_prod {ι : Type*} (s : Finset ι) (f : ι → O n) (h : ∀ i ∈ s, IsUnit (f i)) :
    IsUnit (∏ i ∈ s, f i) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one h

/-- The `Base`-algebra endomorphism of `O n` with prescribed values `v i` on the coordinates. -/
def mkHom (v : Fin n → O n) (hv : IsUnit (∏ i, (1 + bb n * v i))) : O n →ₐ[Base] O n :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (D n)) (S := O n)
    (f := aeval v) (by
      rintro ⟨_, k, rfl⟩
      have h : aeval v (D n) = ∏ i, (1 + bb n * v i) := by
        simp only [D, map_prod, map_add, map_one, map_mul, aeval_C, aeval_X]
      show IsUnit (aeval v (D n ^ k))
      rw [map_pow, h]
      exact hv.pow k)

theorem mkHom_x (v : Fin n → O n) (hv : IsUnit (∏ i, (1 + bb n * v i))) (i : Fin n) :
    mkHom v hv (x n i) = v i := by
  simp [mkHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]

/-- values of a sign change on the set `s` -/
def flipV (n : ℕ) (s : Finset (Fin n)) (i : Fin n) : O n :=
  if i ∈ s then -x n i * inv1bx n i else x n i

theorem flipV_unit (s : Finset (Fin n)) : IsUnit (∏ i, (1 + bb n * flipV n s i)) := by
  apply isUnit_finset_prod
  intro i _
  unfold flipV
  split_ifs
  · rw [id_flip_dd _ _ _ (inv_mul_dd i)]
    exact isUnit_inv1bx i
  · exact isUnit_dd i

/-- The sign change on the set `s` (any `s`; it lies in `W` when `s` has even size). -/
def flipMap (s : Finset (Fin n)) : O n →ₐ[Base] O n := mkHom (flipV n s) (flipV_unit s)

theorem flipMap_x (s : Finset (Fin n)) (i : Fin n) :
    flipMap s (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i :=
  mkHom_x _ _ i

theorem permV_unit (σ : Equiv.Perm (Fin n)) : IsUnit (∏ i, (1 + bb n * x n (σ i))) :=
  isUnit_finset_prod _ _ (fun i _ => isUnit_dd (σ i))

/-- The permutation `σ` of the coordinates. -/
def permMap (σ : Equiv.Perm (Fin n)) : O n →ₐ[Base] O n := mkHom (fun i => x n (σ i)) (permV_unit σ)

theorem permMap_x (σ : Equiv.Perm (Fin n)) (i : Fin n) : permMap σ (x n i) = x n (σ i) :=
  mkHom_x _ _ i

/-! Effect of an algebra endomorphism on `u` and `t`. -/

section Maps

variable (φ : O n →ₐ[Base] O n)

theorem map_bb : φ (bb n) = bb n := φ.commutes b

theorem map_inv_mul (i : Fin n) : φ (inv1bx n i) * (1 + bb n * φ (x n i)) = 1 := by
  have := congrArg φ (inv_mul_dd i)
  rw [map_mul, map_one] at this
  simpa [map_add, map_mul, map_bb] using this

theorem map_inv_of {i j : Fin n} (h : φ (x n i) = x n j) : φ (inv1bx n i) = inv1bx n j := by
  have h1 := map_inv_mul φ i
  rw [h] at h1
  have h2 := inv_mul_dd j
  calc φ (inv1bx n i) = φ (inv1bx n i) * (inv1bx n j * dd n j) := by rw [h2, mul_one]
    _ = inv1bx n j * (φ (inv1bx n i) * dd n j) := by ring
    _ = inv1bx n j := by rw [h1, mul_one]

theorem map_u_of {i j : Fin n} (h : φ (x n i) = x n j) : φ (u n i) = u n j := by
  simp only [u, map_mul, map_pow, h, map_inv_of φ h]

theorem map_t_of {i j : Fin n} (h : φ (x n i) = x n j) : φ (t n i) = t n j := by
  simp only [t, map_sub, map_mul, map_ofNat, h, map_u_of φ h, map_bb]

theorem map_inv_flip {i : Fin n} (h : φ (x n i) = -x n i * inv1bx n i) :
    φ (inv1bx n i) = dd n i := by
  have h1 := map_inv_mul φ i
  rw [h] at h1
  exact id_flip_inv _ _ _ _ (inv_mul_dd i) h1

theorem map_u_flip {i : Fin n} (h : φ (x n i) = -x n i * inv1bx n i) : φ (u n i) = u n i := by
  simp only [u, map_mul, map_pow, h, map_inv_flip φ h]
  exact id_flip_u _ _ _ (inv_mul_dd i)

theorem map_t_flip {i : Fin n} (h : φ (x n i) = -x n i * inv1bx n i) : φ (t n i) = -t n i := by
  simp only [t, map_sub, map_mul, map_ofNat, h, map_u_flip φ h, map_bb]
  exact id_flip_t _ _ _ (inv_mul_dd i)

/-- For a sign change on `s`: `u` is fixed. -/
theorem map_u_of_flip {s : Finset (Fin n)}
    (hφ : ∀ i, φ (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i) (i : Fin n) :
    φ (u n i) = u n i := by
  have := hφ i
  split_ifs at this
  · exact map_u_flip φ this
  · exact map_u_of φ this

/-- sign of `i` relative to `S` -/
def sg (n : ℕ) (i : Fin n) (S : Finset (Fin n)) : O n := if i ∈ S then -1 else 1

theorem map_t_of_flip {s : Finset (Fin n)}
    (hφ : ∀ i, φ (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i) (i : Fin n) :
    φ (t n i) = sg n i s * t n i := by
  have := hφ i
  unfold sg
  split_ifs at this ⊢
  · rw [map_t_flip φ this]; ring
  · rw [map_t_of φ this]; ring

theorem map_aeval_u_of_flip {s : Finset (Fin n)}
    (hφ : ∀ i, φ (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i)
    (p : MvPolynomial (Fin n) Base) : φ (aeval (u n) p) = aeval (u n) p := by
  rw [MvPolynomial.comp_aeval_apply]
  have : (fun i => φ (u n i)) = u n := funext fun i => map_u_of_flip φ hφ i
  rw [this]

theorem map_tS_of_flip {s : Finset (Fin n)}
    (hφ : ∀ i, φ (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i) (S : Finset (Fin n)) :
    φ (tS n S) = (∏ i ∈ s, sg n i S) * tS n S := by
  unfold tS
  rw [map_prod]
  simp_rw [map_t_of_flip φ hφ]
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold sg
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one,
    Finset.prod_const, Finset.prod_const]
  congr 2
  ext j
  simp [and_comm]

theorem map_aeval_u_of_perm {σ : Equiv.Perm (Fin n)} (hφ : ∀ i, φ (x n i) = x n (σ i))
    (p : MvPolynomial (Fin n) Base) : φ (aeval (u n) p) = aeval (u n) (rename σ p) := by
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_rename]
  have : (fun i => φ (u n i)) = u n ∘ σ := funext fun i => map_u_of φ (hφ i)
  rw [this]

theorem map_w_of_perm {σ : Equiv.Perm (Fin n)} (hφ : ∀ i, φ (x n i) = x n (σ i)) :
    φ (tS n Finset.univ) = tS n Finset.univ := by
  unfold tS
  rw [map_prod]
  simp_rw [map_t_of φ (hφ _)]
  exact Equiv.prod_comp σ (t n)

end Maps


/-! ## Normal form: every element is `∑_S aₛ(u) t_S` -/

/-- the polynomial `∏_{i ∈ K} (4 Uᵢ + b² Uᵢ²)` -/
def qP (K : Finset (Fin n)) : MvPolynomial (Fin n) Base :=
  ∏ i ∈ K, (C 4 * X i + C (b ^ 2) * X i ^ 2)

theorem aeval_qP (K : Finset (Fin n)) : aeval (u n) (qP K) = ∏ i ∈ K, t n i ^ 2 := by
  unfold qP
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [t_sq]
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, map_ofNat]

theorem tS_mul (S T : Finset (Fin n)) :
    tS n S * tS n T = aeval (u n) (qP (S ∩ T)) * tS n (symmDiff S T) := by
  unfold tS
  rw [aeval_qP, ← Finset.prod_union_inter]
  have hU : S ∪ T = symmDiff S T ∪ (S ∩ T) := by
    ext a; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
  have hD : Disjoint (symmDiff S T) (S ∩ T) := by
    rw [Finset.disjoint_left]; intro a
    simp only [Finset.mem_symmDiff, Finset.mem_inter]; tauto
  rw [hU, Finset.prod_union hD, Finset.prod_pow]
  ring

/-- `f` has a normal form `∑_S aₛ(u) t_S`. -/
def NF (f : O n) : Prop :=
  ∃ c : Finset (Fin n) → MvPolynomial (Fin n) Base, f = ∑ S, aeval (u n) (c S) * tS n S

theorem NF_zero : NF (0 : O n) := ⟨0, by simp⟩

theorem NF_add {f g : O n} (hf : NF f) (hg : NF g) : NF (f + g) := by
  obtain ⟨c, rfl⟩ := hf
  obtain ⟨d, rfl⟩ := hg
  exact ⟨c + d, by simp [add_mul, Finset.sum_add_distrib]⟩

theorem NF_single (p : MvPolynomial (Fin n) Base) (T : Finset (Fin n)) :
    NF (aeval (u n) p * tS n T) := by
  refine ⟨fun S => if S = T then p else 0, ?_⟩
  rw [Finset.sum_eq_single T]
  · simp
  · intro S _ hS; simp [hS]
  · intro h; exact absurd (Finset.mem_univ T) h

theorem NF_sum {ι : Type*} (s : Finset ι) (f : ι → O n) (h : ∀ i ∈ s, NF (f i)) :
    NF (∑ i ∈ s, f i) :=
  Finset.sum_induction _ NF (fun _ _ => NF_add) NF_zero h

theorem NF_mul_single {f : O n} (hf : NF f) (p : MvPolynomial (Fin n) Base) (T : Finset (Fin n)) :
    NF (f * (aeval (u n) p * tS n T)) := by
  obtain ⟨c, rfl⟩ := hf
  have h1 : (∑ S, aeval (u n) (c S) * tS n S) * (aeval (u n) p * tS n T)
      = ∑ S, aeval (u n) (c S * p * qP (S ∩ T)) * tS n (symmDiff S T) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [map_mul, map_mul]
    calc aeval (u n) (c S) * tS n S * (aeval (u n) p * tS n T)
        = aeval (u n) (c S) * aeval (u n) p * (tS n S * tS n T) := by ring
      _ = _ := by rw [tS_mul]; ring
  rw [h1]
  refine ⟨fun S => c (symmDiff S T) * p * qP (symmDiff S T ∩ T), ?_⟩
  have hinv : Function.Involutive (fun S : Finset (Fin n) => symmDiff S T) :=
    fun S => symmDiff_symmDiff_cancel_right T S
  rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp [Function.Involutive.coe_toPerm, symmDiff_symmDiff_cancel_right]

theorem NF_mul {f g : O n} (hf : NF f) (hg : NF g) : NF (f * g) := by
  obtain ⟨d, rfl⟩ := hg
  rw [Finset.mul_sum]
  exact NF_sum _ _ (fun T _ => NF_mul_single hf (d T) T)

theorem NF_aeval (p : MvPolynomial (Fin n) Base) : NF (aeval (u n) p) := by
  simpa [tS] using NF_single p ∅

theorem NF_t (i : Fin n) : NF (t n i) := by
  simpa [tS] using NF_single 1 {i}

theorem NF_algebraMap (r : Base) : NF (algebraMap Base (O n) r) := by
  simpa using NF_aeval (C r)

theorem NF_pow {f : O n} (hf : NF f) (k : ℕ) : NF (f ^ k) := by
  induction k with
  | zero => simpa using NF_algebraMap 1
  | succ k ih => rw [pow_succ]; exact NF_mul ih hf

theorem NF_prod {ι : Type*} (s : Finset ι) (f : ι → O n) (h : ∀ i ∈ s, NF (f i)) :
    NF (∏ i ∈ s, f i) :=
  Finset.prod_induction _ NF (fun _ _ => NF_mul) (by simpa using NF_algebraMap 1) h

/-- `1/2 ∈ Base` -/
def half : Base := ↑(isUnit_two_Base.unit⁻¹)

theorem half_mul_two : half * 2 = 1 := isUnit_two_Base.val_inv_mul

theorem half_mul_two_O : algebraMap Base (O n) half * 2 = 1 := by
  rw [← map_ofNat (algebraMap Base (O n)) 2, ← map_mul, half_mul_two, map_one]

theorem x_eq (i : Fin n) :
    x n i = algebraMap Base (O n) half * t n i + aeval (u n) (C (half * b) * X i) := by
  simp only [map_mul, aeval_C, aeval_X, t]
  linear_combination (-x n i) * half_mul_two_O

theorem NF_x (i : Fin n) : NF (x n i) := by
  rw [x_eq]
  exact NF_add (NF_mul (NF_algebraMap _) (NF_t i)) (NF_aeval _)

theorem NF_inv (i : Fin n) : NF (inv1bx n i) := by
  have h : inv1bx n i = aeval (u n) (1 + C (b ^ 2) * X i) + algebraMap Base (O n) (-b) * x n i := by
    rw [inv1bx_eq]
    simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X, map_neg]
    ring
  rw [h]
  exact NF_add (NF_aeval _) (NF_mul (NF_algebraMap _) (NF_x i))

theorem NF_poly (p : MvPolynomial (Fin n) Base) : NF (algebraMap _ (O n) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [algebraMap_C]; exact NF_algebraMap a
  | add p q hp hq => rw [map_add]; exact NF_add hp hq
  | mul_X p i hp => rw [map_mul]; exact NF_mul hp (NF_x i)

theorem NF_all (f : O n) : NF f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (D n)) f
  obtain ⟨k, hk⟩ := s.2
  have h : IsLocalization.mk' (O n) p s = algebraMap _ (O n) p * (∏ i, inv1bx n i) ^ k := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← hk, map_pow, algebraMap_D, mul_assoc, ← mul_pow,
      ← Finset.prod_mul_distrib]
    simp [inv_mul_dd]
  show NF (IsLocalization.mk' (O n) p s)
  rw [h]
  exact NF_mul (NF_poly p) (NF_pow (NF_prod _ _ (fun i _ => NF_inv i)) k)

/-! ## The `uᵢ` are algebraically independent -/

theorem aeval_u_mem (p : MvPolynomial (Fin n) Base) :
    aeval (u n) p ∈ Algebra.adjoin Base (Set.range (u n)) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem isIntegral_aeval_u (p : MvPolynomial (Fin n) Base) :
    IsIntegral (Algebra.adjoin Base (Set.range (u n))) (aeval (u n) p) :=
  isIntegral_algebraMap (R := Algebra.adjoin Base (Set.range (u n))) (x := ⟨_, aeval_u_mem p⟩)

theorem isIntegral_t (i : Fin n) : IsIntegral (Algebra.adjoin Base (Set.range (u n))) (t n i) := by
  have hr : aeval (u n) (C 4 * X i + C (b ^ 2) * X i ^ 2) = 4 * u n i + bb n ^ 2 * u n i ^ 2 := by
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, map_ofNat]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨_, aeval_u_mem (C 4 * X i + C (b ^ 2) * X i ^ 2)⟩,
    Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  rw [t_sq]
  change _ - aeval (u n) (C 4 * X i + C (b ^ 2) * X i ^ 2) = 0
  rw [hr, sub_self]

instance instIsIntegralO : Algebra.IsIntegral (Algebra.adjoin Base (Set.range (u n))) (O n) := by
  constructor
  intro f
  obtain ⟨c, rfl⟩ := NF_all f
  refine IsIntegral.sum _ (fun S _ => ?_)
  refine (isIntegral_aeval_u (c S)).mul ?_
  exact IsIntegral.prod _ (fun i _ => isIntegral_t i)

theorem algebraicIndependent_x : AlgebraicIndependent Base (x n) :=
  (MvPolynomial.algebraicIndependent_X (Fin n) Base).map'
    (f := IsScalarTower.toAlgHom Base (MvPolynomial (Fin n) Base) (O n)) algebraMap_B_O_injective

theorem aeval_u_injective :
    Function.Injective (aeval (u n) : MvPolynomial (Fin n) Base →ₐ[Base] O n) := by
  have hle : Cardinal.mk (Fin n) ≤ Algebra.trdeg Base (O n) := algebraicIndependent_x.cardinalMk_le_trdeg
  have : FaithfulSMul Base (O n) :=
    (faithfulSMul_iff_algebraMap_injective Base (O n)).mpr algebraMap_Base_O_injective
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Base (u n) hle).1

/-! ## Uniqueness of `a(u) + c(u) w` -/

theorem two_add_ne_zero (i : Fin n) : (2 + C b * X i : MvPolynomial (Fin n) Base) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, add_zero, map_zero,
    map_ofNat] at this
  exact isUnit_two_Base.ne_zero this

theorem t_ne_zero (i : Fin n) : t n i ≠ 0 := by
  intro h
  have h1 := t_mul_dd i
  rw [h, zero_mul] at h1
  have h2 : x n i * (2 + bb n * x n i) =
      algebraMap (MvPolynomial (Fin n) Base) (O n) (X i * (2 + C b * X i)) := by
    simp only [map_mul, map_add, algebraMap_C, map_ofNat]
  rw [h2, ← map_zero (algebraMap (MvPolynomial (Fin n) Base) (O n))] at h1
  exact mul_ne_zero (X_ne_zero i) (two_add_ne_zero i) (algebraMap_B_O_injective h1).symm

theorem w_ne_zero : tS n Finset.univ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => t_ne_zero i)

theorem uniq (i0 : Fin n) (a c : MvPolynomial (Fin n) Base)
    (h : aeval (u n) a + aeval (u n) c * tS n Finset.univ = 0) : a = 0 ∧ c = 0 := by
  have hφ := flipMap_x (n := n) {i0}
  have h1 := congrArg (flipMap {i0}) h
  rw [map_add, map_mul, map_aeval_u_of_flip _ hφ, map_aeval_u_of_flip _ hφ, map_tS_of_flip _ hφ,
    map_zero] at h1
  simp only [Finset.prod_singleton, sg, Finset.mem_univ, if_true] at h1
  have ha : aeval (u n) a = 0 := by
    have h2 : (2 : O n) * aeval (u n) a = 0 := by linear_combination h + h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 isUnit_two_O.ne_zero
    · exact h3
  have ha' : a = 0 := aeval_u_injective (by rw [ha, map_zero])
  rw [ha, zero_add] at h
  rcases mul_eq_zero.mp h with h3 | h3
  · exact ⟨ha', aeval_u_injective (by rw [h3, map_zero])⟩
  · exact absurd h3 w_ne_zero

/-! ## Projection by the pair sign changes -/

theorem flip_pair_tS {i0 j : Fin n} (hj : j ≠ i0) {φ : O n →ₐ[Base] O n}
    (hφ : ∀ i, φ (x n i) = if i ∈ ({i0, j} : Finset (Fin n)) then -x n i * inv1bx n i else x n i)
    (S : Finset (Fin n)) : φ (tS n S) = sg n i0 S * sg n j S * tS n S := by
  rw [map_tS_of_flip φ hφ, Finset.prod_pair (Ne.symm hj)]

theorem proj (i0 : Fin n) (f : O n) (c : Finset (Fin n) → MvPolynomial (Fin n) Base)
    (hf : f = ∑ S, aeval (u n) (c S) * tS n S)
    (hinv : ∀ (s : Finset (Fin n)) (φ : O n →ₐ[Base] O n), Even s.card →
      (∀ i, φ (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i) → φ f = f)
    (J : Finset (Fin n)) :
    f = ∑ S, if (∀ j ∈ J, (i0 ∈ S ↔ j ∈ S)) then aeval (u n) (c S) * tS n S else 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using hf
  | @insert j J hjJ ih =>
    by_cases hj0 : j = i0
    · subst hj0
      rw [ih]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      simp
    · have hs : Even ({i0, j} : Finset (Fin n)).card := by
        rw [Finset.card_pair (Ne.symm hj0)]; exact even_two
      have hφ := flipMap_x (n := n) {i0, j}
      have hfix := hinv _ (flipMap {i0, j}) hs hφ
      set g : Finset (Fin n) → O n :=
        fun S => if (∀ j ∈ J, (i0 ∈ S ↔ j ∈ S)) then aeval (u n) (c S) * tS n S else 0 with hg
      have key : ∀ S, algebraMap Base (O n) half * (g S + flipMap {i0, j} (g S)) =
          if (∀ k ∈ insert j J, (i0 ∈ S ↔ k ∈ S)) then aeval (u n) (c S) * tS n S else 0 := by
        intro S
        have h2 := half_mul_two_O (n := n)
        by_cases hJ : ∀ k ∈ J, (i0 ∈ S ↔ k ∈ S)
        · have hR : (∀ k ∈ insert j J, (i0 ∈ S ↔ k ∈ S)) ↔ (i0 ∈ S ↔ j ∈ S) := by
            rw [Finset.forall_mem_insert]; exact and_iff_left hJ
          simp only [hg, if_pos hJ]
          rw [map_mul, map_aeval_u_of_flip _ hφ, flip_pair_tS hj0 hφ]
          unfold sg
          by_cases h0 : i0 ∈ S <;> by_cases h1 : j ∈ S
          · rw [if_pos (hR.mpr (iff_of_true h0 h1))]
            simp only [h0, h1, if_true]
            linear_combination (aeval (u n) (c S) * tS n S) * h2
          · rw [if_neg (fun h => h1 ((hR.mp h).mp h0))]
            simp only [h0, h1, if_true, if_false]
            ring
          · rw [if_neg (fun h => h0 ((hR.mp h).mpr h1))]
            simp only [h0, h1, if_true, if_false]
            ring
          · rw [if_pos (hR.mpr (iff_of_false h0 h1))]
            simp only [h0, h1, if_false]
            linear_combination (aeval (u n) (c S) * tS n S) * h2
        · have hR : ¬ (∀ k ∈ insert j J, (i0 ∈ S ↔ k ∈ S)) :=
            fun h => hJ (fun k hk => h k (Finset.mem_insert_of_mem hk))
          simp only [hg, if_neg hJ, if_neg hR, map_zero, add_zero, mul_zero]
      calc f = algebraMap Base (O n) half * (f + flipMap {i0, j} f) := by
              rw [hfix]; linear_combination (-f) * half_mul_two_O (n := n)
        _ = ∑ S, algebraMap Base (O n) half * (g S + flipMap {i0, j} (g S)) := by
              conv_lhs => rw [ih]
              rw [map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        _ = _ := Finset.sum_congr rfl (fun S _ => key S)

theorem proj_univ (i0 : Fin n) (f : O n) (c : Finset (Fin n) → MvPolynomial (Fin n) Base)
    (hf : f = ∑ S, aeval (u n) (c S) * tS n S)
    (hinv : ∀ (s : Finset (Fin n)) (φ : O n →ₐ[Base] O n), Even s.card →
      (∀ i, φ (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i) → φ f = f) :
    f = aeval (u n) (c ∅) + aeval (u n) (c Finset.univ) * tS n Finset.univ := by
  classical
  have h := proj i0 f c hf hinv Finset.univ
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h'; have := Finset.mem_univ i0; rw [← h'] at this; simp at this
  rw [Finset.sum_eq_add ∅ Finset.univ hne] at h
  · simpa [tS] using h
  · intro S _ hS
    rw [if_neg]
    intro hall
    by_cases h0 : i0 ∈ S
    · apply hS.2
      exact Finset.eq_univ_of_forall (fun k => (hall k (Finset.mem_univ k)).mp h0)
    · apply hS.1
      exact Finset.eq_empty_of_forall_notMem (fun k hk => h0 ((hall k (Finset.mem_univ k)).mpr hk))
  · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-! ## The relation `w² = eₙ ∑ 4^{n-k} b^{2k} e_k` -/

theorem aeval_esymm_u (k : ℕ) :
    aeval (u n) (esymm (Fin n) Base k) =
      ∑ T ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ T, u n i := by
  simp [esymm, map_sum, map_prod]

theorem prod_u_eq : ∏ i, u n i = aeval (u n) (esymm (Fin n) Base n) := by
  rw [aeval_esymm_u]
  have : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    have h := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  rw [this, Finset.sum_singleton]

theorem prod_four_add :
    ∏ i, (bb n ^ 2 * u n i + 4) =
      ∑ k ∈ Finset.range (n + 1),
        4 ^ (n - k) * bb n ^ (2 * k) * aeval (u n) (esymm (Fin n) Base k) := by
  rw [Finset.prod_add, Finset.sum_powerset]
  have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hc]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [aeval_esymm_u, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [Finset.mem_powersetCard] at hT
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff, hT.2,
    Fintype.card_fin, ← pow_mul]
  ring

theorem w_sq : tS n Finset.univ ^ 2 = aeval (u n) (esymm (Fin n) Base n) *
    ∑ k ∈ Finset.range (n + 1),
      4 ^ (n - k) * bb n ^ (2 * k) * aeval (u n) (esymm (Fin n) Base k) := by
  unfold tS
  rw [← Finset.prod_pow]
  have h : ∀ i, t n i ^ 2 = u n i * (bb n ^ 2 * u n i + 4) := by
    intro i; rw [t_sq]; ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, prod_u_eq, prod_four_add]

/-- `E_{i+1} ↦ e_{i+1}(u)` -/
def ι0 (n : ℕ) : MvPolynomial (Fin n) Base →ₐ[Base] O n :=
  aeval (fun i : Fin n => aeval (u n) (esymm (Fin n) Base ((i : ℕ) + 1)))

theorem rel_eval (m : ℕ) : (rel m).eval₂ (ι0 (m + 1) : MvPolynomial (Fin (m + 1)) Base →+* O (m + 1))
    (tS (m + 1) Finset.univ) = 0 := by
  unfold rel
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  rw [w_sq, sub_eq_zero]
  have e1 : (ι0 (m + 1) : MvPolynomial (Fin (m + 1)) Base →+* O (m + 1))
      (X (Fin.last m) * (C (4 ^ (m + 1)) +
        ∑ i : Fin (m + 1), C (4 ^ (m - (i : ℕ)) * b ^ (2 * ((i : ℕ) + 1))) * X i)) =
      aeval (u (m + 1)) (esymm (Fin (m + 1)) Base (m + 1)) *
        (4 ^ (m + 1) + ∑ i : Fin (m + 1), 4 ^ (m - (i : ℕ)) * bb (m + 1) ^ (2 * ((i : ℕ) + 1)) *
          aeval (u (m + 1)) (esymm (Fin (m + 1)) Base ((i : ℕ) + 1))) := by
    simp only [RingHom.coe_coe, ι0, map_mul, map_add, map_sum, aeval_C, aeval_X, Fin.val_last,
      map_pow, map_ofNat]
  have e2 : ∑ k ∈ Finset.range (m + 1 + 1),
      4 ^ (m + 1 - k) * bb (m + 1) ^ (2 * k) * aeval (u (m + 1)) (esymm (Fin (m + 1)) Base k) =
      4 ^ (m + 1) + ∑ i : Fin (m + 1), 4 ^ (m - (i : ℕ)) * bb (m + 1) ^ (2 * ((i : ℕ) + 1)) *
          aeval (u (m + 1)) (esymm (Fin (m + 1)) Base ((i : ℕ) + 1)) := by
    rw [Finset.sum_range_succ', esymm_zero, map_one]
    simp only [Nat.sub_zero, mul_zero, pow_zero, mul_one]
    rw [add_comm (4 ^ (m + 1) : O (m + 1))]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.add_sub_add_right]
  rw [e1, e2]

/-! ## The presented ring -/

theorem adj_nf (m : ℕ) (z : AdjoinRoot (rel m)) :
    ∃ P Q : MvPolynomial (Fin (m + 1)) Base,
      z = AdjoinRoot.of (rel m) P + AdjoinRoot.of (rel m) Q * AdjoinRoot.root (rel m) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hmonic : (rel m).Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hdeg : (rel m).degree = 2 := Polynomial.degree_X_pow_sub_C (by norm_num) _
  have hq : (p %ₘ rel m).degree < 2 := hdeg ▸ Polynomial.degree_modByMonic_lt p hmonic
  have hq1 : (p %ₘ rel m).degree ≤ 1 := Order.le_of_lt_succ hq
  refine ⟨(p %ₘ rel m).coeff 0, (p %ₘ rel m).coeff 1, ?_⟩
  have h1 : AdjoinRoot.mk (rel m) p = AdjoinRoot.mk (rel m) (p %ₘ rel m) := by
    rw [AdjoinRoot.mk_eq_mk]
    have := Polynomial.modByMonic_add_div p (rel m)
    exact ⟨p /ₘ rel m, by linear_combination -this⟩
  rw [h1]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hq1]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

/-- `P ↦ P(e₁, …, eₙ)` as a polynomial in the `Uᵢ`. -/
def esA (n : ℕ) (P : MvPolynomial (Fin n) Base) : MvPolynomial (Fin n) Base :=
  (esymmAlgHom (Fin n) Base n P).val

theorem esA_eq (P : MvPolynomial (Fin n) Base) :
    esA n P = aeval (fun i : Fin n => esymm (Fin n) Base ((i : ℕ) + 1)) P :=
  esymmAlgHom_apply P

theorem esA_injective : Function.Injective (esA n) := fun P Q h =>
  esymmAlgHom_injective Base (by simp) (Subtype.ext h)

theorem esA_rename (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) Base) :
    rename σ (esA n P) = esA n P :=
  ((mem_symmetricSubalgebra _).mp (esymmAlgHom (Fin n) Base n P).prop) σ

theorem esA_surj (a : MvPolynomial (Fin n) Base) (ha : ∀ σ : Equiv.Perm (Fin n), rename σ a = a) :
    ∃ P, esA n P = a := by
  obtain ⟨P, hP⟩ := esymmAlgHom_surjective Base (σ := Fin n) (n := n) (by simp)
    ⟨a, (mem_symmetricSubalgebra a).mpr ha⟩
  exact ⟨P, congrArg Subtype.val hP⟩

theorem ι0_apply (P : MvPolynomial (Fin n) Base) : ι0 n P = aeval (u n) (esA n P) := by
  rw [esA_eq, MvPolynomial.comp_aeval_apply]
  rfl

/-! ## Main theorem -/

theorem flip_w (s : Finset (Fin n)) (hs : Even s.card) {φ : O n →ₐ[Base] O n}
    (hφ : ∀ i, φ (x n i) = if i ∈ s then -x n i * inv1bx n i else x n i) :
    φ (tS n Finset.univ) = tS n Finset.univ := by
  rw [map_tS_of_flip φ hφ]
  simp only [sg, Finset.mem_univ, if_true, Finset.prod_const, hs.neg_one_pow, one_mul]

theorem main_proof : ∀ m : ℕ,
    (∀ σ : Equiv.Perm (Fin (m + 1)), ∃ φ : O (m + 1) →ₐ[Base] O (m + 1),
      ∀ i, φ (x (m + 1) i) = x (m + 1) (σ i)) ∧
    (∀ s : Finset (Fin (m + 1)), Even s.card → ∃ φ : O (m + 1) →ₐ[Base] O (m + 1),
      ∀ i, φ (x (m + 1) i) = if i ∈ s then -x (m + 1) i * inv1bx (m + 1) i else x (m + 1) i) ∧
    ∃ ι : AdjoinRoot (rel m) →ₐ[Base] O (m + 1),
      Function.Injective ι ∧
      (∀ i : Fin (m + 1), ι (AdjoinRoot.of (rel m) (X i)) =
        aeval (u (m + 1)) (esymm (Fin (m + 1)) Base ((i : ℕ) + 1))) ∧
      ι (AdjoinRoot.root (rel m)) =
        ∏ i, (2 * x (m + 1) i - algebraMap Base (O (m + 1)) b * u (m + 1) i) ∧
      ∀ f : O (m + 1), f ∈ ι.range ↔ IsWInvariant (m + 1) f := by
  intro m
  refine ⟨fun σ => ⟨permMap σ, permMap_x σ⟩, fun s _ => ⟨flipMap s, flipMap_x s⟩, ?_⟩
  let ι := AdjoinRoot.liftAlgHom (rel m) (ι0 (m + 1)) (tS (m + 1) Finset.univ) (rel_eval m)
  have hι_of : ∀ P, ι (AdjoinRoot.of (rel m) P) = aeval (u (m + 1)) (esA (m + 1) P) := by
    intro P
    rw [AdjoinRoot.liftAlgHom_of, ι0_apply]
  have hι_root : ι (AdjoinRoot.root (rel m)) = tS (m + 1) Finset.univ :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hι : ∀ P Q, ι (AdjoinRoot.of (rel m) P + AdjoinRoot.of (rel m) Q * AdjoinRoot.root (rel m)) =
      aeval (u (m + 1)) (esA (m + 1) P) + aeval (u (m + 1)) (esA (m + 1) Q) * tS (m + 1) Finset.univ := by
    intro P Q
    rw [map_add, map_mul, hι_of, hι_of, hι_root]
  refine ⟨ι, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨P, Q, rfl⟩ := adj_nf m z
    rw [hι] at hz
    obtain ⟨h1, h2⟩ := uniq 0 _ _ hz
    have hP : P = 0 := esA_injective (by rw [h1, esA, map_zero]; rfl)
    have hQ : Q = 0 := esA_injective (by rw [h2, esA, map_zero]; rfl)
    simp [hP, hQ]
  · intro i
    rw [AdjoinRoot.liftAlgHom_of, ι0, aeval_X]
  · rw [hι_root]
    rfl
  · intro f
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨P, Q, rfl⟩ := adj_nf m z
      change IsWInvariant (m + 1) (ι (AdjoinRoot.of (rel m) P +
        AdjoinRoot.of (rel m) Q * AdjoinRoot.root (rel m)))
      rw [hι]
      constructor
      · intro σ φ hφ
        rw [map_add, map_mul, map_aeval_u_of_perm φ hφ, map_aeval_u_of_perm φ hφ, map_w_of_perm φ hφ,
          esA_rename, esA_rename]
      · intro s φ hs hφ
        rw [map_add, map_mul, map_aeval_u_of_flip φ hφ, map_aeval_u_of_flip φ hφ, flip_w s hs hφ]
    · intro hf
      obtain ⟨c, hc⟩ := NF_all f
      have h1 := proj_univ 0 f c hc hf.2
      have hsym : ∀ σ : Equiv.Perm (Fin (m + 1)),
          rename σ (c ∅) = c ∅ ∧ rename σ (c Finset.univ) = c Finset.univ := by
        intro σ
        have h2 := hf.1 σ (permMap σ) (permMap_x σ)
        rw [h1, map_add, map_mul, map_aeval_u_of_perm _ (permMap_x σ),
          map_aeval_u_of_perm _ (permMap_x σ), map_w_of_perm _ (permMap_x σ)] at h2
        have h3 := uniq 0 (rename σ (c ∅) - c ∅) (rename σ (c Finset.univ) - c Finset.univ)
          (by rw [map_sub, map_sub]; linear_combination h2)
        exact ⟨sub_eq_zero.mp h3.1, sub_eq_zero.mp h3.2⟩
      obtain ⟨P, hP⟩ := esA_surj (c ∅) (fun σ => (hsym σ).1)
      obtain ⟨Q, hQ⟩ := esA_surj (c Finset.univ) (fun σ => (hsym σ).2)
      refine ⟨AdjoinRoot.of (rel m) P + AdjoinRoot.of (rel m) Q * AdjoinRoot.root (rel m), ?_⟩
      change ι _ = f
      rw [hι, hP, hQ, h1]

end Proof

end

end OMA.S_mo_446412

theorem OMA.solution : type_of% @OMA.S_mo_446412.main := OMA.S_mo_446412.main_proof
