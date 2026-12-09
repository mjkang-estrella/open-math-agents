import OMAStatements.S_mo_160992

namespace OMA.S_mo_160992

open PowerSeries
open scoped Matrix

noncomputable section

variable {k : Type*} [Field k]

private lemma coeff_mul_range (n : ℕ) (f g : PowerSeries k) :
    coeff n (f * g) = ∑ j ∈ Finset.range (n + 1), coeff j f * coeff (n - j) g :=
  (PowerSeries.coeff_mul n f g).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => coeff p.1 f * coeff p.2 g) n)

private lemma coeff_mul_small (f g : PowerSeries k) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g ∧
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  simp [coeff_mul_range, Finset.sum_range_succ]

private def supportedRing : Subalgebra k (PowerSeries k) where
  carrier := {f | coeff 1 f = 0 ∧ coeff 2 f = 0 ∧ coeff 5 f = 0}
  mul_mem' := by
    rintro f g ⟨f1, f2, f5⟩ ⟨g1, g2, g5⟩
    change coeff 1 (f * g) = 0 ∧ coeff 2 (f * g) = 0 ∧ coeff 5 (f * g) = 0
    simp [coeff_mul_range, Finset.sum_range_succ,
      f1, f2, f5, g1, g2, g5]
  add_mem' := by
    rintro f g ⟨f1, f2, f5⟩ ⟨g1, g2, g5⟩
    change coeff 1 (f + g) = 0 ∧ coeff 2 (f + g) = 0 ∧ coeff 5 (f + g) = 0
    simp [f1, f2, f5, g1, g2, g5]
  algebraMap_mem' := by
    intro a
    change coeff 1 (C a) = 0 ∧ coeff 2 (C a) = 0 ∧ coeff 5 (C a) = 0
    simp
  zero_mem' := by simp
  one_mem' := by simp [coeff_one]

private lemma param_le_supported : ParamRing k ≤ supportedRing := by
  apply Algebra.adjoin_le
  intro f hf
  change coeff 1 f = 0 ∧ coeff 2 f = 0 ∧ coeff 5 f = 0
  rcases hf with (rfl | rfl) | ⟨g, rfl⟩
  · norm_num [coeff_X_pow]
  · norm_num [coeff_X_pow]
  · norm_num [coeff_X_pow_mul']

private def tailScalar (f : PowerSeries k) : ParamRing k :=
  ⟨X ^ 6 * f, Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)⟩

private lemma coeff_param_1 (r : ParamRing k) : coeff 1 (r : PowerSeries k) = 0 :=
  (param_le_supported r.property).1

private lemma coeff_param_2 (r : ParamRing k) : coeff 2 (r : PowerSeries k) = 0 :=
  (param_le_supported r.property).2.1

private lemma split_tail (f : PowerSeries k) (n : ℕ) :
    ∃ g : PowerSeries k, f = (∑ j ∈ Finset.range n, C (coeff j f) * X ^ j) + X ^ n * g := by
  have h : (X : PowerSeries k) ^ n ∣ (f - ∑ j ∈ Finset.range n, C (coeff j f) * X ^ j) := by
    rw [X_pow_dvd_iff]
    intro i hi
    simp [hi]
  obtain ⟨g, hg⟩ := h
  exact ⟨g, sub_eq_iff_eq_add'.mp hg⟩

private def e (i : Fin 2) : Fin 2 → PowerSeries k := Pi.single i 1
private def u : Fin 2 → PowerSeries k := ![X, X ^ 2]
private def w : Fin 2 → PowerSeries k := ![X ^ 2, 0]

private lemma e_zero : (e 0 : Fin 2 → PowerSeries k) = ![1, 0] := by
  ext i : 1
  fin_cases i <;> simp [e]

private lemma e_one : (e 1 : Fin 2 → PowerSeries k) = ![0, 1] := by
  ext i : 1
  fin_cases i <;> simp [e]

private lemma e_mem (b : Bool) (i : Fin 2) : e i ∈ lattice k b := by
  apply Submodule.subset_span
  fin_cases i <;> simp [e_zero, e_one]

private lemma u_mem (b : Bool) : u ∈ lattice k b := by
  apply Submodule.subset_span
  simp [u]

private lemma w_mem : w ∈ lattice k true := by
  apply Submodule.subset_span
  simp [w]

private lemma tail_mem (b : Bool) (v : Fin 2 → PowerSeries k) :
    (fun i => X ^ 3 * v i) ∈ lattice k b :=
  Submodule.subset_span (Or.inr ⟨v, rfl⟩)

private def good (b : Bool) (v : Fin 2 → PowerSeries k) : Prop :=
  coeff 1 (v 1) = 0 ∧ coeff 2 (v 1) = coeff 1 (v 0) ∧
    (b = false → coeff 2 (v 0) = 0)

private def goodModule (b : Bool) : Submodule (ParamRing k) (Fin 2 → PowerSeries k) where
  carrier := {v | good b v}
  zero_mem' := by simp [good]
  add_mem' := by
    intro v z hv hz
    change good b v at hv
    change good b z at hz
    obtain ⟨v1, v2, v0⟩ := hv
    obtain ⟨z1, z2, z0⟩ := hz
    change good b (v + z)
    exact ⟨by simp [v1, z1], by simp [v2, z2], fun h => by simp [v0 h, z0 h]⟩
  smul_mem' := by
    intro a v hv
    change good b v at hv
    change good b (a • v)
    have h1 (f : PowerSeries k) : coeff 1 ((a : PowerSeries k) * f) =
        coeff 0 (a : PowerSeries k) * coeff 1 f := by
      rw [(coeff_mul_small _ _).1, coeff_param_1, zero_mul, add_zero]
    have h2 (f : PowerSeries k) : coeff 2 ((a : PowerSeries k) * f) =
        coeff 0 (a : PowerSeries k) * coeff 2 f := by
      rw [(coeff_mul_small _ _).2, coeff_param_1, coeff_param_2, zero_mul, zero_mul,
        add_zero, add_zero]
    obtain ⟨v1, v2, v0⟩ := hv
    exact ⟨by change coeff 1 ((a : PowerSeries k) * v 1) = 0; rw [h1, v1, mul_zero],
      by change coeff 2 ((a : PowerSeries k) * v 1) = coeff 1 ((a : PowerSeries k) * v 0)
         rw [h2, h1, v2],
      fun h => by change coeff 2 ((a : PowerSeries k) * v 0) = 0; rw [h2, v0 h, mul_zero]⟩

private lemma lattice_le_good (b : Bool) : lattice k b ≤ goodModule b := by
  apply Submodule.span_le.mpr
  intro v hv
  change good b v
  rcases hv with (hv | hv) | ⟨z, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num [good, coeff_X_pow, coeff_X]
  · cases b <;> simp_all [good, coeff_X_pow]
  · norm_num [good, coeff_X_pow_mul']

private def cScalar (a : k) : ParamRing k := algebraMap k (ParamRing k) a

private lemma lattice_iff_good (b : Bool) (v : Fin 2 → PowerSeries k) :
    v ∈ lattice k b ↔ good b v := by
  refine ⟨fun hv => lattice_le_good b hv, fun hv => ?_⟩
  obtain ⟨v1, v2, v0⟩ := hv
  let low : Fin 2 → PowerSeries k :=
    cScalar (coeff 0 (v 0)) • e 0 + cScalar (coeff 0 (v 1)) • e 1 +
      cScalar (coeff 1 (v 0)) • u + cScalar (coeff 2 (v 0)) • w
  have hlow : low ∈ lattice k b := by
    apply Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (e_mem b 0)
    · exact Submodule.smul_mem _ _ (e_mem b 1)
    · exact Submodule.smul_mem _ _ (u_mem b)
    · cases b
      · rw [v0 rfl, show cScalar (0 : k) = 0 from map_zero _]
        simp
      · exact Submodule.smul_mem _ _ w_mem
  have ht (i : Fin 2) : (X : PowerSeries k) ^ 3 ∣ (v - low) i := by
    rw [X_pow_dvd_iff]
    intro n hn
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> fin_cases i <;>
      simp [low, cScalar, PowerSeries.smul_eq_C_mul, e_zero, e_one,
        u, w, coeff_X_pow, v1, v2]
  choose z hz using ht
  have hz' : v - low = fun i => X ^ 3 * z i := funext hz
  have htail : v - low ∈ lattice k b := hz' ▸ tail_mem b z
  exact sub_add_cancel v low ▸ Submodule.add_mem _ htail hlow
private def std (b : Bool) (j : Fin 2) : lattice k b := ⟨e j, e_mem b j⟩

private def matrixOf {b c : Bool} (f : lattice k b →ₗ[ParamRing k] lattice k c) :
    Matrix (Fin 2) (Fin 2) (PowerSeries k) := fun i j => (f (std b j)).1 i

private lemma scaled_vec (b : Bool) (v : lattice k b) :
    tailScalar (1 : PowerSeries k) • v =
      tailScalar (v.1 0) • std b 0 + tailScalar (v.1 1) • std b 1 := by
  apply Subtype.ext
  ext i : 1
  fin_cases i <;> simp [std, e_zero, e_one, Subalgebra.smul_def, tailScalar]

private lemma matrixOf_apply {b c : Bool} (f : lattice k b →ₗ[ParamRing k] lattice k c)
    (v : lattice k b) : (matrixOf f).mulVec v.1 = (f v).1 := by
  ext i : 1
  have h := congrArg (fun z : lattice k c => z.1 i) (congrArg f (scaled_vec b v))
  simp only [map_smul, map_add, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, Subalgebra.smul_def, tailScalar, mul_one, smul_eq_mul] at h
  apply mul_left_cancel₀ (show (X : PowerSeries k) ^ 6 ≠ 0 from pow_ne_zero _ X_ne_zero)
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixOf]
  ring

private lemma matrixOf_injective {b c : Bool} :
    Function.Injective (matrixOf (k := k) (b := b) (c := c)) := by
  intro f g h
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (matrixOf_apply f v).symm.trans ((congrArg (fun A => A.mulVec v.1) h).trans
    (matrixOf_apply g v))

private def matrixEnd (b : Bool) :
    Module.End (ParamRing k) (lattice k b) →+* Matrix (Fin 2) (Fin 2) (PowerSeries k) where
  toFun := matrixOf
  map_one' := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [matrixOf, std, Module.End.one_apply, e_zero, e_one]
  map_zero' := by
    ext i j : 1
    rfl
  map_add' := by
    intro f g
    ext i j : 1
    rfl
  map_mul' := by
    intro f g
    ext i j : 1
    change (f (g (std b j))).1 i = (matrixOf f * matrixOf g) i j
    rw [← matrixOf_apply f]
    rfl

private def matrixAction {b : Bool} (A : Matrix (Fin 2) (Fin 2) (PowerSeries k))
    (hA : ∀ v ∈ lattice k b, A.mulVec v ∈ lattice k b) :
    Module.End (ParamRing k) (lattice k b) where
  toFun v := ⟨A.mulVec v.1, hA _ v.2⟩
  map_add' := by
    intro v z
    apply Subtype.ext
    exact Matrix.mulVec_add A v.1 z.1
  map_smul' := by
    intro a v
    apply Subtype.ext
    change A.mulVec ((a : PowerSeries k) • v.1) = (a : PowerSeries k) • A.mulVec v.1
    exact Matrix.mulVec_smul A (a : PowerSeries k) v.1

private lemma matrixEnd_action {b : Bool} (A : Matrix (Fin 2) (Fin 2) (PowerSeries k))
    (hA : ∀ v ∈ lattice k b, A.mulVec v ∈ lattice k b) : matrixEnd b (matrixAction A hA) = A := by
  ext i j : 1
  change A.mulVec (e j) i = A i j
  fin_cases j <;> simp [e_zero, e_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma mulVec_e (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) (j : Fin 2) :
    A.mulVec (e j) = fun i => A i j := by
  funext i
  fin_cases j <;> simp [e_zero, e_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_u (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) (i : Fin 2) :
    A.mulVec u i = A i 0 * X + A i 1 * X ^ 2 := by
  simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_w (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) (i : Fin 2) :
    A.mulVec w i = A i 0 * X ^ 2 := by
  simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma col_conditions {b : Bool} (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) (j : Fin 2) :
    good b (A.mulVec (e j)) ↔
      coeff 1 (A 1 j) = 0 ∧ coeff 2 (A 1 j) = coeff 1 (A 0 j) ∧
        (b = false → coeff 2 (A 0 j) = 0) := by
  rw [mulVec_e]
  rfl

private lemma u_conditions {b : Bool} (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    good b (A.mulVec u) ↔
      coeff 0 (A 1 0) = 0 ∧ coeff 1 (A 1 0) + coeff 0 (A 1 1) = coeff 0 (A 0 0) ∧
        (b = false → coeff 1 (A 0 0) + coeff 0 (A 0 1) = 0) := by
  have shift1 (f : PowerSeries k) : coeff 1 (f * X) = coeff 0 f := coeff_succ_mul_X 0 f
  have shift2 (f : PowerSeries k) : coeff 2 (f * X) = coeff 1 f := coeff_succ_mul_X 1 f
  simp [good, mulVec_u, shift1, shift2, coeff_mul_X_pow']

private lemma w_conditions (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    good true (A.mulVec w) ↔ coeff 0 (A 1 0) = 0 := by
  simp [good, mulVec_w, coeff_mul_X_pow']

private lemma block_eq_iff {n : ℕ} {A : Matrix (Fin 2) (Fin 2) (PowerSeries k)}
    (a b c d : k) : block n A = !![a, b; c, d] ↔
      coeff n (A 0 0) = a ∧ coeff n (A 0 1) = b ∧
        coeff n (A 1 0) = c ∧ coeff n (A 1 1) = d := by
  constructor
  · intro h
    exact ⟨congrFun₂ h 0 0, congrFun₂ h 0 1, congrFun₂ h 1 0, congrFun₂ h 1 1⟩
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j : 1
    fin_cases i <;> fin_cases j
    exacts [h00, h01, h10, h11]

private lemma matrix_cond_iff (b : Bool) (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    ((∀ j, good b (A.mulVec (e j))) ∧ good b (A.mulVec u)) ↔ coefficientOrder b A := by
  simp only [Fin.forall_fin_two, col_conditions, u_conditions]
  cases b
  · simp only [eq_self, true_implies, coefficientOrder, Bool.false_eq_true, if_false, block_eq_iff]
    constructor
    · rintro ⟨⟨⟨h10, h20, h00⟩, ⟨h11, h21, h01⟩⟩, hz, ha, hb⟩
      refine ⟨coeff 0 (A 0 0), coeff 0 (A 0 1), coeff 1 (A 0 1), ?_⟩
      simp [h10, h20, h00, h11, h21, h01, hz, eq_neg_of_add_eq_zero_left hb,
        show coeff 0 (A 1 1) = coeff 0 (A 0 0) by simpa [h10] using ha]
    · rintro ⟨a, d, c, ⟨h00, h01, h10, h11⟩, ⟨q00, q01, q10, q11⟩, r00, r01, r10, r11⟩
      simp [h00, h01, h10, h11, q00, q01, q10, q11, r00, r01, r10, r11]
  · simp only [Bool.true_eq_false, false_implies, and_true, coefficientOrder,
      if_true, block_eq_iff]
    constructor
    · rintro ⟨⟨⟨h10, h20⟩, ⟨h11, h21⟩⟩, hz, ha⟩
      refine ⟨coeff 0 (A 0 0), coeff 0 (A 0 1), coeff 1 (A 0 0), coeff 1 (A 0 1),
        coeff 2 (A 0 0), coeff 2 (A 0 1), ?_⟩
      simp [h10, h20, h11, h21, hz,
        show coeff 0 (A 1 1) = coeff 0 (A 0 0) by simpa [h10] using ha]
    · rintro ⟨a, d, c, e', f, g, ⟨h00, h01, h10, h11⟩, ⟨q00, q01, q10, q11⟩,
        r00, r01, r10, r11⟩
      simp [h00, h10, h11, q00, q01, q10, q11, r10, r11]

private lemma matrix_preserves_iff (b : Bool) (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    (∀ v ∈ lattice k b, A.mulVec v ∈ lattice k b) ↔ coefficientOrder b A := by
  rw [← matrix_cond_iff]
  constructor
  · intro h
    exact ⟨fun j => (lattice_iff_good b _).mp (h _ (e_mem b j)),
      (lattice_iff_good b _).mp (h _ (u_mem b))⟩
  · rintro ⟨he, hu⟩ v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with (hv | hv) | ⟨z, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact (lattice_iff_good _ _).mpr (by simpa only [e_zero] using he 0)
        · exact (lattice_iff_good _ _).mpr (by simpa only [e_one] using he 1)
        · exact (lattice_iff_good _ _).mpr hu
      · cases b
        · simp at hv
        · have : v = (w : Fin 2 → PowerSeries k) := by simpa [w] using hv
          subst v
          exact (lattice_iff_good _ _).mpr ((w_conditions A).mpr ((u_conditions A).mp hu).1)
      · change A.mulVec ((X : PowerSeries k) ^ 3 • z) ∈ lattice k b
        rw [Matrix.mulVec_smul]
        exact tail_mem b _
    | zero => simp
    | add v z _ _ hv hz => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hv hz
    | smul a z _ hz =>
      change A.mulVec ((a : PowerSeries k) • z) ∈ lattice k b
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ a hz

private lemma matrix_range_iff (b : Bool) (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    A ∈ Set.range (matrixEnd b) ↔ coefficientOrder b A := by
  rw [← matrix_preserves_iff]
  constructor
  · rintro ⟨f, rfl⟩ v hv
    change (matrixOf f).mulVec v ∈ lattice k b
    rw [matrixOf_apply f ⟨v, hv⟩]
    exact (f ⟨v, hv⟩).2
  · intro h
    exact ⟨matrixAction A h, matrixEnd_action A h⟩
private lemma finite_lattice (b : Bool) : Module.Finite (ParamRing k) (lattice k b) := by
  classical
  rw [Module.Finite.iff_fg, Submodule.fg_def]
  let first : Set (Fin 2 → PowerSeries k) :=
    {![1, 0], ![0, 1], ![X, X ^ 2]} ∪ (if b then {![X ^ 2, 0]} else ∅)
  let extras := Set.range fun ij : Fin 3 × Fin 2 => (X : PowerSeries k) ^ (3 + ij.1.val) • e (k := k) ij.2
  have hfirst : first.Finite := by cases b <;> simp [first]
  refine ⟨first ∪ extras, hfirst.union (Set.finite_range _), le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro v (hv | ⟨⟨i, j⟩, rfl⟩)
    · exact Submodule.subset_span (Or.inl hv)
    · change (X : PowerSeries k) ^ (3 + i.val) • e j ∈ lattice k b
      rw [pow_add, mul_smul]
      exact tail_mem b _
  · let P := Submodule.span (ParamRing k) (first ∪ extras)
    apply Submodule.span_le.mpr
    rintro v (hv | ⟨v, rfl⟩)
    · exact Submodule.subset_span (Or.inl hv)
    · have hstd (j : Fin 2) : e j ∈ P := by
        apply Submodule.subset_span
        fin_cases j <;> simp [first, e_zero, e_one]
      have hex (i : Fin 3) (j : Fin 2) : (X : PowerSeries k) ^ (3 + i.val) • e j ∈ P :=
        Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩)
      have ht (j : Fin 2) : (X ^ 3 * v j) • e j ∈ P := by
        obtain ⟨q, hq⟩ := split_tail (v j) 3
        have hm : cScalar (coeff 0 (v j)) • ((X : PowerSeries k) ^ 3 • e j) +
            cScalar (coeff 1 (v j)) • ((X : PowerSeries k) ^ 4 • e j) +
            cScalar (coeff 2 (v j)) • ((X : PowerSeries k) ^ 5 • e j) +
            tailScalar q • e j ∈ P :=
          P.add_mem (P.add_mem (P.add_mem (P.smul_mem _ (hex 0 j))
            (P.smul_mem _ (hex 1 j))) (P.smul_mem _ (hex 2 j))) (P.smul_mem _ (hstd j))
        convert hm using 1
        ext i : 1
        simp only [Subalgebra.smul_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cScalar,
          tailScalar, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply]
        nth_rw 1 [hq]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one]
        ring
      have hvec : (fun i => (X : PowerSeries k) ^ 3 * v i) =
          (X ^ 3 * v 0) • e 0 + (X ^ 3 * v 1) • e 1 := by
        ext i : 1
        fin_cases i <;> simp [e_zero, e_one]
      change (fun i => (X : PowerSeries k) ^ 3 * v i) ∈ P
      rw [hvec]
      exact P.add_mem (ht 0) (ht 1)

private def tailEmbed (b : Bool) : lattice k b →ₗ[ParamRing k] (Fin 2 → ParamRing k) where
  toFun v i := tailScalar (v.1 i)
  map_add' := by
    intro v z
    funext i
    apply Subtype.ext
    exact mul_add _ _ _
  map_smul' := by
    intro a v
    funext i
    apply Subtype.ext
    change X ^ 6 * ((a : PowerSeries k) * v.1 i) = (a : PowerSeries k) * (X ^ 6 * v.1 i)
    ring

private def basisEmbed (b : Bool) : (Fin 2 → ParamRing k) →ₗ[ParamRing k] lattice k b where
  toFun v := v 0 • std b 0 + v 1 • std b 1
  map_add' := by
    intro v z
    change (v 0 + z 0) • std b 0 + (v 1 + z 1) • std b 1 = _
    rw [add_smul, add_smul]
    abel
  map_smul' := by
    intro a v
    simp [smul_add, mul_smul]

private lemma basisEmbed_apply (b : Bool) (v : Fin 2 → ParamRing k) (i : Fin 2) :
    (basisEmbed b v).1 i = v i := by
  fin_cases i <;> simp [basisEmbed, std, e_zero, e_one, Subalgebra.smul_def]

private lemma rank_lattice (b : Bool) : Module.rank (ParamRing k) (lattice k b) = 2 := by
  have hi : Function.Injective (tailEmbed (k := k) b) := by
    intro v z h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun a : Fin 2 → ParamRing k => (a i : PowerSeries k)) h
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hi
  have hj : Function.Injective (basisEmbed (k := k) b) := by
    intro v z h
    funext i
    apply Subtype.ext
    simpa only [basisEmbed_apply] using congrArg (fun a : lattice k b => a.1 i) h
  have h₁ := (tailEmbed (k := k) b).rank_le_of_injective hi
  have h₂ := (basisEmbed (k := k) b).rank_le_of_injective hj
  rw [rank_fin_fun] at h₁ h₂
  exact le_antisymm h₁ h₂

private lemma mulVec_dvd (A : Matrix (Fin 2) (Fin 2) (PowerSeries k))
    {n : ℕ} {v : Fin 2 → PowerSeries k} (h : ∀ i, (X : PowerSeries k) ^ n ∣ v i) :
    ∀ i, (X : PowerSeries k) ^ n ∣ A.mulVec v i := by
  choose z hz using h
  have hvec : v = (X : PowerSeries k) ^ n • z := funext hz
  rw [hvec, Matrix.mulVec_smul]
  exact fun i => dvd_mul_right _ _

private lemma not_iso : ¬ Nonempty (lattice k false ≃ₗ[ParamRing k] lattice k true) := by
  rintro ⟨iso⟩
  let z : lattice k true := ⟨w, w_mem⟩
  have hwdiv (i : Fin 2) : (X : PowerSeries k) ^ 2 ∣ z.1 i := by
    fin_cases i <;> simp [z, w]
  have hdiv := mulVec_dvd (matrixOf iso.symm.toLinearMap) hwdiv
  rw [matrixOf_apply] at hdiv
  have hz := (lattice_iff_good false _).mp (iso.symm z).2
  have hdiv3 (i : Fin 2) : (X : PowerSeries k) ^ 3 ∣ (iso.symm z).1 i := by
    rw [X_pow_dvd_iff]
    intro j hj
    by_cases h : j < 2
    · exact (X_pow_dvd_iff.mp (hdiv i)) j h
    have : j = 2 := by omega
    subst j
    fin_cases i
    · exact hz.2.2 rfl
    · exact hz.2.1.trans ((X_pow_dvd_iff.mp (hdiv 0)) 1 (by decide))
  have hcontr := mulVec_dvd (matrixOf iso.toLinearMap) hdiv3 0
  rw [matrixOf_apply] at hcontr
  change (X : PowerSeries k) ^ 3 ∣ (iso (iso.symm z)).1 0 at hcontr
  rw [LinearEquiv.apply_symm_apply] at hcontr
  have := (X_pow_dvd_iff.mp hcontr) 2 (by decide)
  simp [z, w, coeff_X_pow] at this
private def constantMatrix : Matrix (Fin 2) (Fin 2) (PowerSeries k) →+*
    Matrix (Fin 2) (Fin 2) k := (constantCoeff (R := k)).mapMatrix

private lemma constantMatrix_block (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    constantMatrix A = block 0 A := by
  ext i j
  exact (coeff_zero_eq_constantCoeff_apply _).symm

private lemma zero_of_idem_zero_constant (A : Matrix (Fin 2) (Fin 2) (PowerSeries k))
    (hidem : A * A = A) (hzero : constantMatrix A = 0) : A = 0 := by
  have hdiv (i j : Fin 2) : (X : PowerSeries k) ∣ A i j := by
    rw [X_dvd_iff]
    exact congrFun₂ hzero i j
  choose B hB using hdiv
  let Bm : Matrix (Fin 2) (Fin 2) (PowerSeries k) := B
  have hB' : A = (X : PowerSeries k) • Bm := by
    ext i j : 1
    exact hB i j
  have hpow (n : ℕ) : ∃ D : Matrix (Fin 2) (Fin 2) (PowerSeries k),
      A = (X : PowerSeries k) ^ n • D := by
    induction n with
    | zero => exact ⟨A, by simp⟩
    | succ n ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨D * Bm, ?_⟩
      calc
        A = A * A := hidem.symm
        _ = ((X : PowerSeries k) ^ n • D) * (X • Bm) := congrArg₂ (· * ·) hD hB'
        _ = (X : PowerSeries k) ^ (n + 1) • (D * Bm) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
  ext i j n
  obtain ⟨D, hD⟩ := hpow (n + 1)
  have hd : (X : PowerSeries k) ^ (n + 1) ∣ A i j := ⟨D i j, congrFun₂ hD i j⟩
  exact (X_pow_dvd_iff.mp hd n (by omega)).trans (by simp)

private lemma triangular_idem (a b : k) (h : (!![a, b; 0, a] : Matrix (Fin 2) (Fin 2) k) *
    !![a, b; 0, a] = !![a, b; 0, a]) : (!![a, b; 0, a] : Matrix (Fin 2) (Fin 2) k) = 0 ∨
    (!![a, b; 0, a] : Matrix (Fin 2) (Fin 2) k) = 1 := by
  have ha : a * a = a := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun₂ h 0 0
  have hb : a * b + b * a = b := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun₂ h 0 1
  have hprod : a * (a - 1) = 0 := by rw [mul_sub, ha, mul_one, sub_self]
  rcases mul_eq_zero.mp hprod with rfl | ha1
  · have : b = 0 := by simpa using hb.symm
    subst b
    left
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have : a = 1 := sub_eq_zero.mp ha1
    subst a
    have : b = 0 := by linear_combination hb
    subst b
    right
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private lemma indecomp (b : Bool) (E : Module.End (ParamRing k) (lattice k b)) (hE : E * E = E) :
    E = 0 ∨ E = 1 := by
  let A := matrixEnd b E
  have hA : A * A = A := by rw [← map_mul, hE]
  have shape : ∃ a d : k, constantMatrix A = !![a, d; 0, a] := by
    have h := (matrix_range_iff b A).mp ⟨E, rfl⟩
    rw [constantMatrix_block]
    cases b
    · obtain ⟨a, d, _, hd, _, _⟩ := h
      exact ⟨a, d, hd⟩
    · obtain ⟨a, d, _, _, _, _, hd, _, _⟩ := h
      exact ⟨a, d, hd⟩
  obtain ⟨a, d, hshape⟩ := shape
  have hlow : constantMatrix A * constantMatrix A = constantMatrix A := by rw [← map_mul, hA]
  rw [hshape] at hlow
  rcases triangular_idem a d hlow with h | h
  · left
    exact matrixOf_injective ((zero_of_idem_zero_constant A hA (hshape.trans h)).trans
      (map_zero (matrixEnd b)).symm)
  · right
    have hcomp : (1 - A) * (1 - A) = 1 - A := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hA, sub_self, sub_zero]
    have hz : constantMatrix (1 - A) = 0 := by rw [map_sub, map_one, hshape, h, sub_self]
    have hA1 : A = 1 := (sub_eq_zero.mp (zero_of_idem_zero_constant _ hcomp hz)).symm
    exact matrixOf_injective (hA1.trans (map_one (matrixEnd b)).symm)
private lemma supported_le_param : (supportedRing : Subalgebra k (PowerSeries k)) ≤ ParamRing k := by
  intro f hf
  change coeff 1 f = 0 ∧ coeff 2 f = 0 ∧ coeff 5 f = 0 at hf
  obtain ⟨g, hg⟩ := split_tail f 6
  have hs : (X : PowerSeries k) ^ 3 ∈ ParamRing k := Algebra.subset_adjoin (Or.inl (Or.inl rfl))
  have ht : (X : PowerSeries k) ^ 4 ∈ ParamRing k := Algebra.subset_adjoin (Or.inl (Or.inr rfl))
  have hc (a : k) : C a ∈ ParamRing k := (ParamRing k).algebraMap_mem a
  have heq : f = C (coeff 0 f) + C (coeff 3 f) * X ^ 3 + C (coeff 4 f) * X ^ 4 + X ^ 6 * g := by
    calc
      f = _ := hg
      _ = _ := by simp [Finset.sum_range_succ, hf.1, hf.2.1, hf.2.2]
  rw [heq]
  exact (ParamRing k).add_mem ((ParamRing k).add_mem ((ParamRing k).add_mem (hc _) ((ParamRing k).mul_mem (hc _) hs))
    ((ParamRing k).mul_mem (hc _) ht)) (tailScalar g).2

private def tripleImage (a b c : PowerSeries k) : PowerSeries k :=
  expand 3 (by decide) a + X ^ 4 * expand 3 (by decide) b + X ^ 8 * expand 3 (by decide) c

private lemma coeff_expand_three (f : PowerSeries k) (n : ℕ) :
    coeff n (expand 3 (by decide) f) = if 3 ∣ n then coeff (n / 3) f else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    simp
  · exact coeff_expand_of_not_dvd 3 (by decide) f h

private lemma coeff_triple_zero (a b c : PowerSeries k) :
    coeff 1 (tripleImage a b c) = 0 ∧ coeff 2 (tripleImage a b c) = 0 ∧
      coeff 5 (tripleImage a b c) = 0 := by
  norm_num [tripleImage, coeff_expand_three, coeff_X_pow_mul']

private lemma coeff_triple_a (a b c : PowerSeries k) (m : ℕ) :
    coeff (3 * m) (tripleImage a b c) = coeff m a := by
  have hk (r : ℕ) (hr : r = 4 ∨ r = 8) (hs : r ≤ 3 * m) : ¬ 3 ∣ 3 * m - r := by
    rcases hr with rfl | rfl <;> omega
  simp only [tripleImage, map_add, coeff_X_pow_mul', coeff_expand_three]
  split_ifs <;> simp_all

private lemma coeff_triple_b (a b c : PowerSeries k) (m : ℕ) :
    coeff (3 * m + 4) (tripleImage a b c) = coeff m b := by
  have h1 : ¬ 3 ∣ 3 * m + 4 := by omega
  have h2 (h : 4 ≤ 3 * m) : ¬ 3 ∣ 3 * m - 4 := by omega
  by_cases hm : 4 ≤ 3 * m
  · simp [tripleImage, coeff_expand_three, coeff_X_pow_mul', h1, hm, h2 hm,
      show 4 ≤ 3 * m + 4 by omega]
  · simp [tripleImage, coeff_expand_three, coeff_X_pow_mul', h1, hm,
      show 4 ≤ 3 * m + 4 by omega]

private lemma coeff_triple_c (a b c : PowerSeries k) (m : ℕ) :
    coeff (3 * m + 8) (tripleImage a b c) = coeff m c := by
  have h1 : ¬ 3 ∣ 3 * m + 8 := by omega
  have h2 : ¬ 3 ∣ 3 * m + 1 := by omega
  simp [tripleImage, coeff_expand_three, coeff_X_pow_mul', h1, h2,
    show 4 ≤ 3 * m + 8 by omega, show 8 ≤ 3 * m + 8 by omega]

private lemma triple_zero {a b c : PowerSeries k} (h : tripleImage a b c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_⟩
  · rw [← coeff_triple_a a b c n, h]
    simp
  · rw [← coeff_triple_b a b c n, h]
    simp
  · rw [← coeff_triple_c a b c n, h]
    simp

private lemma exists_tripleImage (f : PowerSeries k) (hf : f ∈ supportedRing) :
    ∃ a b c, tripleImage a b c = f := by
  change coeff 1 f = 0 ∧ coeff 2 f = 0 ∧ coeff 5 f = 0 at hf
  let a := PowerSeries.mk fun m => coeff (3 * m) f
  let b := PowerSeries.mk fun m => coeff (3 * m + 4) f
  let c := PowerSeries.mk fun m => coeff (3 * m + 8) f
  refine ⟨a, b, c, PowerSeries.ext fun n => ?_⟩
  have hc : n = 1 ∨ n = 2 ∨ n = 5 ∨ (∃ m, n = 3 * m) ∨
      (∃ m, n = 3 * m + 4) ∨ (∃ m, n = 3 * m + 8) := by
    by_cases h : n % 3 = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n / 3, by omega⟩)))
    by_cases h' : n % 3 = 1
    · by_cases hb : n < 4
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(n - 4) / 3, by omega⟩))))
    by_cases hc : n < 8
    · by_cases hd : n = 2
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(n - 8) / 3, by omega⟩))))
  rcases hc with rfl | rfl | rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact (coeff_triple_zero a b c).1.trans hf.1.symm
  · exact (coeff_triple_zero a b c).2.1.trans hf.2.1.symm
  · exact (coeff_triple_zero a b c).2.2.trans hf.2.2.symm
  · simp [coeff_triple_a, a]
  · simp [coeff_triple_b, b]
  · simp [coeff_triple_c, c]
private abbrev Coeffs (k : Type*) := MvPowerSeries (Fin 1) k

private def unary : Coeffs k ≃ₐ[k] PowerSeries k :=
  MvPowerSeries.renameEquiv k (Equiv.ofUnique (Fin 1) Unit)

private lemma unary_X : unary (MvPowerSeries.X 0 : Coeffs k) = X :=
  MvPowerSeries.rename_X _ _

private def polynomialEquation : Polynomial (Coeffs k) :=
  Polynomial.X ^ 3 + Polynomial.C ((MvPowerSeries.X 0 : Coeffs k) ^ 4)

private lemma equation_degree : (polynomialEquation (k := k)).natDegree = 3 :=
  Polynomial.natDegree_X_pow_add_C

private lemma equation_monic : (polynomialEquation (k := k)).Monic :=
  Polynomial.monic_X_pow_add_C _ (by decide)

private abbrev variableIdeal (k : Type*) [Field k] : Ideal (Coeffs k) :=
  Ideal.span (Set.range MvPowerSeries.X)

private lemma equation_distinguished : (polynomialEquation (k := k)).IsDistinguishedAt (variableIdeal k) := by
  refine ⟨⟨?_⟩, equation_monic⟩
  intro n hn
  rw [equation_degree] at hn
  simp only [polynomialEquation, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt hn),
    zero_add, Polynomial.coeff_C]
  split_ifs
  · exact (variableIdeal k).pow_mem_of_mem (Ideal.subset_span (Set.mem_range_self (0 : Fin 1)))
      4 (by decide)
  · exact zero_mem _

private def polyEval : Polynomial (Coeffs k) →ₐ[k] PowerSeries k where
  __ := Polynomial.eval₂RingHom ((expand 3 (by decide)).comp unary.toAlgHom).toRingHom (-X ^ 4)
  commutes' r := by
    change Polynomial.eval₂ ((expand 3 (by decide)).comp unary.toAlgHom).toRingHom
      (-X ^ 4) (algebraMap k (Polynomial (Coeffs k)) r) = _
    rw [Polynomial.algebraMap_apply, Polynomial.eval₂_C]
    change (expand 3 (by decide)) (unary (algebraMap k (Coeffs k) r)) = _
    rw [unary.commutes, (expand 3 (by decide)).commutes]

private lemma polyEval_C (a : Coeffs k) : polyEval (Polynomial.C a) = expand 3 (by decide) (unary a) := by
  exact Polynomial.eval₂_C _ _

private lemma polyEval_X : polyEval (Polynomial.X : Polynomial (Coeffs k)) = -X ^ 4 := by
  exact Polynomial.eval₂_X _ _

private lemma eval_equation : polyEval (polynomialEquation (k := k)) = 0 := by
  rw [polynomialEquation, map_add, map_pow, polyEval_X, polyEval_C, map_pow, unary_X,
    map_pow, expand_X]
  ring

private def polyTriple (a b c : Coeffs k) : Polynomial (Coeffs k) :=
  Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2

private lemma polyEval_triple (a b c : Coeffs k) :
    polyEval (polyTriple a b c) = tripleImage (unary a) (-unary b) (unary c) := by
  simp only [polyTriple, tripleImage, map_add, map_mul, map_pow, polyEval_C, polyEval_X, map_neg]
  ring

private lemma eval_normal_form (p : Polynomial (Coeffs k)) :
    let q := p %ₘ polynomialEquation
    p %ₘ polynomialEquation = polyTriple (q.coeff 0) (q.coeff 1) (q.coeff 2) ∧
      polyEval p = polyEval q := by
  dsimp only
  have hneq : (polynomialEquation (k := k)) ≠ 1 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [equation_degree, Polynomial.natDegree_one] at hh
    omega
  have hdeg := Polynomial.natDegree_modByMonic_lt p equation_monic hneq
  rw [equation_degree] at hdeg
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hdeg]
    simp [Finset.sum_range_succ, polyTriple]
  · rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_mul, eval_equation, zero_mul, sub_zero]

private lemma eval_ker : RingHom.ker (polyEval (k := k)) = Ideal.span {polynomialEquation (k := k)} := by
  apply le_antisymm
  · intro p hp
    change polyEval p = 0 at hp
    obtain ⟨hq, he⟩ := eval_normal_form p
    rw [he, hq, polyEval_triple] at hp
    obtain ⟨ha, hb, hc⟩ := triple_zero hp
    have hcoeff {x : Coeffs k} (h : unary x = 0) : x = 0 :=
      unary.injective (h.trans (map_zero unary).symm)
    rw [Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd equation_monic,
      hq, polyTriple, hcoeff ha, hcoeff (neg_eq_zero.mp hb), hcoeff hc]
    simp
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact eval_equation

private lemma eval_range : (polyEval (k := k)).range = ParamRing k := by
  apply le_antisymm
  · rintro f ⟨p, rfl⟩
    obtain ⟨hq, he⟩ := eval_normal_form p
    apply supported_le_param
    change polyEval p ∈ supportedRing
    rw [he, hq, polyEval_triple]
    exact coeff_triple_zero _ _ _
  · intro f hf
    obtain ⟨a, b, c, h⟩ := exists_tripleImage f (param_le_supported hf)
    refine ⟨polyTriple (unary.symm a) (unary.symm (-b)) (unary.symm c), ?_⟩
    change polyEval (polyTriple (unary.symm a) (unary.symm (-b)) (unary.symm c)) = f
    rw [polyEval_triple]
    simpa using h

private def polynomialParamEquiv :
    (Polynomial (Coeffs k) ⧸ Ideal.span {polynomialEquation (k := k)}) ≃ₐ[k] ParamRing k :=
  ((Ideal.quotientEquivAlgOfEq k eval_ker.symm).trans (Ideal.quotientKerEquivRange polyEval)).trans
    (Subalgebra.equivOfEq _ _ eval_range)

private def seriesPolynomialEquiv :
    (PowerSeries (Coeffs k) ⧸ Ideal.span {((polynomialEquation (k := k) : Polynomial (Coeffs k)) : PowerSeries (Coeffs k))}) ≃ₐ[k]
      (Polynomial (Coeffs k) ⧸ Ideal.span {polynomialEquation (k := k)}) :=
  (equation_distinguished (k := k)).algEquivQuotient.symm.restrictScalars k

private lemma equation_finSucc :
    MvPowerSeries.finSuccEquiv k 1 (equation k) = ((polynomialEquation (k := k) : Polynomial (Coeffs k)) : PowerSeries (Coeffs k)) := by
  rw [equation, map_add, map_pow, map_pow, MvPowerSeries.finSuccEquiv_X_zero,
    show (1 : Fin 2) = (0 : Fin 1).succ by decide, MvPowerSeries.finSuccEquiv_X_succ]
  simp [polynomialEquation]

private def hypersurfaceEquiv :
    (MvPowerSeries (Fin 2) k ⧸ Ideal.span {equation k}) ≃ₐ[k] ParamRing k := by
  refine (Ideal.quotientEquivAlg _ _ (MvPowerSeries.finSuccEquiv k 1) ?_).trans
    (seriesPolynomialEquiv.trans polynomialParamEquiv)
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun f => Ideal.span {f}) equation_finSucc.symm

end
end OMA.S_mo_160992

open OMA.S_mo_160992

theorem OMA.solution : type_of% @OMA.S_mo_160992.main := by
  intro k _ _ _
  refine ⟨⟨hypersurfaceEquiv⟩, not_iso, fun larger => ?_⟩
  exact ⟨finite_lattice larger, rank_lattice larger, indecomp larger,
    matrixEnd larger, matrixOf_injective, matrix_range_iff larger⟩
