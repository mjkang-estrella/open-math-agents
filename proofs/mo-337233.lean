import OMAStatements.S_mo_337233

/-!
Proof for mo-337233. For `n ≥ 3`: the algebra `sl(2) ⊗ 1 + 1 ⊗ so(n)` acting on `ℂ ^ 2 ⊗ ℂ ^ n`,
which preserves the symplectic form `ε ⊗ 1`. The Lagrangian splitting is chosen blockwise: on the
`i`-th copy of `ℂ ^ 2` the centre acts as the reflection with angle `2 π i / n`, so the sum of
these reflections is zero (a sum over `n`-th roots of unity) and the centre is orthogonal to the
algebra. For `n = 2`: a principal `sl(2)` in `sp(4)`, written in a Lagrangian splitting that makes
it orthogonal to the centre of `gl(2)` (taken from a more general tensor construction with
`so(k)`, of which only the case `k = 1` is used). For `n = 1`: every element of `c⊥ ∩ sp(2)` has
zero diagonal, the bracket condition forces all elements to be proportional, and an eigenvector
of one nonzero element spans an invariant line.
-/

namespace OMA.P337233

open Matrix

/-- Half of an index set of size `2k`, used for the case `n = 2`. -/
abbrev ιK (k : ℕ) := Fin 2 × Fin k

/-- The standard symplectic matrix on `ιK k ⊕ ιK k`. -/
def JK (k : ℕ) : Matrix (ιK k ⊕ ιK k) (ιK k ⊕ ιK k) ℂ := Matrix.fromBlocks 0 1 (-1) 0

/-- The centre generator on `ιK k ⊕ ιK k`. -/
def ZK (k : ℕ) : Matrix (ιK k ⊕ ιK k) (ιK k ⊕ ιK k) ℂ := Matrix.fromBlocks 1 0 0 (-1)

/-- The standard symplectic matrix on `ℂ ^ 4` (basis `e1, e2, f1, f2`). -/
def J4 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- `diag(1, 1, -1, -1)`. -/
def Z4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]


/-- A principal `sl(2)` in `sp(4)`, written in a symplectic basis adapted to `gl(2)`. -/
noncomputable def Em : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1/2, 0; 3, 0, 0, -3/2; 6, 0, 0, -3; 0, 2, 0, 0]
noncomputable def Fm : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1/3, 1/6, 0; 0, 0, 0, 3/2; 6, 0, 0, 0; 0, -2/3, -1/3, 0]
noncomputable def Hm : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 1; 0, -1, 1, 0; 0, 4, -1, 0; 4, 0, 0, 1]

/-- The span of `Em, Fm, Hm`. -/
noncomputable def hsl : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
  Submodule.span ℂ {Em, Fm, Hm}

lemma mem_hsl {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ hsl) :
    ∃ a b c : ℂ, X = a • Em + b • Fm + c • Hm := by
  rw [hsl, Submodule.mem_span_insert] at hX
  obtain ⟨a, z, hz, rfl⟩ := hX
  rw [Submodule.mem_span_pair] at hz
  obtain ⟨b, c, rfl⟩ := hz
  exact ⟨a, b, c, by abel⟩

lemma comb_mem (a b c : ℂ) : a • Em + b • Fm + c • Hm ∈ hsl := by
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

lemma hEF : Em * Fm - Fm * Em = Hm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Em, Fm, Hm] <;>
    norm_num

lemma hHE : Hm * Em - Em * Hm = (2:ℂ) • Em := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Em, Hm] <;>
    norm_num

lemma hHF : Hm * Fm - Fm * Hm = (-2:ℂ) • Fm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fm, Hm] <;>
    norm_num

lemma gens_mem {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ ({Em, Fm, Hm} : Set _)) : X ∈ hsl :=
  Submodule.subset_span hX

lemma br_gen {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ ({Em, Fm, Hm} : Set _))
    (hY : Y ∈ ({Em, Fm, Hm} : Set _)) : X * Y - Y * X ∈ hsl := by
  have eE : Em ∈ hsl := gens_mem (by simp)
  have eF : Fm ∈ hsl := gens_mem (by simp)
  have eH : Hm ∈ hsl := gens_mem (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
  · simp
  · rw [hEF]; exact eH
  · rw [← neg_sub, hHE]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ eE)
  · rw [← neg_sub, hEF]; exact Submodule.neg_mem _ eH
  · simp
  · rw [← neg_sub, hHF]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ eF)
  · rw [hHE]; exact Submodule.smul_mem _ _ eE
  · rw [hHF]; exact Submodule.smul_mem _ _ eF
  · simp

lemma br_closed (X Y : Matrix (Fin 4) (Fin 4) ℂ) (hX : X ∈ hsl) (hY : Y ∈ hsl) :
    X * Y - Y * X ∈ hsl := by
  induction hX using Submodule.span_induction generalizing Y with
  | mem x hx =>
    induction hY using Submodule.span_induction with
    | mem y hy => exact br_gen hx hy
    | zero => simp
    | add y1 y2 _ _ h1 h2 =>
      have : x * (y1 + y2) - (y1 + y2) * x = (x * y1 - y1 * x) + (x * y2 - y2 * x) := by
        rw [mul_add, add_mul]; abel
      rw [this]; exact Submodule.add_mem _ h1 h2
    | smul a y _ h =>
      have : x * (a • y) - (a • y) * x = a • (x * y - y * x) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [this]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add x1 x2 _ _ h1 h2 =>
    have : (x1 + x2) * Y - Y * (x1 + x2) = (x1 * Y - Y * x1) + (x2 * Y - Y * x2) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact Submodule.add_mem _ (h1 Y hY) (h2 Y hY)
  | smul a x _ h =>
    have : (a • x) * Y - Y * (a • x) = a • (x * Y - Y * x) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [this]; exact Submodule.smul_mem _ _ (h Y hY)

lemma sp_cond (a b c : ℂ) :
    (a • Em + b • Fm + c • Hm).transpose * J4 +
      J4 * (a • Em + b • Fm + c • Hm) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Em, Fm, Hm, J4] <;> ring

lemma tr_Z (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (X * Z4).trace = X 0 0 + X 1 1 - X 2 2 - X 3 3 := by
  simp [Matrix.trace, Fin.sum_univ_four, Z4, Matrix.mul_diagonal]; ring

lemma trE : (Em * Z4).trace = 0 := by
  rw [tr_Z]; simp [Em]

lemma trF : (Fm * Z4).trace = 0 := by
  rw [tr_Z]; simp [Fm]

lemma trH : (Hm * Z4).trace = 0 := by
  rw [tr_Z]; simp [Hm]

lemma tr_cond (a b c : ℂ) :
    ((a • Em + b • Fm + c • Hm) * Z4).trace = 0 := by
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trE, trF, trH]
  simp

/-- The highest weight vector. -/
def va : Fin 4 → ℂ := ![1, 0, 0, 2]

lemma ker_E (w : Fin 4 → ℂ) (hw : Em.mulVec w = 0) : w = w 0 • va := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  have h3 := congrFun hw 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Em] at h0 h1 h2 h3
  ext i
  fin_cases i
  · simp [va]
  · simp [va, h3]
  · simp [va, h0]
  · simp [va]; linear_combination (-1/3 : ℂ) * h2

lemma E4 (v : Fin 4 → ℂ) : Em.mulVec (Em.mulVec (Em.mulVec (Em.mulVec v))) = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Em] <;> ring

def vb : Fin 4 → ℂ := ![0, 3, 6, 0]
def vc : Fin 4 → ℂ := ![2, 0, 0, -4]
def vd : Fin 4 → ℂ := ![0, -6, 12, 0]

lemma Fa : Fm.mulVec va = vb := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fm, va, vb] <;>
    norm_num

lemma Fb : Fm.mulVec vb = vc := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fm, vb, vc] <;>
    norm_num

lemma Fc : Fm.mulVec vc = vd := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fm, vc, vd] <;>
    norm_num

lemma span_all (x : Fin 4 → ℂ) :
    x = ((2 * x 0 + x 3) / 4) • va + ((2 * x 1 + x 2) / 12) • vb +
      ((2 * x 0 - x 3) / 8) • vc + ((x 2 - 2 * x 1) / 24) • vd := by
  ext i
  fin_cases i <;> simp [va, vb, vc, vd] <;> ring



open scoped Kronecker

section Big

variable (k : ℕ)

/-- `Fin 4 × Fin k ≃ (Fin 2 × Fin k) ⊕ (Fin 2 × Fin k)`: `p_i ⊗ e_a ↦ inl (i, a)`,
`q_i ⊗ e_a ↦ inr (i, a)`. -/
def eq : Fin 4 × Fin k ≃ ιK k ⊕ ιK k :=
  (Equiv.prodCongr (finSumFinEquiv (m := 2) (n := 2)).symm (Equiv.refl _)).trans
    (Equiv.sumProdDistrib _ _ _)

/-- The matrix `s ⊗ 1 + 1 ⊗ Y` on `ℂ ^ 4 ⊗ ℂ ^ k`. -/
def KX (s : Matrix (Fin 4) (Fin 4) ℂ) (Y : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ :=
  s ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ Y

/-- Transport to the index set of the statement. -/
def tr (M : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ) :
    Matrix (ιK k ⊕ ιK k)
      (ιK k ⊕ ιK k) ℂ :=
  M.submatrix (eq k).symm (eq k).symm

end Big

lemma sub_kron {k : ℕ} (A B : Matrix (Fin 4) (Fin 4) ℂ) (C : Matrix (Fin k) (Fin k) ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext x y; simp [kronecker_apply, sub_mul]

lemma kron_sub {k : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) (B C : Matrix (Fin k) (Fin k) ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext x y; simp [kronecker_apply, mul_sub]

lemma KX_mul {k : ℕ} (s s' : Matrix (Fin 4) (Fin 4) ℂ) (Y Y' : Matrix (Fin k) (Fin k) ℂ) :
    KX k s Y * KX k s' Y' =
      (s * s') ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) + s ⊗ₖ Y' + s' ⊗ₖ Y +
        (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (Y * Y') := by
  simp only [KX, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul]
  abel

lemma KX_comm {k : ℕ} (s s' : Matrix (Fin 4) (Fin 4) ℂ) (Y Y' : Matrix (Fin k) (Fin k) ℂ) :
    KX k s Y * KX k s' Y' - KX k s' Y' * KX k s Y = KX k (s * s' - s' * s) (Y * Y' - Y' * Y) := by
  rw [KX_mul, KX_mul, KX, sub_kron, kron_sub]
  abel

lemma KX_add {k : ℕ} (s s' : Matrix (Fin 4) (Fin 4) ℂ) (Y Y' : Matrix (Fin k) (Fin k) ℂ) :
    KX k s Y + KX k s' Y' = KX k (s + s') (Y + Y') := by
  simp only [KX, add_kronecker, kronecker_add]; abel

lemma KX_smul {k : ℕ} (a : ℂ) (s : Matrix (Fin 4) (Fin 4) ℂ) (Y : Matrix (Fin k) (Fin k) ℂ) :
    a • KX k s Y = KX k (a • s) (a • Y) := by
  simp only [KX, smul_add, smul_kronecker, kronecker_smul]

lemma KX_zero {k : ℕ} : KX k 0 0 = 0 := by
  simp [KX, zero_kronecker, kronecker_zero]

lemma tr_mul {k : ℕ} (M N : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ) :
    tr k M * tr k N = tr k (M * N) := by
  simp only [tr]; exact submatrix_mul_equiv M N _ _ _

lemma tr_sub {k : ℕ} (M N : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ) :
    tr k M - tr k N = tr k (M - N) := by
  ext x y; simp [tr]

lemma tr_add {k : ℕ} (M N : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ) :
    tr k M + tr k N = tr k (M + N) := by
  ext x y; simp [tr]

lemma tr_smul {k : ℕ} (a : ℂ) (M : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ) :
    a • tr k M = tr k (a • M) := by
  ext x y; simp [tr]

lemma tr_transpose {k : ℕ} (M : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ) :
    (tr k M).transpose = tr k M.transpose := by
  simp only [tr, transpose_submatrix]

lemma trace_tr {k : ℕ} (M : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ) :
    (tr k M).trace = M.trace := by
  simp only [tr, Matrix.trace, submatrix_apply, Matrix.diag]
  exact Equiv.sum_comp (eq k).symm (fun x => M x x)

lemma eq00 {k : ℕ} (a : Fin k) : (eq k).symm (Sum.inl (0, a)) = (0, a) := rfl
lemma eq01 {k : ℕ} (a : Fin k) : (eq k).symm (Sum.inl (1, a)) = (1, a) := rfl
lemma eq10 {k : ℕ} (a : Fin k) : (eq k).symm (Sum.inr (0, a)) = (2, a) := rfl
lemma eq11 {k : ℕ} (a : Fin k) : (eq k).symm (Sum.inr (1, a)) = (3, a) := rfl

lemma J_eq (k : ℕ) : JK k = tr k (J4 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  ext x y
  rcases x with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases y with ⟨j, b⟩ | ⟨j, b⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [JK, tr, eq00, eq01, eq10, eq11, J4, one_apply] <;>
    split_ifs <;> simp

lemma Z_eq (k : ℕ) : ZK k = tr k (Z4 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  ext x y
  rcases x with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases y with ⟨j, b⟩ | ⟨j, b⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [ZK, tr, eq00, eq01, eq10, eq11, Z4, one_apply] <;>
    split_ifs <;> simp

lemma neg_kron {k : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext x y; simp [kronecker_apply]

lemma kron_neg {k : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext x y; simp [kronecker_apply]

lemma KX_transpose {k : ℕ} (s : Matrix (Fin 4) (Fin 4) ℂ) (Y : Matrix (Fin k) (Fin k) ℂ) :
    (KX k s Y).transpose = KX k s.transpose Y.transpose := by
  simp only [KX, transpose_add]
  rw [← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one, transpose_one]

lemma sp_hsl {s : Matrix (Fin 4) (Fin 4) ℂ} (hs : s ∈ hsl) : s.transpose * J4 = -(J4 * s) := by
  obtain ⟨a, b, c, rfl⟩ := mem_hsl hs
  exact eq_neg_of_add_eq_zero_left (sp_cond a b c)

lemma trZ_hsl {s : Matrix (Fin 4) (Fin 4) ℂ} (hs : s ∈ hsl) : (s * Z4).trace = 0 := by
  obtain ⟨a, b, c, rfl⟩ := mem_hsl hs
  exact tr_cond a b c

lemma trZ4 : Z4.trace = 0 := by
  simp [Z4, Matrix.trace, Fin.sum_univ_four]

lemma KX_sp {k : ℕ} {s : Matrix (Fin 4) (Fin 4) ℂ} (hs : s ∈ hsl) {Y : Matrix (Fin k) (Fin k) ℂ}
    (hY : Y.transpose = -Y) :
    (KX k s Y).transpose * (J4 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) +
      (J4 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * KX k s Y = 0 := by
  rw [KX_transpose]
  simp only [KX, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul]
  rw [sp_hsl hs, hY, neg_kron, kron_neg]
  abel

lemma KX_tr {k : ℕ} {s : Matrix (Fin 4) (Fin 4) ℂ} (hs : s ∈ hsl) (Y : Matrix (Fin k) (Fin k) ℂ) :
    (KX k s Y * (Z4 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))).trace = 0 := by
  simp only [KX, add_mul, ← mul_kronecker_mul, mul_one, one_mul, Matrix.trace_add,
    trace_kronecker, trZ_hsl hs, trZ4, zero_mul, add_zero]

/-- The Lie subalgebra `sl(2) ⊗ 1 + 1 ⊗ so(k)`, transported to the statement's indices. -/
def hbig (k : ℕ) : Submodule ℂ (Matrix (ιK k ⊕ ιK k)
    (ιK k ⊕ ιK k) ℂ) where
  carrier := {X | ∃ s ∈ hsl, ∃ Y : Matrix (Fin k) (Fin k) ℂ, Y.transpose = -Y ∧
    X = tr k (KX k s Y)}
  add_mem' := by
    rintro _ _ ⟨s, hs, Y, hY, rfl⟩ ⟨s', hs', Y', hY', rfl⟩
    exact ⟨s + s', hsl.add_mem hs hs', Y + Y', by rw [transpose_add, hY, hY', neg_add],
      by rw [tr_add, KX_add]⟩
  zero_mem' := ⟨0, hsl.zero_mem, 0, by simp, by rw [KX_zero]; ext; simp [tr]⟩
  smul_mem' := by
    rintro a _ ⟨s, hs, Y, hY, rfl⟩
    exact ⟨a • s, hsl.smul_mem a hs, a • Y, by rw [transpose_smul, hY, smul_neg],
      by rw [tr_smul, KX_smul]⟩

lemma hbig_comm {k : ℕ} (X : Matrix _ _ ℂ) (hX : X ∈ hbig k) (X' : Matrix _ _ ℂ)
    (hX' : X' ∈ hbig k) : X * X' - X' * X ∈ hbig k := by
  obtain ⟨s, hs, Y, hY, rfl⟩ := hX
  obtain ⟨s', hs', Y', hY', rfl⟩ := hX'
  refine ⟨s * s' - s' * s, br_closed s s' hs hs', Y * Y' - Y' * Y, ?_, ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, hY, hY']
    simp only [neg_mul_neg]; abel
  · rw [tr_mul, tr_mul, tr_sub, KX_comm]

lemma hbig_sp {k : ℕ} (X : Matrix _ _ ℂ) (hX : X ∈ hbig k) :
    X.transpose * JK k + JK k * X = 0 ∧
      (X * ZK k).trace = 0 := by
  obtain ⟨s, hs, Y, hY, rfl⟩ := hX
  constructor
  · rw [J_eq, tr_transpose, tr_mul, tr_mul, tr_add, KX_sp hs hY]
    ext x y; simp [tr]
  · rw [Z_eq, tr_mul, trace_tr, KX_tr hs]

lemma Em_mem {k : ℕ} : tr k (KX k Em 0) ∈ hbig k :=
  ⟨Em, Submodule.subset_span (by simp), 0, by simp, rfl⟩

lemma Fm_mem {k : ℕ} : tr k (KX k Fm 0) ∈ hbig k :=
  ⟨Fm, Submodule.subset_span (by simp), 0, by simp, rfl⟩

lemma Y_mem {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℂ) (hY : Y.transpose = -Y) :
    tr k (KX k 0 Y) ∈ hbig k :=
  ⟨0, hsl.zero_mem, Y, hY, rfl⟩

lemma KX_mulVec {k : ℕ} (s : Matrix (Fin 4) (Fin 4) ℂ) (Y : Matrix (Fin k) (Fin k) ℂ)
    (w : Fin 4 × Fin k → ℂ) :
    KX k s Y *ᵥ w = fun p => (s *ᵥ fun j => w (j, p.2)) p.1 + (Y *ᵥ fun b => w (p.1, b)) p.2 := by
  ext ⟨i, a⟩
  simp only [KX, add_mulVec, Pi.add_apply]
  congr 1
  · simp [mulVec, dotProduct, kronecker_apply, one_apply, Fintype.sum_prod_type, ite_mul,
      mul_ite]
  · simp [mulVec, dotProduct, kronecker_apply, one_apply, Fintype.sum_prod_type, ite_mul,
      mul_ite]

lemma colE {k : ℕ} (w : Fin 4 × Fin k → ℂ) (b : Fin k) :
    (fun j => (KX k Em 0 *ᵥ w) (j, b)) = Em *ᵥ (fun j => w (j, b)) := by
  ext j; rw [KX_mulVec]; simp

def tvB (k : ℕ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin k → ℂ) →ₗ[ℂ] (Fin 4 × Fin k → ℂ) :=
  LinearMap.mk₂ ℂ (fun v y p => v p.1 * y p.2)
    (by intros; ext; simp [add_mul]) (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add]) (by intros; ext; simp; ring)

lemma tvB_apply {k : ℕ} (v : Fin 4 → ℂ) (y : Fin k → ℂ) (p : Fin 4 × Fin k) :
    tvB k v y p = v p.1 * y p.2 := rfl

lemma KX_tv {k : ℕ} (s : Matrix (Fin 4) (Fin 4) ℂ) (Y : Matrix (Fin k) (Fin k) ℂ)
    (v : Fin 4 → ℂ) (y : Fin k → ℂ) :
    KX k s Y *ᵥ tvB k v y = tvB k (s *ᵥ v) y + tvB k v (Y *ᵥ y) := by
  rw [KX_mulVec]
  ext ⟨i, a⟩
  simp only [tvB_apply, Pi.add_apply, mulVec, dotProduct]
  rw [Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma exists_ker {k : ℕ} {U : Submodule ℂ (Fin 4 × Fin k → ℂ)}
    (hE : ∀ w ∈ U, KX k Em 0 *ᵥ w ∈ U) {u : Fin 4 × Fin k → ℂ} (hu : u ∈ U) (hu0 : u ≠ 0) :
    ∃ w ∈ U, w ≠ 0 ∧ KX k Em 0 *ᵥ w = 0 := by
  have h4 : KX k Em 0 *ᵥ (KX k Em 0 *ᵥ (KX k Em 0 *ᵥ (KX k Em 0 *ᵥ u))) = 0 := by
    ext ⟨j, b⟩
    have : (fun j => (KX k Em 0 *ᵥ (KX k Em 0 *ᵥ (KX k Em 0 *ᵥ (KX k Em 0 *ᵥ u)))) (j, b)) =
        0 := by rw [colE, colE, colE, colE, E4]
    exact congrFun this j
  by_cases h1 : KX k Em 0 *ᵥ u = 0
  · exact ⟨u, hu, hu0, h1⟩
  by_cases h2 : KX k Em 0 *ᵥ (KX k Em 0 *ᵥ u) = 0
  · exact ⟨_, hE _ hu, h1, h2⟩
  by_cases h3 : KX k Em 0 *ᵥ (KX k Em 0 *ᵥ (KX k Em 0 *ᵥ u)) = 0
  · exact ⟨_, hE _ (hE _ hu), h2, h3⟩
  exact ⟨_, hE _ (hE _ (hE _ hu)), h3, h4⟩

def Aso {k : ℕ} (a b : Fin k) : Matrix (Fin k) (Fin k) ℂ := single a b 1 - single b a 1

lemma Aso_skew {k : ℕ} (a b : Fin k) : (Aso a b).transpose = -(Aso a b) := by
  simp [Aso, transpose_sub, transpose_single]

lemma Aso_mul {k : ℕ} (a b : Fin k) (y : Fin k → ℂ) :
    Aso a b *ᵥ y = y b • Pi.single a 1 - y a • Pi.single b 1 := by
  simp [Aso, sub_mulVec, single_mulVec_eq]

lemma third {k : ℕ} (hk : 3 ≤ k) (b d : Fin k) : ∃ c : Fin k, c ≠ b ∧ c ≠ d := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ {b, d} := by
    intro c _
    by_cases hc : c = b
    · simp [hc]
    · simp [h c hc]
  have h1 := Finset.card_le_card hsub
  have h2 : ({b, d} : Finset (Fin k)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

lemma so_irr {k : ℕ} (hk : k ≠ 2) (S : Submodule ℂ (Fin k → ℂ))
    (hS : ∀ Y : Matrix (Fin k) (Fin k) ℂ, Y.transpose = -Y → ∀ y ∈ S, Y *ᵥ y ∈ S)
    {y : Fin k → ℂ} (hy : y ∈ S) (hy0 : y ≠ 0) (d : Fin k) : Pi.single d 1 ∈ S := by
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  by_cases hk1 : k ≤ 1
  · have hsub : ∀ i j : Fin k, i = j := fun i j => Fin.ext (by omega)
    have e : (Pi.single d 1 : Fin k → ℂ) = (y b)⁻¹ • y := by
      ext i
      have hi : i = b := hsub i b
      have hd : d = b := hsub d b
      subst hi hd
      simp [hb]
    rw [e]
    exact S.smul_mem _ hy
  have hk3 : 3 ≤ k := by omega
  have key : ∀ d, d ≠ b → (Pi.single d 1 : Fin k → ℂ) ∈ S := by
    intro d hdb
    obtain ⟨c, hcb, hcd⟩ := third hk3 b d
    have h2 := hS _ (Aso_skew d c) _ (hS _ (Aso_skew c b) y hy)
    have e : Aso d c *ᵥ (Aso c b *ᵥ y) = y b • Pi.single d 1 := by
      rw [Aso_mul, Aso_mul]
      ext i
      simp [Pi.single_apply, hcb, hcd, hdb, Ne.symm hcd, Ne.symm hdb, Ne.symm hcb]
    rw [e] at h2
    have := S.smul_mem (y b)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at this
  by_cases hdb : d = b
  · obtain ⟨c, hcb, -⟩ := third hk3 b b
    have h1 := hS _ (Aso_skew b c) _ (key c hcb)
    rw [Aso_mul] at h1
    subst hdb
    convert h1 using 1
    ext i
    simp [Pi.single_apply, hcb, Ne.symm hcb]
  · exact key d hdb

lemma irr_K {k : ℕ} (hk : k ≠ 2) (U : Submodule ℂ (Fin 4 × Fin k → ℂ))
    (hE : ∀ w ∈ U, KX k Em 0 *ᵥ w ∈ U) (hF : ∀ w ∈ U, KX k Fm 0 *ᵥ w ∈ U)
    (hY : ∀ Y : Matrix (Fin k) (Fin k) ℂ, Y.transpose = -Y → ∀ w ∈ U, KX k 0 Y *ᵥ w ∈ U)
    {u : Fin 4 × Fin k → ℂ} (hu : u ∈ U) (hu0 : u ≠ 0) (x : Fin 4 × Fin k → ℂ) : x ∈ U := by
  obtain ⟨w, hw, hw0, hEw⟩ := exists_ker hE hu hu0
  have hwy : w = tvB k va (fun b => w (0, b)) := by
    ext ⟨j, b⟩
    have h := congrFun (ker_E (fun j => w (j, b)) (by rw [← colE, hEw]; rfl)) j
    rw [tvB_apply]
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h]; ring
  have hy0 : (fun b => w (0, b)) ≠ 0 := by
    intro h; apply hw0; rw [hwy, h, map_zero]
  have hS : ∀ Y : Matrix (Fin k) (Fin k) ℂ, Y.transpose = -Y →
      ∀ z ∈ U.comap (tvB k va), Y *ᵥ z ∈ U.comap (tvB k va) := by
    intro Y hY' z hz
    rw [Submodule.mem_comap] at hz ⊢
    have := hY Y hY' _ hz
    rwa [KX_tv, zero_mulVec, map_zero, LinearMap.zero_apply, zero_add] at this
  have he : ∀ d, tvB k va (Pi.single d 1) ∈ U := fun d =>
    so_irr hk _ hS (show (fun b => w (0, b)) ∈ U.comap (tvB k va) by
      rw [Submodule.mem_comap, ← hwy]; exact hw) hy0 d
  have hFt : ∀ v z, tvB k v z ∈ U → tvB k (Fm *ᵥ v) z ∈ U := by
    intro v z h
    have := hF _ h
    rwa [KX_tv, zero_mulVec, map_zero, add_zero] at this
  have hcol : ∀ d, ∀ v, tvB k v (Pi.single d 1) ∈ U := by
    intro d v
    have ha := he d
    have hb := hFt _ _ ha
    rw [Fa] at hb
    have hc := hFt _ _ hb
    rw [Fb] at hc
    have hd := hFt _ _ hc
    rw [Fc] at hd
    rw [span_all v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem _ ha) (U.smul_mem _ hb))
      (U.smul_mem _ hc)) (U.smul_mem _ hd)
  have e : x = ∑ d, tvB k (fun j => x (j, d)) (Pi.single d 1) := by
    ext ⟨i, a⟩
    simp [tvB_apply, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact U.sum_mem fun d _ => hcol d _

section N4

def e8 : ιK 2 ⊕ ιK 2 ≃ Fin 8 :=
  ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)

def J8 : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun i j =>
  if (i : ℕ) + 4 = j then 1 else if (j : ℕ) + 4 = i then -1 else 0

def Z8 : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun i j =>
  if i = j then (if (i : ℕ) < 4 then 1 else -1) else 0

lemma e8_inl (a b : Fin 2) : ((e8 (Sum.inl (a, b))) : ℕ) = 2 * a + b := by
  show (b : ℕ) + 2 * a = 2 * a + b; omega
lemma e8_inr (a b : Fin 2) : ((e8 (Sum.inr (a, b))) : ℕ) = 4 + 2 * a + b := by
  show 2 * 2 + ((b : ℕ) + 2 * a) = 4 + 2 * a + b; omega

lemma J_eq8 : JK 2 = J8.submatrix e8 e8 := by
  ext x y
  rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases y with ⟨c, d⟩ | ⟨c, d⟩ <;>
    simp only [JK, J8, submatrix_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, e8_inl, e8_inr, Matrix.zero_apply, Matrix.neg_apply, one_apply,
      Prod.ext_iff, Fin.ext_iff] <;> split_ifs <;> first | rfl | omega | simp_all

lemma Z_eq8 : ZK 2 = Z8.submatrix e8 e8 := by
  ext x y
  rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases y with ⟨c, d⟩ | ⟨c, d⟩ <;>
    simp only [ZK, Z8, submatrix_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, one_apply,
      Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      e8_inl, e8_inr] <;> split_ifs <;> first | rfl | omega | simp_all

noncomputable def E8 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, -140, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 7; 0, 0, 0, 6, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 7, 0, 0; 0, 0, -1/7, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    -1/7, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -6, 0]
noncomputable def F8 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, -105, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -105, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 0, 0; -4/35, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, 0]
def H8 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 7, 0, 0, 0, 0, 0, 0; 0, 0, -3, 0, 0, 0, 0, 0;
    0, 0, 0, -5, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, -7, 0, 0;
    0, 0, 0, 0, 0, 0, 3, 0; 0, 0, 0, 0, 0, 0, 0, 5]

lemma E8_mulVec (w : Fin 8 → ℂ) :
    E8 *ᵥ w = ![-140 * w 4, 7 * w 7, 6 * w 3, 7 * w 5, -1/7 * w 2, 0, -1/7 * w 0, -6 * w 6] := by
  ext i
  fin_cases i <;> simp [E8, mulVec, dotProduct, Fin.sum_univ_eight]

lemma F8_mulVec (w : Fin 8 → ℂ) :
    F8 *ᵥ w = ![-105 * w 6, 0, -105 * w 4, 2 * w 2, -4/35 * w 0, w 3, -2 * w 7, w 1] := by
  ext i
  fin_cases i <;> simp [F8, mulVec, dotProduct, Fin.sum_univ_eight]

lemma H8_mulVec (w : Fin 8 → ℂ) :
    H8 *ᵥ w = ![w 0, 7 * w 1, -3 * w 2, -5 * w 3, -w 4, -7 * w 5, 3 * w 6, 5 * w 7] := by
  ext i
  fin_cases i <;> simp [H8, mulVec, dotProduct, Fin.sum_univ_eight]

lemma E8t_mulVec (w : Fin 8 → ℂ) :
    E8.transpose *ᵥ w = ![-1/7 * w 6, 0, -1/7 * w 4, 6 * w 2, -140 * w 0, 7 * w 3, -6 * w 7,
      7 * w 1] := by
  ext i
  fin_cases i <;> simp [E8, mulVec, dotProduct, Fin.sum_univ_eight]

lemma F8t_mulVec (w : Fin 8 → ℂ) :
    F8.transpose *ᵥ w = ![-4/35 * w 4, w 7, 2 * w 3, w 5, -105 * w 2, 0, -105 * w 0,
      -2 * w 6] := by
  ext i
  fin_cases i <;> simp [F8, mulVec, dotProduct, Fin.sum_univ_eight]

lemma H8t_mulVec (w : Fin 8 → ℂ) :
    H8.transpose *ᵥ w = ![w 0, 7 * w 1, -3 * w 2, -5 * w 3, -w 4, -7 * w 5, 3 * w 6, 5 * w 7] := by
  ext i
  fin_cases i <;> simp [H8, mulVec, dotProduct, Fin.sum_univ_eight]

lemma J8_mulVec (w : Fin 8 → ℂ) :
    J8 *ᵥ w = ![w 4, w 5, w 6, w 7, -w 0, -w 1, -w 2, -w 3] := by
  ext i
  fin_cases i <;> simp [J8, mulVec, dotProduct, Fin.sum_univ_eight]

lemma mat_ext8 {M N : Matrix (Fin 8) (Fin 8) ℂ} (h : ∀ w, M *ᵥ w = N *ᵥ w) : M = N :=
  Matrix.ext_of_mulVec_single fun i => h _

lemma hEF8 : E8 * F8 - F8 * E8 = H8 := by
  apply mat_ext8; intro w
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, E8_mulVec, F8_mulVec, F8_mulVec, E8_mulVec,
    H8_mulVec]
  ext i; fin_cases i <;> simp <;> ring

lemma hHE8 : H8 * E8 - E8 * H8 = (2:ℂ) • E8 := by
  apply mat_ext8; intro w
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, E8_mulVec, H8_mulVec, H8_mulVec, E8_mulVec,
    smul_mulVec, E8_mulVec]
  ext i; fin_cases i <;> simp <;> ring

lemma hHF8 : H8 * F8 - F8 * H8 = (-2:ℂ) • F8 := by
  apply mat_ext8; intro w
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, F8_mulVec, H8_mulVec, H8_mulVec, F8_mulVec,
    smul_mulVec, F8_mulVec]
  ext i; fin_cases i <;> simp <;> ring

lemma spE8 : E8.transpose * J8 + J8 * E8 = 0 := by
  apply mat_ext8; intro w
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, J8_mulVec, E8t_mulVec, E8_mulVec, J8_mulVec,
    zero_mulVec]
  ext i; fin_cases i <;> simp <;> ring

lemma spF8 : F8.transpose * J8 + J8 * F8 = 0 := by
  apply mat_ext8; intro w
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, J8_mulVec, F8t_mulVec, F8_mulVec, J8_mulVec,
    zero_mulVec]
  ext i; fin_cases i <;> simp <;> ring

lemma spH8 : H8.transpose * J8 + J8 * H8 = 0 := by
  apply mat_ext8; intro w
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, J8_mulVec, H8t_mulVec, H8_mulVec, J8_mulVec,
    zero_mulVec]
  ext i; fin_cases i <;> simp <;> ring

lemma Z8_diag : Z8 = diagonal ![1, 1, 1, 1, -1, -1, -1, -1] := by
  ext i j
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [Z8]
  · simp [Z8, h]

lemma trE8 : (E8 * Z8).trace = 0 := by
  rw [Z8_diag]; simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal, Fin.sum_univ_eight]
  simp [E8]

lemma trF8 : (F8 * Z8).trace = 0 := by
  rw [Z8_diag]; simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal, Fin.sum_univ_eight]
  simp [F8]

lemma trH8 : (H8 * Z8).trace = 0 := by
  rw [Z8_diag]; simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal, Fin.sum_univ_eight]
  simp [H8]; norm_num

lemma E8_nil (w : Fin 8 → ℂ) : (fun v => E8 *ᵥ v)^[8] w = 0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id, E8_mulVec]
  ext i
  fin_cases i <;> simp

lemma chainL {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (U : Submodule ℂ (Fin n → ℂ))
    (hM : ∀ w ∈ U, M *ᵥ w ∈ U) :
    ∀ m : ℕ, ∀ u : Fin n → ℂ, u ∈ U → u ≠ 0 → (fun v => M *ᵥ v)^[m] u = 0 →
      ∃ w ∈ U, w ≠ 0 ∧ M *ᵥ w = 0 := by
  intro m
  induction m with
  | zero => intro u _ hu0 h; exact absurd h hu0
  | succ m ih =>
    intro u hu hu0 h
    by_cases h1 : M *ᵥ u = 0
    · exact ⟨u, hu, hu0, h1⟩
    · exact ih _ (hM u hu) h1 (by rwa [Function.iterate_succ_apply] at h)

lemma of_smul8 {U : Submodule ℂ (Fin 8 → ℂ)} {c : ℂ} (hc : c ≠ 0) {v : Fin 8 → ℂ}
    (h : c • v ∈ U) : v ∈ U := by
  have := U.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma irr8 (U : Submodule ℂ (Fin 8 → ℂ)) (hE : ∀ w ∈ U, E8 *ᵥ w ∈ U)
    (hF : ∀ w ∈ U, F8 *ᵥ w ∈ U) {u : Fin 8 → ℂ} (hu : u ∈ U) (hu0 : u ≠ 0)
    (x : Fin 8 → ℂ) : x ∈ U := by
  obtain ⟨w, hw, hw0, hEw⟩ := chainL E8 U hE 8 u hu hu0 (E8_nil u)
  rw [E8_mulVec] at hEw
  have h0 := congrFun hEw 0
  have h1 := congrFun hEw 1
  have h2 := congrFun hEw 2
  have h3 := congrFun hEw 3
  have h4 := congrFun hEw 4
  have h6 := congrFun hEw 6
  have h7 := congrFun hEw 7
  simp at h0 h1 h2 h3 h4 h6 h7
  have hw1 : w = w 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [Pi.single_apply, h0, h1, h2, h3, h4, h6, h7]
  have hw10 : w 1 ≠ 0 := by
    intro h; apply hw0; rw [hw1, h, zero_smul]
  have e1 : (Pi.single 1 1 : Fin 8 → ℂ) ∈ U := by
    have := hw; rw [hw1] at this; exact of_smul8 hw10 this
  have e7 : (Pi.single 7 1 : Fin 8 → ℂ) ∈ U := by
    have h := hF _ e1
    rw [F8_mulVec] at h
    convert h using 1; ext i; fin_cases i <;> simp [Pi.single_apply]
  have e6 : (Pi.single 6 1 : Fin 8 → ℂ) ∈ U := by
    have h := hF _ e7
    rw [F8_mulVec] at h
    refine of_smul8 (c := -2) (by norm_num) ?_
    convert h using 1; ext i; fin_cases i <;> simp [Pi.single_apply]
  have e0 : (Pi.single 0 1 : Fin 8 → ℂ) ∈ U := by
    have h := hF _ e6
    rw [F8_mulVec] at h
    refine of_smul8 (c := -105) (by norm_num) ?_
    convert h using 1; ext i; fin_cases i <;> simp [Pi.single_apply]
  have e4 : (Pi.single 4 1 : Fin 8 → ℂ) ∈ U := by
    have h := hF _ e0
    rw [F8_mulVec] at h
    refine of_smul8 (c := -4/35) (by norm_num) ?_
    convert h using 1; ext i; fin_cases i <;> simp [Pi.single_apply]
  have e2 : (Pi.single 2 1 : Fin 8 → ℂ) ∈ U := by
    have h := hF _ e4
    rw [F8_mulVec] at h
    refine of_smul8 (c := -105) (by norm_num) ?_
    convert h using 1; ext i; fin_cases i <;> simp [Pi.single_apply]
  have e3 : (Pi.single 3 1 : Fin 8 → ℂ) ∈ U := by
    have h := hF _ e2
    rw [F8_mulVec] at h
    refine of_smul8 (c := 2) (by norm_num) ?_
    convert h using 1; ext i; fin_cases i <;> simp [Pi.single_apply]
  have e5 : (Pi.single 5 1 : Fin 8 → ℂ) ∈ U := by
    have h := hF _ e3
    rw [F8_mulVec] at h
    convert h using 1; ext i; fin_cases i <;> simp [Pi.single_apply]
  have hall : ∀ i : Fin 8, (Pi.single i 1 : Fin 8 → ℂ) ∈ U := by
    intro i; fin_cases i
    exacts [e0, e1, e2, e3, e4, e5, e6, e7]
  have e : x = ∑ i, x i • (Pi.single i 1 : Fin 8 → ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact U.sum_mem fun i _ => U.smul_mem _ (hall i)

lemma br_gen' {m : Type*} [Fintype m] [DecidableEq m] {E F H : Matrix m m ℂ}
    (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2:ℂ) • E)
    (hHF : H * F - F * H = (-2:ℂ) • F) {X Y : Matrix m m ℂ}
    (hX : X ∈ ({E, F, H} : Set _)) (hY : Y ∈ ({E, F, H} : Set _)) :
    X * Y - Y * X ∈ Submodule.span ℂ {E, F, H} := by
  have eE : E ∈ Submodule.span ℂ {E, F, H} := Submodule.subset_span (by simp)
  have eF : F ∈ Submodule.span ℂ {E, F, H} := Submodule.subset_span (by simp)
  have eH : H ∈ Submodule.span ℂ {E, F, H} := Submodule.subset_span (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
  · simp
  · rw [hEF]; exact eH
  · rw [← neg_sub, hHE]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ eE)
  · rw [← neg_sub, hEF]; exact Submodule.neg_mem _ eH
  · simp
  · rw [← neg_sub, hHF]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ eF)
  · rw [hHE]; exact Submodule.smul_mem _ _ eE
  · rw [hHF]; exact Submodule.smul_mem _ _ eF
  · simp

lemma br_closed' {m : Type*} [Fintype m] [DecidableEq m] {E F H : Matrix m m ℂ}
    (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2:ℂ) • E)
    (hHF : H * F - F * H = (-2:ℂ) • F) (X Y : Matrix m m ℂ)
    (hX : X ∈ Submodule.span ℂ {E, F, H}) (hY : Y ∈ Submodule.span ℂ {E, F, H}) :
    X * Y - Y * X ∈ Submodule.span ℂ {E, F, H} := by
  induction hX using Submodule.span_induction generalizing Y with
  | mem x hx =>
    induction hY using Submodule.span_induction with
    | mem y hy => exact br_gen' hEF hHE hHF hx hy
    | zero => simp
    | add y1 y2 _ _ h1 h2 =>
      have : x * (y1 + y2) - (y1 + y2) * x = (x * y1 - y1 * x) + (x * y2 - y2 * x) := by
        rw [mul_add, add_mul]; abel
      rw [this]; exact Submodule.add_mem _ h1 h2
    | smul a y _ h =>
      have : x * (a • y) - (a • y) * x = a • (x * y - y * x) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [this]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add x1 x2 _ _ h1 h2 =>
    have : (x1 + x2) * Y - Y * (x1 + x2) = (x1 * Y - Y * x1) + (x2 * Y - Y * x2) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact Submodule.add_mem _ (h1 Y hY) (h2 Y hY)
  | smul a x _ h =>
    have : (a • x) * Y - Y * (a • x) = a • (x * Y - Y * x) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [this]; exact Submodule.smul_mem _ _ (h Y hY)

def tr8 (M : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (ιK 2 ⊕ ιK 2) (ιK 2 ⊕ ιK 2) ℂ := M.submatrix e8 e8

lemma tr8_mul (M N : Matrix (Fin 8) (Fin 8) ℂ) : tr8 M * tr8 N = tr8 (M * N) := by
  simp only [tr8]; exact submatrix_mul_equiv M N _ _ _

lemma tr8_sub (M N : Matrix (Fin 8) (Fin 8) ℂ) : tr8 M - tr8 N = tr8 (M - N) := by
  ext; simp [tr8]

lemma tr8_add (M N : Matrix (Fin 8) (Fin 8) ℂ) : tr8 M + tr8 N = tr8 (M + N) := by
  ext; simp [tr8]

lemma tr8_smul (a : ℂ) (M : Matrix (Fin 8) (Fin 8) ℂ) : a • tr8 M = tr8 (a • M) := by
  ext; simp [tr8]

lemma tr8_transpose (M : Matrix (Fin 8) (Fin 8) ℂ) : (tr8 M).transpose = tr8 M.transpose := by
  simp only [tr8, transpose_submatrix]

lemma trace_tr8 (M : Matrix (Fin 8) (Fin 8) ℂ) : (tr8 M).trace = M.trace := by
  simp only [tr8, Matrix.trace, submatrix_apply, Matrix.diag]
  exact Equiv.sum_comp e8 (fun i => M i i)

lemma tr8_zero : tr8 0 = 0 := by
  ext; simp [tr8]

def spS : Submodule ℂ (Matrix (ιK 2 ⊕ ιK 2) (ιK 2 ⊕ ιK 2) ℂ) where
  carrier := {X | X.transpose * JK 2 + JK 2 * X = 0 ∧ (X * ZK 2).trace = 0}
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [transpose_add, add_mul, mul_add, add_add_add_comm, ha.1, hb.1, add_zero]
    · rw [add_mul, trace_add, ha.2, hb.2, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    refine ⟨?_, ?_⟩
    · rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ha.1, smul_zero]
    · rw [smul_mul_assoc, trace_smul, ha.2, smul_zero]

lemma gen_spS {X : Matrix (Fin 8) (Fin 8) ℂ} (h1 : X.transpose * J8 + J8 * X = 0)
    (h2 : (X * Z8).trace = 0) : tr8 X ∈ spS := by
  refine ⟨?_, ?_⟩
  · rw [show JK 2 = tr8 J8 from J_eq8, tr8_transpose, tr8_mul, tr8_mul, tr8_add, h1, tr8_zero]
  · rw [show ZK 2 = tr8 Z8 from Z_eq8, tr8_mul, trace_tr8, h2]

noncomputable def h8 : Submodule ℂ (Matrix (ιK 2 ⊕ ιK 2) (ιK 2 ⊕ ιK 2) ℂ) :=
  Submodule.span ℂ {tr8 E8, tr8 F8, tr8 H8}

lemma main2 : ∃ h : Submodule ℂ (Matrix (ιK 2 ⊕ ιK 2) (ιK 2 ⊕ ιK 2) ℂ),
    (∀ X ∈ h, ∀ Y ∈ h, X * Y - Y * X ∈ h) ∧
    (∀ X ∈ h, X.transpose * JK 2 + JK 2 * X = 0 ∧ (X * ZK 2).trace = 0) ∧
    (∀ W : Submodule ℂ (ιK 2 ⊕ ιK 2 → ℂ), (∀ X ∈ h, ∀ v ∈ W, Matrix.mulVec X v ∈ W) →
      W = ⊥ ∨ W = ⊤) := by
  refine ⟨h8, ?_, ?_, ?_⟩
  · intro X hX Y hY
    refine br_closed' ?_ ?_ ?_ X Y hX hY
    · rw [tr8_mul, tr8_mul, tr8_sub, hEF8]
    · rw [tr8_mul, tr8_mul, tr8_sub, hHE8, tr8_smul]
    · rw [tr8_mul, tr8_mul, tr8_sub, hHF8, tr8_smul]
  · intro X hX
    have hle : h8 ≤ spS := by
      rw [h8, Submodule.span_le]
      intro Y hY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
      rcases hY with rfl | rfl | rfl
      · exact gen_spS spE8 trE8
      · exact gen_spS spF8 trF8
      · exact gen_spS spH8 trH8
    exact hle hX
  · intro W hW
    by_cases h0 : W = ⊥
    · exact Or.inl h0
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have fl : ∀ g : Fin 8 → ℂ, LinearMap.funLeft ℂ ℂ e8 g = g ∘ e8 := fun _ => rfl
    have trans : ∀ M, tr8 M ∈ h8 → ∀ w ∈ W.comap (LinearMap.funLeft ℂ ℂ e8),
        M *ᵥ w ∈ W.comap (LinearMap.funLeft ℂ ℂ e8) := by
      intro M hM w hw
      rw [Submodule.mem_comap, fl] at hw ⊢
      have := hW _ hM _ hw
      rw [tr8, submatrix_mulVec_equiv] at this
      convert this using 3
      ext p
      simp
    have hall := fun x => irr8 (W.comap (LinearMap.funLeft ℂ ℂ e8))
      (trans _ (Submodule.subset_span (by simp))) (trans _ (Submodule.subset_span (by simp)))
      (u := v ∘ e8.symm) (by
        rw [Submodule.mem_comap, fl]
        convert hv using 1
        ext q
        simp) (by
        intro h
        apply hv0
        ext q
        have := congrFun h (e8 q)
        simpa using this) x
    rw [eq_top_iff]
    intro x _
    have := hall (x ∘ e8.symm)
    rw [Submodule.mem_comap, fl] at this
    convert this using 1
    ext q
    simp

end N4


lemma mainK : ∀ k : ℕ, ∃ h : Submodule ℂ (Matrix (ιK k ⊕ ιK k) (ιK k ⊕ ιK k) ℂ),
    (∀ X ∈ h, ∀ Y ∈ h, X * Y - Y * X ∈ h) ∧
    (∀ X ∈ h, X.transpose * JK k + JK k * X = 0 ∧ (X * ZK k).trace = 0) ∧
    (∀ W : Submodule ℂ (ιK k ⊕ ιK k → ℂ), (∀ X ∈ h, ∀ v ∈ W, Matrix.mulVec X v ∈ W) →
      W = ⊥ ∨ W = ⊤) := by
  intro k
  by_cases hk2 : k = 2
  · subst hk2
    exact main2
  have hk : k ≠ 2 := hk2
  refine ⟨hbig k, hbig_comm, hbig_sp, ?_⟩
  intro W hW
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have fl : ∀ g : Fin 4 × Fin k → ℂ, LinearMap.funLeft ℂ ℂ (eq k).symm g = g ∘ (eq k).symm :=
    fun _ => rfl
  have trans : ∀ M, tr k M ∈ hbig k →
      ∀ w ∈ W.comap (LinearMap.funLeft ℂ ℂ (eq k).symm),
        M *ᵥ w ∈ W.comap (LinearMap.funLeft ℂ ℂ (eq k).symm) := by
    intro M hM w hw
    rw [Submodule.mem_comap, fl] at hw ⊢
    have := hW _ hM _ hw
    rw [tr, submatrix_mulVec_equiv] at this
    convert this using 3
    ext p
    simp
  have hall := fun x => irr_K hk (W.comap (LinearMap.funLeft ℂ ℂ (eq k).symm))
    (trans _ Em_mem) (trans _ Fm_mem) (fun Y hY => trans _ (Y_mem Y hY))
    (u := v ∘ eq k) (by
      rw [Submodule.mem_comap, fl]
      convert hv using 1
      ext q
      simp) (by
      intro h
      apply hv0
      ext q
      have := congrFun h ((eq k).symm q)
      simpa using this) x
  rw [eq_top_iff]
  intro x _
  have := hall (x ∘ eq k)
  rw [Submodule.mem_comap, fl] at this
  convert this using 1
  ext q
  simp

def PP (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∃ h : Submodule ℂ (Matrix (α ⊕ α) (α ⊕ α) ℂ),
    (∀ X ∈ h, ∀ Y ∈ h, X * Y - Y * X ∈ h) ∧
    (∀ X ∈ h, X.transpose * Matrix.fromBlocks 0 1 (-1) 0 + Matrix.fromBlocks 0 1 (-1) 0 * X = 0 ∧
      (X * Matrix.fromBlocks 1 0 0 (-1)).trace = 0) ∧
    (∀ W : Submodule ℂ (α ⊕ α → ℂ), (∀ X ∈ h, ∀ v ∈ W, Matrix.mulVec X v ∈ W) →
      W = ⊥ ∨ W = ⊤)

lemma transferP {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (hα : PP α) : PP β := by
  obtain ⟨h, h1, h2, h3⟩ := hα
  let σ : α ⊕ α ≃ β ⊕ β := Equiv.sumCongr e e
  let L : Matrix (α ⊕ α) (α ⊕ α) ℂ →ₗ[ℂ] Matrix (β ⊕ β) (β ⊕ β) ℂ :=
    { toFun := fun X => X.submatrix σ.symm σ.symm
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hL : ∀ X, L X = X.submatrix σ.symm σ.symm := fun _ => rfl
  have mulL : ∀ X Y, L X * L Y = L (X * Y) := by
    intro X Y; rw [hL, hL, hL]; exact submatrix_mul_equiv X Y _ _ _
  have hJ : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (β ⊕ β) (β ⊕ β) ℂ) =
      L (Matrix.fromBlocks 0 1 (-1) 0) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [hL, σ, one_apply, e.symm.injective.eq_iff]
  have hZ : (Matrix.fromBlocks 1 0 0 (-1) : Matrix (β ⊕ β) (β ⊕ β) ℂ) =
      L (Matrix.fromBlocks 1 0 0 (-1)) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [hL, σ, one_apply, e.symm.injective.eq_iff]
  refine ⟨h.map L, ?_, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    refine ⟨X * Y - Y * X, h1 X hX Y hY, ?_⟩
    rw [map_sub, mulL, mulL]
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨hs, ht⟩ := h2 X hX
    constructor
    · rw [hJ, show (L X).transpose = L X.transpose by rw [hL, hL, transpose_submatrix], mulL, mulL,
        ← map_add, hs, map_zero]
    · rw [hZ, mulL, hL]
      rw [← ht]
      simp only [Matrix.trace, Matrix.diag, submatrix_apply]
      exact Equiv.sum_comp σ.symm (fun i => (X * (Matrix.fromBlocks 1 0 0 (-1) :
        Matrix (α ⊕ α) (α ⊕ α) ℂ)) i i)
  · intro W hW
    have fl : ∀ g : α ⊕ α → ℂ, LinearMap.funLeft ℂ ℂ σ.symm g = g ∘ σ.symm := fun _ => rfl
    have hU : ∀ X ∈ h, ∀ u ∈ W.comap (LinearMap.funLeft ℂ ℂ σ.symm),
        X *ᵥ u ∈ W.comap (LinearMap.funLeft ℂ ℂ σ.symm) := by
      intro X hX u hu
      rw [Submodule.mem_comap, fl] at hu ⊢
      have := hW (L X) ⟨X, hX, rfl⟩ _ hu
      rw [hL, submatrix_mulVec_equiv] at this
      convert this using 3
      ext p; simp
    rcases h3 _ hU with h0 | h0
    · left
      rw [eq_bot_iff]
      intro v hv
      have hv' : v ∘ σ ∈ W.comap (LinearMap.funLeft ℂ ℂ σ.symm) := by
        rw [Submodule.mem_comap, fl]; convert hv using 1; ext q; simp
      rw [h0, Submodule.mem_bot] at hv'
      rw [Submodule.mem_bot]
      ext q
      have := congrFun hv' (σ.symm q)
      simpa using this
    · right
      rw [eq_top_iff]
      intro v _
      have hv' : v ∘ σ ∈ W.comap (LinearMap.funLeft ℂ ℂ σ.symm) := by rw [h0]; trivial
      rw [Submodule.mem_comap, fl] at hv'
      convert hv' using 1; ext q; simp


open scoped Kronecker

noncomputable def η (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / n)

lemma η_ne (n : ℕ) : η n ≠ 0 := Complex.exp_ne_zero _

lemma η_sq (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (η n ^ 2) n := by
  have h : η n ^ 2 = Complex.exp (2 * Real.pi * Complex.I / n) := by
    rw [η, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h]; exact Complex.isPrimitiveRoot_exp n hn

lemma sum_pow_sq (n : ℕ) (hn : 2 ≤ n) : ∑ i : Fin n, η n ^ (2 * (i : ℕ)) = 0 := by
  have hp := η_sq n (by omega)
  have := hp.geom_sum_eq_zero (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun i => η n ^ (2 * i))]
  simpa [pow_mul] using this

lemma sum_pow_sq_inv (n : ℕ) (hn : 2 ≤ n) : ∑ i : Fin n, (η n ^ (2 * (i : ℕ)))⁻¹ = 0 := by
  have hp := (η_sq n (by omega)).inv
  have := hp.geom_sum_eq_zero (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun i => (η n ^ (2 * i))⁻¹)]
  simpa [pow_mul, inv_pow] using this

/-- cosine and sine of half the angle `π i / n`, as complex numbers. -/
noncomputable def cc (n : ℕ) (i : Fin n) : ℂ := (η n ^ (i : ℕ) + (η n ^ (i : ℕ))⁻¹) / 2
noncomputable def ss (n : ℕ) (i : Fin n) : ℂ :=
  (η n ^ (i : ℕ) - (η n ^ (i : ℕ))⁻¹) / (2 * Complex.I)

lemma cs_one (n : ℕ) (i : Fin n) : cc n i ^ 2 + ss n i ^ 2 = 1 := by
  have hu : η n ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (η_ne n)
  simp only [cc, ss]
  field_simp
  rw [Complex.I_sq]
  ring

lemma sum_cs1 (n : ℕ) (hn : 2 ≤ n) : ∑ i : Fin n, (cc n i ^ 2 - ss n i ^ 2) = 0 := by
  have h : ∀ i : Fin n, cc n i ^ 2 - ss n i ^ 2 =
      (η n ^ (2 * (i : ℕ)) + (η n ^ (2 * (i : ℕ)))⁻¹) / 2 := by
    intro i
    have hu : η n ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (η_ne n)
    simp only [cc, ss, pow_mul']
    field_simp
    rw [Complex.I_sq]
    ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib, sum_pow_sq n hn, sum_pow_sq_inv n hn]
  simp

lemma sum_cs2 (n : ℕ) (hn : 2 ≤ n) : ∑ i : Fin n, cc n i * ss n i = 0 := by
  have h : ∀ i : Fin n, cc n i * ss n i =
      (η n ^ (2 * (i : ℕ)) - (η n ^ (2 * (i : ℕ)))⁻¹) / (4 * Complex.I) := by
    intro i
    have hu : η n ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (η_ne n)
    simp only [cc, ss, pow_mul']
    field_simp
    ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, sum_pow_sq n hn, sum_pow_sq_inv n hn]
  simp

noncomputable def pv (n : ℕ) (i : Fin n) : Fin 2 → ℂ := ![cc n i, ss n i]
noncomputable def qv (n : ℕ) (i : Fin n) : Fin 2 → ℂ := ![-ss n i, cc n i]

noncomputable def Bm (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.of fun p x =>
  Sum.elim (fun j => if p.2 = j then pv n j p.1 else 0)
    (fun j => if p.2 = j then qv n j p.1 else 0) x

def eps : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def Om (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  eps ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)

lemma BBt (n : ℕ) : Bm n * (Bm n).transpose = 1 := by
  ext ⟨a, i⟩ ⟨b, k⟩
  simp only [Bm, mul_apply, transpose_apply, of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, one_apply, Prod.mk.injEq]
  by_cases hik : i = k
  · subst hik
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, true_and]
    have h := cs_one n i
    fin_cases a <;> fin_cases b <;> simp [pv, qv] <;> first | ring1 | linear_combination h
  · simp only [ite_mul, zero_mul, mul_ite, mul_zero, hik, and_false, if_false]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero] <;> intro j _ <;>
      split_ifs <;> first | rfl | (exfalso; apply hik; subst_vars; rfl)

lemma BtB (n : ℕ) : (Bm n).transpose * Bm n = 1 := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [Bm, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr, one_apply, Fin.sum_univ_two, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] <;>
    by_cases hij : i = j <;> simp [hij, Ne.symm, pv, qv] <;>
    first | (subst hij; linear_combination cs_one n i) | ring | skip


lemma BtOB (n : ℕ) : (Bm n).transpose * (Om n * Bm n) = OMA.S_mo_337233.Jmat n := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [Bm, Om, OMA.S_mo_337233.Jmat, eps, mul_apply, transpose_apply, of_apply, kronecker_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, one_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] <;>
    by_cases hij : i = j <;> simp [hij, Ne.symm, pv, qv] <;>
    first | ring1 | (subst hij; linear_combination cs_one n i) |
      (subst hij; linear_combination (-1 : ℂ) * cs_one n i) | skip

noncomputable def zm (n : ℕ) (i : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cc n i ^ 2 - ss n i ^ 2, 2 * cc n i * ss n i; 2 * cc n i * ss n i, ss n i ^ 2 - cc n i ^ 2]

lemma BZB (n : ℕ) : Bm n * (OMA.S_mo_337233.Zc n * (Bm n).transpose) =
    ∑ i, zm n i ⊗ₖ (single i i 1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext ⟨a, i⟩ ⟨b, k⟩
  rw [Matrix.sum_apply]
  simp only [Bm, OMA.S_mo_337233.Zc, zm, mul_apply, transpose_apply, of_apply, kronecker_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, single_apply, one_apply,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero, zero_add]
  by_cases hik : i = k
  · subst hik
    fin_cases a <;> fin_cases b <;> simp [pv, qv] <;> ring
  · have : ∀ c : Fin n, ¬ (c = i ∧ c = k) := fun c h => hik (h.1.symm.trans h.2)
    simp [this, hik]

lemma sum_zm (n : ℕ) (hn : 2 ≤ n) : ∑ i, zm n i = 0 := by
  ext a b
  rw [Matrix.sum_apply]
  have h1 := sum_cs1 n hn
  have h2 := sum_cs2 n hn
  rw [Finset.sum_sub_distrib] at h1
  fin_cases a <;> fin_cases b <;> simp [zm]
  · linear_combination h1
  · simp_rw [mul_assoc]; rw [← Finset.mul_sum, h2, mul_zero]
  · simp_rw [mul_assoc]; rw [← Finset.mul_sum, h2, mul_zero]
  · linear_combination (-1 : ℂ) * h1

lemma tr_zm (n : ℕ) (i : Fin n) : (zm n i).trace = 0 := by
  simp [zm, Matrix.trace, Fin.sum_univ_two]

lemma eps_sl (s : Matrix (Fin 2) (Fin 2) ℂ) (hs : s.trace = 0) :
    s.transpose * eps + eps * s = 0 := by
  simp only [Matrix.trace, Fin.sum_univ_two, diag_apply] at hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eps, mul_apply, Fin.sum_univ_two, vecMul, dotProduct] <;>
    first | ring1 | linear_combination hs | linear_combination (-1 : ℂ) * hs |
      linear_combination (2 : ℂ) * hs | linear_combination (-2 : ℂ) * hs

lemma tr_condY (n : ℕ) (hn : 2 ≤ n) (s : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    ((s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Y) *
      (Bm n * (OMA.S_mo_337233.Zc n * (Bm n).transpose))).trace = 0 := by
  rw [BZB, Finset.mul_sum, trace_sum]
  simp only [add_mul, ← mul_kronecker_mul, one_mul, mul_one, trace_add, trace_kronecker,
    trace_single_eq_same, tr_zm, zero_mul, add_zero, mul_one]
  rw [← trace_sum, ← Finset.mul_sum, sum_zm n hn, mul_zero, trace_zero]


/-- The matrix `s ⊗ 1 + 1 ⊗ Y` on `ℂ ^ 2 ⊗ ℂ ^ n`. -/
def KY (n : ℕ) (s : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Y

lemma KY_comm {n : ℕ} (s s' : Matrix (Fin 2) (Fin 2) ℂ) (Y Y' : Matrix (Fin n) (Fin n) ℂ) :
    KY n s Y * KY n s' Y' - KY n s' Y' * KY n s Y = KY n (s * s' - s' * s) (Y * Y' - Y' * Y) := by
  have e1 : (s * s' - s' * s) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      (s * s') ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - (s' * s) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext x y; simp [kronecker_apply, sub_mul]
  have e2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (Y * Y' - Y' * Y) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (Y * Y') - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (Y' * Y) := by
    ext x y; simp [kronecker_apply, mul_sub]
  simp only [KY, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, e1, e2]
  abel

lemma KY_add {n : ℕ} (s s' : Matrix (Fin 2) (Fin 2) ℂ) (Y Y' : Matrix (Fin n) (Fin n) ℂ) :
    KY n s Y + KY n s' Y' = KY n (s + s') (Y + Y') := by
  simp only [KY, add_kronecker, kronecker_add]; abel

lemma KY_smul {n : ℕ} (a : ℂ) (s : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    a • KY n s Y = KY n (a • s) (a • Y) := by
  simp only [KY, smul_add, smul_kronecker, kronecker_smul]

lemma KY_zero {n : ℕ} : KY n 0 0 = 0 := by
  simp [KY]

lemma KY_sp {n : ℕ} {s : Matrix (Fin 2) (Fin 2) ℂ} (hs : s.trace = 0)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.transpose = -Y) :
    (KY n s Y).transpose * Om n + Om n * KY n s Y = 0 := by
  have e : (KY n s Y).transpose = KY n s.transpose Y.transpose := by
    simp only [KY, transpose_add]
    rw [← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one, transpose_one]
  rw [e]
  simp only [KY, Om, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul]
  have h1 : s.transpose * eps = -(eps * s) := eq_neg_of_add_eq_zero_left (eps_sl s hs)
  rw [h1, hY]
  have e3 : (-(eps * s)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      -((eps * s) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext x y; simp [kronecker_apply]
  have e4 : eps ⊗ₖ (-Y) = -(eps ⊗ₖ Y) := by
    ext x y; simp [kronecker_apply]
  rw [e3, e4]
  abel

lemma KY_mulVec {n : ℕ} (s : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin 2 × Fin n → ℂ) :
    KY n s Y *ᵥ w = fun p => (s *ᵥ fun j => w (j, p.2)) p.1 + (Y *ᵥ fun b => w (p.1, b)) p.2 := by
  ext ⟨i, a⟩
  simp only [KY, add_mulVec, Pi.add_apply]
  congr 1
  · simp [mulVec, dotProduct, kronecker_apply, one_apply, Fintype.sum_prod_type, ite_mul,
      mul_ite]
  · simp [mulVec, dotProduct, kronecker_apply, one_apply, Fintype.sum_prod_type, ite_mul,
      mul_ite]

def E2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def F2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

lemma trE2 : E2.trace = 0 := by simp [E2, Matrix.trace]
lemma trF2 : F2.trace = 0 := by simp [F2, Matrix.trace]

def e1L (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin 2 × Fin n → ℂ) where
  toFun z p := if p.1 = 0 then z p.2 else 0
  map_add' := by intros; ext p; by_cases h : p.1 = 0 <;> simp [h]
  map_smul' := by intros; ext p; by_cases h : p.1 = 0 <;> simp [h]

lemma e1L_apply {n : ℕ} (z : Fin n → ℂ) (p : Fin 2 × Fin n) :
    e1L n z p = if p.1 = 0 then z p.2 else 0 := rfl

lemma irrY {n : ℕ} (hn : n ≠ 2) (U : Submodule ℂ (Fin 2 × Fin n → ℂ))
    (hE : ∀ w ∈ U, KY n E2 0 *ᵥ w ∈ U) (hF : ∀ w ∈ U, KY n F2 0 *ᵥ w ∈ U)
    (hY : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y.transpose = -Y → ∀ w ∈ U, KY n 0 Y *ᵥ w ∈ U)
    {u : Fin 2 × Fin n → ℂ} (hu : u ∈ U) (hu0 : u ≠ 0) (x : Fin 2 × Fin n → ℂ) : x ∈ U := by
  have EE : ∀ w, KY n E2 0 *ᵥ (KY n E2 0 *ᵥ w) = 0 := by
    intro w; ext ⟨a, c⟩
    simp only [KY_mulVec]
    fin_cases a <;> simp [E2, mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨w, hw, hw0, hEw⟩ : ∃ w ∈ U, w ≠ 0 ∧ KY n E2 0 *ᵥ w = 0 := by
    by_cases h1 : KY n E2 0 *ᵥ u = 0
    · exact ⟨u, hu, hu0, h1⟩
    · exact ⟨_, hE _ hu, h1, EE u⟩
  have hw1 : ∀ c, w (1, c) = 0 := by
    intro c
    have := congrFun hEw (0, c)
    simp only [KY_mulVec] at this
    simpa [E2, mulVec, dotProduct, Fin.sum_univ_two] using this
  have hwy : w = e1L n (fun c => w (0, c)) := by
    ext ⟨a, c⟩
    fin_cases a <;> simp [e1L_apply, hw1]
  have hy0 : (fun c => w (0, c)) ≠ 0 := by
    intro h; apply hw0; rw [hwy, h, map_zero]
  have hS : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y.transpose = -Y →
      ∀ z ∈ U.comap (e1L n), Y *ᵥ z ∈ U.comap (e1L n) := by
    intro Y hY' z hz
    rw [Submodule.mem_comap] at hz ⊢
    have h := hY Y hY' _ hz
    convert h using 1
    ext ⟨a, c⟩
    simp only [KY_mulVec]
    fin_cases a <;> simp [e1L_apply, mulVec, dotProduct]
  have he : ∀ d, (Pi.single (0, d) 1 : Fin 2 × Fin n → ℂ) ∈ U := by
    intro d
    have h := so_irr hn _ hS (show (fun c => w (0, c)) ∈ U.comap (e1L n) by
      rw [Submodule.mem_comap, ← hwy]; exact hw) hy0 d
    rw [Submodule.mem_comap] at h
    convert h using 1
    ext ⟨a, c⟩
    fin_cases a <;> simp [e1L_apply, Pi.single_apply, Prod.ext_iff]
  have hf : ∀ d, (Pi.single (1, d) 1 : Fin 2 × Fin n → ℂ) ∈ U := by
    intro d
    have h := hF _ (he d)
    convert h using 1
    ext ⟨a, c⟩
    simp only [KY_mulVec]
    fin_cases a <;>
      simp [F2, mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Prod.ext_iff]
  have hall : ∀ p : Fin 2 × Fin n, (Pi.single p 1 : Fin 2 × Fin n → ℂ) ∈ U := by
    rintro ⟨a, d⟩
    fin_cases a
    · exact he d
    · exact hf d
  have e : x = ∑ p, x p • (Pi.single p 1 : Fin 2 × Fin n → ℂ) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact U.sum_mem fun p _ => U.smul_mem _ (hall p)


lemma conj_mul {n : ℕ} (K K' : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    ((Bm n).transpose * K * Bm n) * ((Bm n).transpose * K' * Bm n) =
      (Bm n).transpose * (K * K') * Bm n := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Bm n) (Bm n).transpose, BBt, Matrix.one_mul]

/-- The subalgebra `sl(2) ⊗ 1 + 1 ⊗ so(n)`, written in the symplectic basis given by `Bm`. -/
noncomputable def hS (n : ℕ) : Submodule ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) where
  carrier := {X | ∃ s : Matrix (Fin 2) (Fin 2) ℂ, ∃ Y : Matrix (Fin n) (Fin n) ℂ,
    s.trace = 0 ∧ Y.transpose = -Y ∧ X = (Bm n).transpose * KY n s Y * Bm n}
  add_mem' := by
    rintro _ _ ⟨s, Y, hs, hY, rfl⟩ ⟨s', Y', hs', hY', rfl⟩
    refine ⟨s + s', Y + Y', by rw [trace_add, hs, hs', add_zero],
      by rw [transpose_add, hY, hY', neg_add], ?_⟩
    rw [← KY_add, Matrix.mul_add, Matrix.add_mul]
  zero_mem' := ⟨0, 0, by simp, by simp, by rw [KY_zero]; simp⟩
  smul_mem' := by
    rintro a _ ⟨s, Y, hs, hY, rfl⟩
    refine ⟨a • s, a • Y, by rw [trace_smul, hs, smul_zero],
      by rw [transpose_smul, hY, smul_neg], ?_⟩
    rw [← KY_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma mainBig (n : ℕ) (hn : 3 ≤ n) : ∃ h : Submodule ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
    (∀ X ∈ h, ∀ Y ∈ h, X * Y - Y * X ∈ h) ∧
    (∀ X ∈ h, X.transpose * OMA.S_mo_337233.Jmat n + OMA.S_mo_337233.Jmat n * X = 0 ∧ (X * OMA.S_mo_337233.Zc n).trace = 0) ∧
    (∀ W : Submodule ℂ (Fin n ⊕ Fin n → ℂ), (∀ X ∈ h, ∀ v ∈ W, Matrix.mulVec X v ∈ W) →
      W = ⊥ ∨ W = ⊤) := by
  refine ⟨hS n, ?_, ?_, ?_⟩
  · rintro _ ⟨s, Y, hs, hY, rfl⟩ _ ⟨s', Y', hs', hY', rfl⟩
    refine ⟨s * s' - s' * s, Y * Y' - Y' * Y, ?_, ?_, ?_⟩
    · rw [trace_sub, trace_mul_comm, sub_self]
    · rw [transpose_sub, transpose_mul, transpose_mul, hY, hY']
      simp only [neg_mul_neg]; abel
    · rw [conj_mul, conj_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, KY_comm]
  · rintro _ ⟨s, Y, hs, hY, rfl⟩
    constructor
    · rw [← BtOB n, transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (Bm n) (Bm n).transpose, BBt, Matrix.one_mul]
      rw [← Matrix.mul_add, ← Matrix.mul_assoc (KY n s Y).transpose, ← Matrix.mul_assoc (Om n),
        ← Matrix.add_mul, KY_sp hs hY, Matrix.zero_mul, Matrix.mul_zero]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc]
      have := tr_condY n (by omega) s Y
      rw [KY]
      convert this using 2
  · intro W hW
    by_cases h0 : W = ⊥
    · exact Or.inl h0
    right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have trans : ∀ K : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ,
        (Bm n).transpose * K * Bm n ∈ hS n →
        ∀ w ∈ W.comap (Matrix.mulVecLin (Bm n).transpose),
          K *ᵥ w ∈ W.comap (Matrix.mulVecLin (Bm n).transpose) := by
      intro K hK w hw
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hw ⊢
      have := hW _ hK _ hw
      rwa [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, BBt, Matrix.mul_one,
        ← Matrix.mulVec_mulVec] at this
    have hall := fun x => irrY (by omega) (W.comap (Matrix.mulVecLin (Bm n).transpose))
      (trans _ ⟨E2, 0, trE2, by simp, rfl⟩) (trans _ ⟨F2, 0, trF2, by simp, rfl⟩)
      (fun Y hY => trans _ ⟨0, Y, by simp, hY, rfl⟩)
      (u := Bm n *ᵥ v) (by
        rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, BtB,
          Matrix.one_mulVec]
        exact hv) (by
        intro h
        apply hv0
        have := congrArg (fun z => (Bm n).transpose *ᵥ z) h
        simpa [Matrix.mulVec_mulVec, BtB] using this) x
    rw [eq_top_iff]
    intro x _
    have := hall (Bm n *ᵥ x)
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, BtB,
      Matrix.one_mulVec] at this



abbrev i0 : Fin 1 ⊕ Fin 1 := Sum.inl 0
abbrev j0 : Fin 1 ⊕ Fin 1 := Sum.inr 0

lemma diag1_zero (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
    (h1 : X.transpose * OMA.S_mo_337233.Jmat 1 + OMA.S_mo_337233.Jmat 1 * X = 0) (h2 : (X * OMA.S_mo_337233.Zc 1).trace = 0) :
    X i0 i0 = 0 ∧ X j0 j0 = 0 := by
  have e1 := congrFun (congrFun h1 i0) j0
  simp [OMA.S_mo_337233.Jmat, mul_apply, Fintype.sum_sum_type, transpose_apply, one_apply] at e1
  simp [OMA.S_mo_337233.Zc, Matrix.trace, mul_apply, Fintype.sum_sum_type, one_apply] at h2
  exact ⟨by linear_combination (1/2 : ℂ) * e1 + (1/2 : ℂ) * h2,
    by linear_combination (1/2 : ℂ) * e1 - (1/2 : ℂ) * h2⟩

lemma vec1_eq (v : Fin 1 ⊕ Fin 1 → ℂ) : v = Sum.elim (fun _ => v i0) (fun _ => v j0) := by
  ext x; rcases x with x | x <;> fin_cases x <;> rfl

lemma mv1_eq (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) (v : Fin 1 ⊕ Fin 1 → ℂ) :
    X *ᵥ v = Sum.elim (fun _ => X i0 i0 * v i0 + X i0 j0 * v j0)
      (fun _ => X j0 i0 * v i0 + X j0 j0 * v j0) := by
  ext x; rcases x with x | x <;> fin_cases x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

lemma no1 : ¬ ∃ h : Submodule ℂ (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ),
    (∀ X ∈ h, ∀ Y ∈ h, X * Y - Y * X ∈ h) ∧
    (∀ X ∈ h, X.transpose * OMA.S_mo_337233.Jmat 1 + OMA.S_mo_337233.Jmat 1 * X = 0 ∧ (X * OMA.S_mo_337233.Zc 1).trace = 0) ∧
    (∀ W : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ), (∀ X ∈ h, ∀ v ∈ W, Matrix.mulVec X v ∈ W) →
      W = ⊥ ∨ W = ⊤) := by
  rintro ⟨h, hc, hs, hirr⟩
  have hd : ∀ X ∈ h, X i0 i0 = 0 ∧ X j0 j0 = 0 := fun X hX => diag1_zero X (hs X hX).1 (hs X hX).2
  -- any two elements have proportional off-diagonal entries
  have hprop : ∀ X ∈ h, ∀ Y ∈ h, X i0 j0 * Y j0 i0 = Y i0 j0 * X j0 i0 := by
    intro X hX Y hY
    have h1 := (hd _ (hc X hX Y hY)).1
    obtain ⟨a1, a2⟩ := hd X hX
    obtain ⟨b1, b2⟩ := hd Y hY
    simp [mul_apply, Fintype.sum_sum_type, a1, a2, b1, b2] at h1
    linear_combination h1
  -- the invariant line
  obtain ⟨v, u, hv0, hu, hvi⟩ : ∃ v u : Fin 1 ⊕ Fin 1 → ℂ, v ≠ 0 ∧ (∀ t : ℂ, t • v ≠ u) ∧
      ∀ X ∈ h, ∃ t : ℂ, X *ᵥ v = t • v := by
    by_cases hb : ∀ X ∈ h, X i0 j0 = 0
    · refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), Sum.elim (fun _ => 1) (fun _ => 0), ?_, ?_,
        fun X hX => ⟨0, ?_⟩⟩
      · intro h0; have := congrFun h0 j0; simp at this
      · intro t ht; have := congrFun ht i0; simp at this
      · rw [mv1_eq]
        obtain ⟨a1, a2⟩ := hd X hX
        ext x; rcases x with x | x <;> fin_cases x <;> simp [a1, a2, hb X hX]
    · push Not at hb
      obtain ⟨X0, hX0, hb0⟩ := hb
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self (X0 i0 j0 * X0 j0 i0)
      refine ⟨Sum.elim (fun _ => X0 i0 j0) (fun _ => μ), Sum.elim (fun _ => 0) (fun _ => 1), ?_, ?_,
        fun X hX => ⟨X i0 j0 * μ / X0 i0 j0, ?_⟩⟩
      · intro h0; have := congrFun h0 i0; simp at this; exact hb0 this
      · intro t ht
        have e1 := congrFun ht i0
        have e2 := congrFun ht j0
        simp at e1 e2
        rcases e1 with rfl | e1
        · simp at e2
        · exact hb0 e1
      · rw [mv1_eq]
        obtain ⟨a1, a2⟩ := hd X hX
        have hp := hprop X0 hX0 X hX
        ext x; rcases x with x | x <;> fin_cases x <;> simp [a1, a2]
        · field_simp
        · field_simp
          linear_combination X0 i0 j0 * hp + X i0 j0 * hμ
  let W : Submodule ℂ (Fin 1 ⊕ Fin 1 → ℂ) := Submodule.span ℂ {v}
  have hW : ∀ X ∈ h, ∀ w ∈ W, X *ᵥ w ∈ W := by
    intro X hX w hw
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨t, ht⟩ := hvi X hX
    rw [mulVec_smul, ht, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨s * t, rfl⟩
  rcases hirr W hW with h0 | h0
  · apply hv0
    have : v ∈ W := Submodule.mem_span_singleton_self v
    rw [h0, Submodule.mem_bot] at this
    exact this
  · have : u ∈ W := by rw [h0]; trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp this
    exact hu t ht


end OMA.P337233

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  intro n hn
  constructor
  · intro hex
    by_contra hlt
    obtain rfl : n = 1 := by omega
    exact OMA.P337233.no1 hex
  · intro h2
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      exact OMA.P337233.transferP (Equiv.prodUnique (Fin 2) (Fin 1)) (OMA.P337233.mainK 1)
    · exact OMA.P337233.mainBig n h
