import OMAStatements.S_arxiv_2312_06076
import Mathlib

-- Problem: On the H-type deviation of step two Carnot groups
-- Statement: statements/arxiv-2312.06076.lean (declaration OMA.S_arxiv_2312_06076.main)
-- Credit: @mjkang-estrella
-- Known result: L. Nalon and J. T. Tyson, On the H-type deviation of step two Carnot groups,
-- arXiv 2312.06076v2, Corollary 1.2. This file is a machine-checked version of the second proof
-- given there (section 3): the canonical vertical metric, the identity
-- ‖A² + I‖² = ‖A²‖² − 2 ‖A‖² + m and the inequality 2 ‖A²‖² ≤ ‖A‖⁴ for skew A, which is proved
-- here from a four-index sum of squares.

namespace OMA.S_arxiv_2312_06076

open Matrix

/-- Moving the last of three summation indices to the front. -/
theorem sum3_rot {m : ℕ} (f : Fin m → Fin m → Fin m → ℝ) :
    ∑ j, ∑ k, ∑ l, f j k l = ∑ l, ∑ j, ∑ k, f j k l := by
  calc ∑ j, ∑ k, ∑ l, f j k l = ∑ j, ∑ l, ∑ k, f j k l :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, f j k l := Finset.sum_comm

/-- Exchanging two pairs of summation indices. -/
theorem sum4_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f a b i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm

-- The inequality 2 ‖A²‖² ≤ ‖A‖⁴ for skew A (Hilbert–Schmidt norms).

theorem sq_sums_1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) ^ 2 = (∑ i, ∑ j, A i j ^ 2) ^ 2 := by
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem sq_sums_2 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, (A i k * A j l) ^ 2 = (∑ i, ∑ j, A i j ^ 2) ^ 2 := by
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem sq_sums_3 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, (A i l * A j k) ^ 2 = (∑ i, ∑ j, A i j ^ 2) ^ 2 := by
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem frob_sq_expand {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, ((A * A) i j) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, (A i k * A k j) * (A i l * A l j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, sq, Finset.sum_mul_sum]

theorem cross_1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (A i k * A j l) = ∑ i, ∑ j, ((A * A) i j) ^ 2 := by
  rw [frob_sq_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum3_rot]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem cross_2 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ i j, A j i = -A i j) :
    ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (A i l * A j k) = -∑ i, ∑ j, ((A * A) i j) ^ 2 := by
  rw [frob_sq_expand, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hA l k]
  ring

theorem cross_3 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ i j, A j i = -A i j) :
    ∑ i, ∑ j, ∑ k, ∑ l, (A i k * A j l) * (A i l * A j k) = ∑ i, ∑ j, ((A * A) i j) ^ 2 := by
  rw [frob_sq_expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hA l j, hA k j]
  ring

/-- For a skew-symmetric real matrix `A`, `2 ‖A²‖²_HS ≤ ‖A‖⁴_HS`, from the four-index identity
`∑ (A_ij A_kl − A_ik A_jl + A_il A_jk)² = 3 ‖A‖⁴_HS − 6 ‖A²‖²_HS`. -/
theorem skew_ineq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ i j, A j i = -A i j) :
    2 * ∑ i, ∑ j, ((A * A) i j) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) ^ 2 := by
  have hsplit : ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l - A i k * A j l + A i l * A j k) ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) ^ 2 + ∑ i, ∑ j, ∑ k, ∑ l, (A i k * A j l) ^ 2
      + ∑ i, ∑ j, ∑ k, ∑ l, (A i l * A j k) ^ 2
      - 2 * ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (A i k * A j l)
      + 2 * ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (A i l * A j k)
      - 2 * ∑ i, ∑ j, ∑ k, ∑ l, (A i k * A j l) * (A i l * A j k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hnn : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l - A i k * A j l + A i l * A j k) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => sq_nonneg _
  have e1 := sq_sums_1 A
  have e2 := sq_sums_2 A
  have e3 := sq_sums_3 A
  have e4 := cross_1 A
  have e5 := cross_2 A hA
  have e6 := cross_3 A hA
  linarith

/-- `‖A² + I‖²_HS = ‖A²‖²_HS − 2 ‖A‖²_HS + m` for skew `A`. -/
theorem frob_sq_add_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ i j, A j i = -A i j) :
    ∑ i, ∑ j, ((A ^ 2 + 1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2
      = ∑ i, ∑ j, ((A * A) i j) ^ 2 - 2 * ∑ i, ∑ j, A i j ^ 2 + m := by
  have hd : ∀ i, (A * A) i i = -∑ j, A i j ^ 2 := by
    intro i
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA i j]
    ring
  have hpt : ∀ i j, ((A ^ 2 + 1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2
      = ((A * A) i j) ^ 2 + (if i = j then 2 * (A * A) i i + 1 else 0) := by
    intro i j
    rw [sq A, Matrix.add_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      ring
    · ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

-- The canonical vertical metric g_v°(μ, ν) = ½ ⟨J_μ, J_ν⟩_HS.

theorem quad_Q0 {m k : ℕ} (c : Fin m → Fin m → Fin k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ a b, Q a b = (1 / 2 : ℝ) * ∑ i, ∑ j, c i j a * c i j b) (μ : Fin k → ℝ) :
    μ ⬝ᵥ (Q *ᵥ μ) = (1 / 2 : ℝ) * ∑ i, ∑ j, kaplan c μ i j ^ 2 := by
  have lhs : μ ⬝ᵥ (Q *ᵥ μ)
      = (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ i, ∑ j, (μ a * c i j a) * (μ b * c i j b) := by
    simp only [dotProduct, mulVec, hQ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have rhs : ∑ i, ∑ j, kaplan c μ i j ^ 2
      = ∑ i, ∑ j, ∑ a, ∑ b, (μ a * c i j a) * (μ b * c i j b) := by
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [kaplan, Matrix.of_apply]
    rw [sq, Finset.sum_mul_sum]
  rw [lhs, rhs, sum4_swap]

theorem Q0_posDef {m k : ℕ} (c : Fin m → Fin m → Fin k → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun p : Fin m × Fin m => c p.1 p.2) = ⊤)
    (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ a b, Q a b = (1 / 2 : ℝ) * ∑ i, ∑ j, c i j a * c i j b) : Q.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · show Qᴴ = Q
    ext a b
    rw [Matrix.conjTranspose_apply, star_trivial, hQ, hQ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro x hx
    rw [star_trivial, quad_Q0 c Q hQ x]
    obtain ⟨i0, j0, hne⟩ : ∃ i j, kaplan c x i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      have hdot : ∀ p : Fin m × Fin m, x ⬝ᵥ c p.1 p.2 = 0 := fun p => by
        have := hall p.2 p.1
        simpa [kaplan, dotProduct] using this
      have hmem : x ∈ Submodule.span ℝ (Set.range fun p : Fin m × Fin m => c p.1 p.2) := by
        rw [hspan]
        exact Submodule.mem_top
      obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
      have hxx : x ⬝ᵥ x = 0 := by
        calc x ⬝ᵥ x = x ⬝ᵥ (∑ p, t p • c p.1 p.2) := by rw [ht]
          _ = ∑ p, t p * (x ⬝ᵥ c p.1 p.2) := by
            rw [dotProduct_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [dotProduct_smul, smul_eq_mul]
          _ = 0 := by simp [hdot]
      exact dotProduct_self_eq_zero.mp hxx
    have hpos : 0 < ∑ i, ∑ j, kaplan c x i j ^ 2 := by
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
        ⟨i0, Finset.mem_univ _, ?_⟩
      exact Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨j0, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))⟩
    linarith

-- The bound on δ(G, g_v°), hence on δ(G).

theorem devAt_le {m k : ℕ} (c : Fin m → Fin m → Fin k → ℝ) (hc : ∀ i j, c j i = -c i j)
    (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ a b, Q a b = (1 / 2 : ℝ) * ∑ i, ∑ j, c i j a * c i j b) :
    deviationAt c Q ≤ Real.sqrt (((m : ℝ) - 2) / m) := by
  unfold deviationAt
  have hS : sSup ((fun μ => hsNorm (kaplan c μ ^ 2 + 1)) '' {μ : Fin k → ℝ | μ ⬝ᵥ (Q *ᵥ μ) = 1})
      ≤ Real.sqrt ((m : ℝ) - 2) := by
    apply Real.sSup_le _ (Real.sqrt_nonneg _)
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Set.mem_ofPred_eq] at hμ
    have hF : ∑ i, ∑ j, kaplan c μ i j ^ 2 = 2 := by
      rw [quad_Q0 c Q hQ μ] at hμ
      linarith
    have hskew : ∀ i j, kaplan c μ j i = -kaplan c μ i j := by
      intro i j
      simp only [kaplan, Matrix.of_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc i j, Pi.neg_apply]
      ring
    unfold hsNorm
    apply Real.sqrt_le_sqrt
    rw [frob_sq_add_one _ hskew]
    have := skew_ineq _ hskew
    rw [hF] at this
    linarith
  calc (1 / Real.sqrt m) * sSup ((fun μ => hsNorm (kaplan c μ ^ 2 + 1)) ''
          {μ : Fin k → ℝ | μ ⬝ᵥ (Q *ᵥ μ) = 1})
      ≤ (1 / Real.sqrt m) * Real.sqrt ((m : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = Real.sqrt (((m : ℝ) - 2) / m) := by
        rw [Real.sqrt_div' _ (Nat.cast_nonneg m)]
        ring

theorem main_proof :
    ∀ (m k : ℕ), 0 < k → ∀ c : Fin m → Fin m → Fin k → ℝ,
      (∀ i j, c j i = -c i j) →
      Submodule.span ℝ (Set.range fun p : Fin m × Fin m => c p.1 p.2) = ⊤ →
      deviation c ≤ Real.sqrt (((m : ℝ) - 2) / m) := by
  intro m k _ c hc hspan
  have hQ : ∀ a b, (Matrix.of fun a b => (1 / 2 : ℝ) * ∑ i, ∑ j, c i j a * c i j b :
      Matrix (Fin k) (Fin k) ℝ) a b = (1 / 2 : ℝ) * ∑ i, ∑ j, c i j a * c i j b :=
    fun a b => rfl
  have hbdd : BddBelow (deviationAt c '' {Q : Matrix (Fin k) (Fin k) ℝ | Q.PosDef}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    unfold deviationAt
    apply mul_nonneg (by positivity)
    apply Real.sSup_nonneg
    rintro _ ⟨μ, _, rfl⟩
    exact Real.sqrt_nonneg _
  unfold deviation
  exact le_trans (csInf_le hbdd ⟨_, Q0_posDef c hspan _ hQ, rfl⟩) (devAt_le c hc _ hQ)

end OMA.S_arxiv_2312_06076

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06076.main := OMA.S_arxiv_2312_06076.main_proof
