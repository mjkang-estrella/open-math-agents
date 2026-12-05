import OMAStatements.S_mo_104683

namespace OMA.X_mo_104683

open Matrix
open scoped BigOperators InnerProductSpace ENNReal

abbrev Width (n : ℕ) := 4^n
abbrev V (n : ℕ) := Fin (n+1) ⊕ (Fin n ⊕ Fin (Width n+1))
abbrev U (n : ℕ) := Fin n ⊕ (Fin n ⊕ Option (Fin (Width n)))

abbrev vX {n : ℕ} (i : Fin (n+1)) : V n := Sum.inl i
abbrev vY {n : ℕ} (i : Fin n) : V n := Sum.inr (Sum.inl i)
abbrev vZ {n : ℕ} (i : Fin (Width n+1)) : V n := Sum.inr (Sum.inr i)

abbrev uHalf {n : ℕ} (i : Fin n) : U n := Sum.inl i
abbrev uEq {n : ℕ} (i : Fin n) : U n := Sum.inr (Sum.inl i)
abbrev uTie (n : ℕ) : U n := Sum.inr (Sum.inr none)
abbrev uClone {n : ℕ} (i : Fin (Width n)) : U n := Sum.inr (Sum.inr (some i))

noncomputable def δ {α : Type*} [DecidableEq α] (i j : α) : ℝ :=
  if j = i then 1 else 0

lemma δ_same {α : Type*} [DecidableEq α] (i : α) : δ i i = 1 := by simp [δ]

lemma δ_other {α : Type*} [DecidableEq α] {i j : α} (h : j ≠ i) : δ i j = 0 := if_neg h

lemma δ_sum {α : Type*} [DecidableEq α] [Fintype α] (i : α) (x : α → ℝ) :
    (∑ j, δ i j*x j) = x i := by simp [δ, ite_mul]

lemma δ_sum' {α : Type*} [DecidableEq α] [Fintype α] (i : α) (x : α → ℝ) :
    (∑ j, x j*δ i j) = x i := by simp [δ, mul_ite]

noncomputable def D (n : ℕ) : Matrix (U n) (V n) ℝ
  | Sum.inl i, v => δ (vX i.castSucc) v - δ (vX i.succ) v - δ (vY i) v
  | Sum.inr (Sum.inl i), v => δ (vY i) v - δ (vX i.succ) v
  | Sum.inr (Sum.inr none), v => δ (vZ 0) v - δ (vX (Fin.last n)) v
  | Sum.inr (Sum.inr (some i)), v => δ (vZ i.succ) v - δ (vZ i.castSucc) v

lemma D_half (n : ℕ) (x : V n → ℝ) (i : Fin n) :
    (D n *ᵥ x) (uHalf i) = x (vX i.castSucc) - x (vX i.succ) - x (vY i) := by
  simp [Matrix.mulVec, dotProduct, D, sub_mul, Finset.sum_sub_distrib, δ_sum]

lemma D_eq (n : ℕ) (x : V n → ℝ) (i : Fin n) :
    (D n *ᵥ x) (uEq i) = x (vY i) - x (vX i.succ) := by
  simp [Matrix.mulVec, dotProduct, D, sub_mul, Finset.sum_sub_distrib, δ_sum]

lemma D_tie (n : ℕ) (x : V n → ℝ) :
    (D n *ᵥ x) (uTie n) = x (vZ 0) - x (vX (Fin.last n)) := by
  simp [Matrix.mulVec, dotProduct, D, sub_mul, Finset.sum_sub_distrib, δ_sum]

lemma D_clone (n : ℕ) (x : V n → ℝ) (i : Fin (Width n)) :
    (D n *ᵥ x) (uClone i) = x (vZ i.succ) - x (vZ i.castSucc) := by
  simp [Matrix.mulVec, dotProduct, D, sub_mul, Finset.sum_sub_distrib, δ_sum]

noncomputable def w (n : ℕ) : V n → ℝ
  | Sum.inl i => (1/2 : ℝ)^i.val
  | Sum.inr (Sum.inl i) => (1/2 : ℝ)^(i.val+1)
  | Sum.inr (Sum.inr _) => (1/2 : ℝ)^n

lemma D_w (n : ℕ) : D n *ᵥ w n = 0 := by
  funext u
  rcases u with i | (i | (_ | i))
  · rw [D_half]
    change (1/2:ℝ)^i.val-(1/2:ℝ)^(i.val+1)-(1/2:ℝ)^(i.val+1) = 0
    rw [pow_succ]; ring
  · rw [D_eq]
    simp [w]
  · rw [D_tie]
    simp [w]
  · rw [D_clone]
    simp [w]

lemma D_kernel (n : ℕ) (x : V n → ℝ) (h : D n *ᵥ x = 0) :
    ∀ v, x v = x (vX 0) * w n v := by
  have hX (i : Fin (n+1)) : x (vX i) = x (vX 0)*w n (vX i) := by
    induction i using Fin.induction with
    | zero => simp [w]
    | succ i ih =>
      have h₁ := congrFun h (uHalf i)
      have h₂ := congrFun h (uEq i)
      rw [D_half, Pi.zero_apply] at h₁
      rw [D_eq, Pi.zero_apply] at h₂
      change x (vX i.castSucc) = x (vX 0)*(1/2:ℝ)^i.val at ih
      change x (vX i.succ) = x (vX 0)*(1/2:ℝ)^(i.val+1)
      rw [pow_succ, ← mul_assoc, ← ih]
      linarith
  have hY (i : Fin n) : x (vY i) = x (vX 0)*w n (vY i) := by
    have hh := congrFun h (uEq i)
    rw [D_eq, Pi.zero_apply] at hh
    exact (sub_eq_zero.mp hh).trans (hX i.succ)
  have hZ (i : Fin (Width n+1)) : x (vZ i) = x (vX 0)*w n (vZ i) := by
    induction i using Fin.induction with
    | zero =>
      have hh := congrFun h (uTie n)
      rw [D_tie, Pi.zero_apply] at hh
      exact (sub_eq_zero.mp hh).trans (hX (Fin.last n))
    | succ i ih =>
      have hh := congrFun h (uClone i)
      rw [D_clone, Pi.zero_apply] at hh
      exact (sub_eq_zero.mp hh).trans ih
  rintro (i | (i | i))
  · exact hX i
  · exact hY i
  · exact hZ i

lemma w_nonneg (n : ℕ) (i : V n) : 0 ≤ w n i := by
  rcases i with i | (i | i) <;> simp [w, pow_nonneg]

lemma w_start (n : ℕ) : w n (vX 0) = 1 := by simp [w]

lemma w_clone (n : ℕ) (i : Fin (Width n+1)) : w n (vZ i) = (1/2:ℝ)^n := rfl

noncomputable def wSquare (n : ℕ) : ℝ := ∑ i, (w n i)^2

lemma wSquare_pos (n : ℕ) : 0 < wSquare n := by
  have hh : (w n (vX 0))^2 ≤ wSquare n :=
    Finset.single_le_sum (fun i _ => sq_nonneg (w n i)) (Finset.mem_univ _)
  rw [w_start] at hh
  linarith

lemma geometric_half (s : ℕ) : (∑ i ∈ Finset.range s, (1/2:ℝ)^i) ≤ 2 := by
  have h (n : ℕ) : (∑ i ∈ Finset.range n, (1/2:ℝ)^i) = 2-2*(1/2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) s
  linarith

lemma wSquare_le (n : ℕ) : wSquare n ≤ 6 := by
  rw [wSquare, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have ha : (∑ i : Fin (n+1), (w n (vX i))^2) ≤ 2 := by
    simp only [w]
    calc
      _ ≤ ∑ i : Fin (n+1), (1/2:ℝ)^i.val := Finset.sum_le_sum fun i _ => by
        have h0 : 0 ≤ (1/2:ℝ)^i.val := by positivity
        have h1 : (1/2:ℝ)^i.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        simpa only [pow_two] using mul_le_of_le_one_right h0 h1
      _ ≤ 2 := by rw [Fin.sum_univ_eq_sum_range]; exact geometric_half _
  have hb : (∑ i : Fin n, (w n (vY i))^2) ≤ 2 := by
    simp only [w]
    calc
      _ ≤ ∑ i : Fin n, (1/2:ℝ)^i.val := Finset.sum_le_sum fun i _ => by
        have h0 : 0 ≤ (1/2:ℝ)^i.val := by positivity
        have h1 : (1/2:ℝ)^i.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        change ((1/2 : ℝ)^(i.val+1))^2 ≤ (1/2:ℝ)^i.val
        rw [pow_succ (1/2:ℝ) i.val]
        have h2 : (1/2:ℝ)^i.val * ((1/2:ℝ)^i.val) ≤ (1/2:ℝ)^i.val :=
          mul_le_of_le_one_right h0 h1
        nlinarith
      _ ≤ 2 := by rw [Fin.sum_univ_eq_sum_range]; exact geometric_half _
  have hc : (∑ i : Fin (Width n+1), (w n (vZ i))^2) ≤ 2 := by
    simp only [w, Finset.sum_const, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, Width, Nat.cast_pow, Nat.cast_ofNat]
    have hmul : (4:ℝ)^n * (((1/2:ℝ)^n)^2) = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
      norm_num
    have hn : ((1/2:ℝ)^n)^2 ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  linarith

noncomputable def alpha (n : ℕ) (x : V n → ℝ) : ℝ :=
  (∑ i, x i*w n i)/wSquare n

lemma D_adjoint_range (n : ℕ) (x : V n → ℝ) :
    ∃ y : U n → ℝ, (D n).transpose *ᵥ y = fun i => x i - alpha n x*w n i := by
  let T := (D n).toEuclideanLin
  let z : EuclideanSpace ℝ (V n) := WithLp.toLp 2 (fun i => x i-alpha n x*w n i)
  have hz : z ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hzero : D n *ᵥ WithLp.ofLp u = 0 := by
      have hh := LinearMap.mem_ker.mp hu
      exact congrArg WithLp.ofLp hh
    have hker := D_kernel n (WithLp.ofLp u) hzero
    have hprod : (∑ i, (x i-alpha n x*w n i)*w n i) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← pow_two]
      change _ - alpha n x * wSquare n = 0
      rw [alpha, div_mul_cancel₀ _ (wSquare_pos n).ne', sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm]
    change (∑ i, (WithLp.ofLp u) i*(x i-alpha n x*w n i)) = 0
    calc
      _ = ∑ i, (WithLp.ofLp u) (vX 0)*((x i-alpha n x*w n i)*w n i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hker i]
        ring
      _ = _ := by rw [← Finset.mul_sum, hprod, mul_zero]
  rw [T.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hz
  obtain ⟨y,hy⟩ := hz
  exact ⟨WithLp.ofLp y, congrArg WithLp.ofLp hy⟩


section Blocks

open scoped Kronecker

abbrev Ticks (m : ℕ) := Fin (m+1)
abbrev Block (n m : ℕ) := (U n × Ticks m) ⊕ (V n × Ticks m)

noncomputable def E (m : ℕ) : Matrix (Ticks m) (Ticks m) ℝ :=
  fun i j => δ i j - if i.val = j.val+1 then 1 else 0

lemma E_row_zero (m : ℕ) (j : Ticks m) : E m 0 j = δ 0 j := by simp [E]

lemma E_row_succ (m : ℕ) (i : Fin m) (j : Ticks m) :
    E m i.succ j = δ i.succ j - δ i.castSucc j := by
  have h : i.succ.val = j.val+1 ↔ j=i.castSucc := by
    simp [Fin.ext_iff, eq_comm]
  simp only [E, h, δ]

lemma E_col_last (m : ℕ) (i : Ticks m) : E m i (Fin.last m) = δ (Fin.last m) i := by
  have h : i.val ≠ m+1 := i.isLt.ne
  simp [E,h, δ, eq_comm]

lemma E_col_cast (m : ℕ) (i : Ticks m) (j : Fin m) :
    E m i j.castSucc = δ j.castSucc i - δ j.succ i := by
  have h : i.val = j.castSucc.val+1 ↔ i = j.succ := by
    simp [Fin.ext_iff]
  simp only [E, h, δ, eq_comm]

lemma E_zero (m : ℕ) (x : Ticks m → ℝ) :
    (E m *ᵥ x) 0 = x 0 := by
  simp [Matrix.mulVec, dotProduct, E_row_zero, δ_sum]

lemma E_succ (m : ℕ) (x : Ticks m → ℝ) (i : Fin m) :
    (E m *ᵥ x) i.succ = x i.succ - x i.castSucc := by
  simp [Matrix.mulVec, dotProduct, E_row_succ, sub_mul, Finset.sum_sub_distrib, δ_sum]

lemma ET_last (m : ℕ) (x : Ticks m → ℝ) :
    ((E m)ᵀ *ᵥ x) (Fin.last m) = x (Fin.last m) := by
  simp [Matrix.mulVec, dotProduct, E_col_last, δ_sum]

lemma ET_cast (m : ℕ) (x : Ticks m → ℝ) (i : Fin m) :
    ((E m)ᵀ *ᵥ x) i.castSucc = x i.castSucc - x i.succ := by
  simp [Matrix.mulVec, dotProduct, E_col_cast, sub_mul, Finset.sum_sub_distrib, δ_sum]

lemma E_inj_zero (m : ℕ) (x : Ticks m → ℝ) (h : E m *ᵥ x = 0) : x = 0 := by
  ext i
  induction i using Fin.induction with
  | zero =>
    simpa only [E_zero, Pi.zero_apply] using congrFun h 0
  | succ i ih =>
    have hh := congrFun h i.succ
    rw [E_succ, ih, Pi.zero_apply, sub_zero] at hh
    exact hh

lemma ET_inj_zero (m : ℕ) (x : Ticks m → ℝ) (h : (E m)ᵀ *ᵥ x = 0) : x = 0 := by
  ext i
  induction i using Fin.reverseInduction with
  | last =>
    simpa only [ET_last, Pi.zero_apply] using congrFun h (Fin.last m)
  | cast i ih =>
    have hh := congrFun h i.castSucc
    rw [ET_cast, ih, Pi.zero_apply, sub_zero] at hh
    exact hh

noncomputable def ramp {m : ℕ} (i : Ticks m) : ℝ := (i.val : ℝ)+1

lemma E_ramp (m : ℕ) : E m *ᵥ ramp = (fun _ => 1) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [E_zero, ramp]
  | succ i => simp [E_succ, ramp]

lemma ET_const (m : ℕ) : (E m)ᵀ *ᵥ (fun _ => 1) = δ (Fin.last m) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [ET_last, δ_same]
  | cast i =>
    rw [ET_cast, sub_self, δ_other]
    intro h
    exact i.isLt.ne (congrArg Fin.val h)

noncomputable def blockA (n m : ℕ) : Matrix (Block n m) (Block n m) ℝ :=
  fromBlocks 0 (D n ⊗ₖ (1 : Matrix (Ticks m) (Ticks m) ℝ)) 0
    ((1 : Matrix (V n) (V n) ℝ) ⊗ₖ E m)

noncomputable def blockB (n m : ℕ) : Matrix (Block n m) (Block n m) ℝ :=
  fromBlocks (-((1 : Matrix (U n) (U n) ℝ) ⊗ₖ (E m)ᵀ)) 0
    ((D n)ᵀ ⊗ₖ (1 : Matrix (Ticks m) (Ticks m) ℝ)) 0

lemma kronecker_trans {ι κ ρ μ : Type*} (A : Matrix ι κ ℝ) (B : Matrix ρ μ ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by rfl

lemma block_cross (n m : ℕ) : (blockA n m)ᵀ * blockB n m = 0 := by
  unfold blockA blockB
  simp only [fromBlocks_transpose, transpose_zero, kronecker_trans, transpose_one,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    neg_zero]
  rw [Matrix.mul_neg, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, neg_add_cancel, fromBlocks_zero]

lemma block_orthog (n m : ℕ) (x y : Block n m → ℝ) :
    (blockA n m *ᵥ x) ⬝ᵥ (blockB n m *ᵥ y) = 0 := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec, block_cross,
    Matrix.zero_mulVec, dotProduct_zero]

lemma kron_right (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix (Ticks m) (Ticks m) ℝ) (x : ι × Ticks m → ℝ) (i : ι) (j : Ticks m) :
    (((1 : Matrix ι ι ℝ) ⊗ₖ C) *ᵥ x) (i,j) = (C *ᵥ fun k => x (i,k)) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, Finset.sum_ite_index]

lemma kron_left {ι κ : Type*} [Fintype κ] {m : ℕ}
    (C : Matrix ι κ ℝ) (x : κ × Ticks m → ℝ) (i : ι) (j : Ticks m) :
    ((C ⊗ₖ (1 : Matrix (Ticks m) (Ticks m) ℝ)) *ᵥ x) (i,j) =
      (C *ᵥ fun k => x (k,j)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul]

lemma blockA_left (n m : ℕ) (x : Block n m → ℝ) (i : U n) (j : Ticks m) :
    (blockA n m *ᵥ x) (Sum.inl (i,j)) = (D n *ᵥ fun k => x (Sum.inr (k,j))) i := by
  rw [blockA, fromBlocks_mulVec]
  simp [kron_left]

lemma blockA_right (n m : ℕ) (x : Block n m → ℝ) (i : V n) (j : Ticks m) :
    (blockA n m *ᵥ x) (Sum.inr (i,j)) = (E m *ᵥ fun k => x (Sum.inr (i,k))) j := by
  rw [blockA, fromBlocks_mulVec]
  simp [kron_right]

lemma blockB_left (n m : ℕ) (x : Block n m → ℝ) (i : U n) (j : Ticks m) :
    (blockB n m *ᵥ x) (Sum.inl (i,j)) = -((E m)ᵀ *ᵥ fun k => x (Sum.inl (i,k))) j := by
  rw [blockB, fromBlocks_mulVec]
  simp [kron_right, Matrix.neg_mulVec]

lemma blockB_right (n m : ℕ) (x : Block n m → ℝ) (i : V n) (j : Ticks m) :
    (blockB n m *ᵥ x) (Sum.inr (i,j)) = ((D n)ᵀ *ᵥ fun k => x (Sum.inl (k,j))) i := by
  rw [blockB, fromBlocks_mulVec]
  simp [kron_left]

lemma block_inj_zero (n m : ℕ) (x : Block n m → ℝ)
    (h : (blockA n m + blockB n m) *ᵥ x = 0) : x = 0 := by
  rw [add_mulVec] at h
  have hd := congrArg (fun z => (blockA n m *ᵥ x) ⬝ᵥ z) h
  rw [dotProduct_add, block_orthog, add_zero, dotProduct_zero] at hd
  have ha := dotProduct_self_eq_zero.mp hd
  have hb : blockB n m *ᵥ x = 0 := by simpa [ha] using h
  funext i
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · have hz : (E m)ᵀ *ᵥ (fun k => x (Sum.inl (i,k))) = 0 := by
      funext k
      simpa [blockB_left] using congrFun hb (Sum.inl (i,k))
    exact congrFun (ET_inj_zero m _ hz) j
  · have hz : E m *ᵥ (fun k => x (Sum.inr (i,k))) = 0 := by
      funext k
      simpa [blockA_right] using congrFun ha (Sum.inr (i,k))
    exact congrFun (E_inj_zero m _ hz) j

lemma local_decomposition (n m : ℕ) (x : Block n m → ℝ) :
    ∃ y, blockA n m *ᵥ y + blockB n m *ᵥ y = x := by
  let T := Matrix.toLin' (blockA n m + blockB n m)
  have hT : Function.Injective T := (LinearMap.ker_eq_bot).mp
    ((LinearMap.ker_eq_bot').mpr (block_inj_zero n m))
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hT x
  change (blockA n m + blockB n m) *ᵥ y = x at hy
  exact ⟨y, by rwa [add_mulVec] at hy⟩

lemma local_separation (n m : ℕ) (x : Block n m → ℝ)
    (hA : ∀ j, (∑ i, blockA n m i j*x i) = 0)
    (hB : ∀ j, (∑ i, blockB n m i j*x i) = 0) : x = 0 := by
  obtain ⟨y,hy⟩ := local_decomposition n m x
  have hTA : (blockA n m)ᵀ *ᵥ x = 0 := funext hA
  have hTB : (blockB n m)ᵀ *ᵥ x = 0 := funext hB
  have h : x ⬝ᵥ x = 0 := by
    conv_lhs => enter [2]; rw [← hy]
    rw [dotProduct_add, ← dotProduct_transpose_mulVec (blockA n m) y x,
      ← dotProduct_transpose_mulVec (blockB n m) y x,
      hTA, hTB, dotProduct_zero, add_zero]
  exact dotProduct_self_eq_zero.mp h

noncomputable def blockX (n m : ℕ) (x : V n → ℝ) (j : Block n m) : ℝ :=
  match j with
  | Sum.inl _ => 0
  | Sum.inr (i,k) => alpha n x*w n i*ramp k

noncomputable def blockY (n m : ℕ) (y : U n → ℝ) (j : Block n m) : ℝ :=
  match j with
  | Sum.inl (i,_) => y i
  | Sum.inr _ => 0

lemma blockX_image (n m : ℕ) (x : V n → ℝ) :
    blockA n m *ᵥ blockX n m x = Sum.elim (fun _ => 0) (fun (i,_) => alpha n x*w n i) := by
  funext j
  rcases j with ⟨i,k⟩ | ⟨i,k⟩
  · rw [blockA_left]
    have he (t : V n) : blockX n m x (Sum.inr (t,k)) = (alpha n x*ramp k) • w n t := by
      simp [blockX, smul_eq_mul]; ring
    simp_rw [he]
    change (D n *ᵥ ((alpha n x*ramp k) • w n)) i = 0
    rw [mulVec_smul, D_w, smul_zero, Pi.zero_apply]
  · rw [blockA_right]
    change (E m *ᵥ ((alpha n x*w n i) • ramp)) k = _
    rw [mulVec_smul, E_ramp]
    simp [Pi.smul_apply, smul_eq_mul]

lemma blockY_image (n m : ℕ) (x : V n → ℝ) (y : U n → ℝ)
    (hy : (D n)ᵀ *ᵥ y = fun i => x i-alpha n x*w n i) :
    blockB n m *ᵥ blockY n m y =
      Sum.elim (fun (i,j) => -y i*δ (Fin.last m) j) (fun (i,_) => x i-alpha n x*w n i) := by
  funext j
  rcases j with ⟨i,k⟩ | ⟨i,k⟩
  · rw [blockB_left]
    have he : (fun k => blockY n m y (Sum.inl (i,k))) =
        (y i • fun _ => (1:ℝ)) := by funext j; simp [blockY, Pi.smul_apply, smul_eq_mul]
    rw [he, mulVec_smul, ET_const]
    simp [Pi.smul_apply, smul_eq_mul]
  · rw [blockB_right]
    exact congrFun hy i

end Blocks

section Sparsity

open scoped Kronecker

lemma δ_nonneg {ι : Type*} [DecidableEq ι] (i j : ι) : 0 ≤ δ i j := by
  unfold δ; split <;> norm_num

lemma δ_abs {ι : Type*} [DecidableEq ι] (i j : ι) : |δ i j| = δ i j :=
  abs_of_nonneg (δ_nonneg _ _)

lemma δ_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : (∑ j, δ i j) = 1 := by
  simpa only [mul_one] using δ_sum i (fun _ => 1)

lemma δ_sub_bound {ι : Type*} [DecidableEq ι] (a b i : ι) :
    |δ a i-δ b i| ≤ δ a i+δ b i := by
  simpa only [← sub_eq_add_neg, abs_neg, δ_abs] using abs_add_le (δ a i) (-δ b i)

lemma δ_sub_sub_bound {ι : Type*} [DecidableEq ι] (a b c i : ι) :
    |δ a i-δ b i-δ c i| ≤ δ a i+δ b i+δ c i := by
  have h := abs_add_le (δ a i-δ b i) (-δ c i)
  rw [← sub_eq_add_neg, abs_neg, δ_abs] at h
  exact h.trans (add_le_add_left (δ_sub_bound _ _ _) _)

lemma δ_fiber_le_one {ι κ : Type*} [Fintype ι] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (x : κ) : (∑ i, δ (f i) x) ≤ 1 := by
  classical
  by_cases he : ∃ i, f i = x
  · obtain ⟨i,hi⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [δ, hi]
    · intro j hj hji
      apply δ_other
      intro h
      exact hji (hf (h.symm.trans hi.symm))
  · have hn (i : ι) : x ≠ f i := fun h => he ⟨i,h.symm⟩
    simp [δ, hn]

noncomputable def rowAbs {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (i : ι) : ℝ :=
  ∑ j, |M i j|

lemma D_rowAbs (n : ℕ) (i : U n) : rowAbs (D n) i ≤ 3 := by
  rcases i with i | (i | (_ | i))
  · change (∑ j, |δ (vX i.castSucc) j - δ (vX i.succ) j - δ (vY i) j|) ≤ 3
    exact (Finset.sum_le_sum fun _ _ => δ_sub_sub_bound _ _ _ _).trans
      (by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, δ_sum_one, δ_sum_one, δ_sum_one]; norm_num)
  · change (∑ j, |δ (vY i) j - δ (vX i.succ) j|) ≤ 3
    exact (Finset.sum_le_sum fun _ _ => δ_sub_bound _ _ _).trans
      (by rw [Finset.sum_add_distrib, δ_sum_one, δ_sum_one]; norm_num)
  · change (∑ j, |δ (vZ 0) j - δ (vX (Fin.last n)) j|) ≤ 3
    exact (Finset.sum_le_sum fun _ _ => δ_sub_bound _ _ _).trans
      (by rw [Finset.sum_add_distrib, δ_sum_one, δ_sum_one]; norm_num)
  · change (∑ j, |δ (vZ i.succ) j - δ (vZ i.castSucc) j|) ≤ 3
    exact (Finset.sum_le_sum fun _ _ => δ_sub_bound _ _ _).trans
      (by rw [Finset.sum_add_distrib, δ_sum_one, δ_sum_one]; norm_num)

lemma D_colAbs (n : ℕ) (j : V n) : rowAbs (D n)ᵀ j ≤ 9 := by
  simp only [rowAbs, transpose_apply, Fintype.sum_sum_type, Fintype.sum_option, D]
  have t₁ : (∑ i : Fin n, δ (vX i.castSucc) j) ≤ 1 :=
    δ_fiber_le_one (Sum.inl_injective.comp (Fin.castSucc_injective n)) j
  have t₂ : (∑ i : Fin n, δ (vX i.succ) j) ≤ 1 :=
    δ_fiber_le_one (Sum.inl_injective.comp (Fin.succ_injective n)) j
  have t₃ : (∑ i : Fin n, δ (vY i) j) ≤ 1 :=
    δ_fiber_le_one (Sum.inr_injective.comp Sum.inl_injective) j
  have t₄ : (∑ i : Fin (Width n), δ (vZ i.succ) j) ≤ 1 :=
    δ_fiber_le_one (Sum.inr_injective.comp (Sum.inr_injective.comp (Fin.succ_injective (Width n)))) j
  have t₅ : (∑ i : Fin (Width n), δ (vZ i.castSucc) j) ≤ 1 :=
    δ_fiber_le_one (Sum.inr_injective.comp (Sum.inr_injective.comp (Fin.castSucc_injective (Width n)))) j
  have b₁ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => δ_sub_sub_bound (vX i.castSucc) (vX i.succ) (vY i) j)
  have b₂ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => δ_sub_bound (vY i) (vX i.succ) j)
  have b₃ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (Width n))))
    (fun i _ => δ_sub_bound (vZ i.succ) (vZ i.castSucc) j)
  have b₄ : |δ (vZ (0 : Fin (Width n+1))) j - δ (vX (Fin.last n)) j| ≤ 2 := by
    apply (δ_sub_bound _ _ _).trans
    unfold δ
    split <;> split <;> norm_num
  simp only [Finset.sum_add_distrib] at b₁ b₂ b₃
  linarith

lemma E_rowAbs (m : ℕ) (i : Ticks m) : rowAbs (E m) i ≤ 2 := by
  cases i using Fin.cases with
  | zero => simp [rowAbs, E_row_zero, δ_abs, δ_sum_one]
  | succ i =>
    simp only [rowAbs, E_row_succ]
    exact (Finset.sum_le_sum fun j _ => δ_sub_bound _ _ j).trans
      (by rw [Finset.sum_add_distrib, δ_sum_one, δ_sum_one]; norm_num)

lemma E_colAbs (m : ℕ) (j : Ticks m) : rowAbs (E m)ᵀ j ≤ 2 := by
  cases j using Fin.lastCases with
  | last => simp [rowAbs, E_col_last, δ_abs, δ_sum_one]
  | cast j =>
    simp only [rowAbs, transpose_apply, E_col_cast]
    exact (Finset.sum_le_sum fun i _ => δ_sub_bound _ _ i).trans
      (by rw [Finset.sum_add_distrib, δ_sum_one, δ_sum_one]; norm_num)

lemma rowAbs_kron {ι κ ρ μ : Type*} [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℝ) (B : Matrix ρ μ ℝ) (i : ι) (j : ρ) :
    rowAbs (A ⊗ₖ B) (i,j) = rowAbs A i * rowAbs B j := by
  simp only [rowAbs, Fintype.sum_prod_type, kronecker_apply, abs_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma rowAbs_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    rowAbs (1 : Matrix ι ι ℝ) i = 1 := by
  have h (j : ι) : (1 : Matrix ι ι ℝ) i j = δ i j := by simp [Matrix.one_apply, δ, eq_comm]
  simp only [rowAbs, h, δ_abs, δ_sum_one]

lemma rowAbs_zero {ι κ : Type*} [Fintype κ] (i : ι) : rowAbs (0 : Matrix ι κ ℝ) i = 0 := by
  simp [rowAbs]

lemma rowAbs_neg {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (i : ι) :
    rowAbs (-A) i = rowAbs A i := by simp [rowAbs]

lemma rowAbs_blocks_left {ι κ ρ μ : Type*} [Fintype ρ] [Fintype μ]
    (A : Matrix ι ρ ℝ) (B : Matrix ι μ ℝ) (C : Matrix κ ρ ℝ) (D' : Matrix κ μ ℝ) (i : ι) :
    rowAbs (fromBlocks A B C D') (Sum.inl i) = rowAbs A i + rowAbs B i := by
  simp [rowAbs, Fintype.sum_sum_type]

lemma rowAbs_blocks_right {ι κ ρ μ : Type*} [Fintype ρ] [Fintype μ]
    (A : Matrix ι ρ ℝ) (B : Matrix ι μ ℝ) (C : Matrix κ ρ ℝ) (D' : Matrix κ μ ℝ) (i : κ) :
    rowAbs (fromBlocks A B C D') (Sum.inr i) = rowAbs C i + rowAbs D' i := by
  simp [rowAbs, Fintype.sum_sum_type]

lemma blockA_rowAbs (n m : ℕ) (i : Block n m) : rowAbs (blockA n m) i ≤ 3 := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · rw [blockA, rowAbs_blocks_left, rowAbs_zero, zero_add, rowAbs_kron, rowAbs_one, mul_one]
    exact D_rowAbs n i
  · rw [blockA, rowAbs_blocks_right, rowAbs_zero, zero_add, rowAbs_kron, rowAbs_one, one_mul]
    exact (E_rowAbs m j).trans (by norm_num)

lemma blockB_rowAbs (n m : ℕ) (i : Block n m) : rowAbs (blockB n m) i ≤ 9 := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · rw [blockB, rowAbs_blocks_left, rowAbs_zero, add_zero, rowAbs_neg, rowAbs_kron, rowAbs_one, one_mul]
    exact (E_colAbs m j).trans (by norm_num)
  · rw [blockB, rowAbs_blocks_right, rowAbs_zero, add_zero, rowAbs_kron, rowAbs_one, mul_one]
    exact D_colAbs n i

lemma blockA_colAbs (n m : ℕ) (i : Block n m) : rowAbs (blockA n m)ᵀ i ≤ 11 := by
  rw [blockA, fromBlocks_transpose, transpose_zero, transpose_zero, kronecker_trans,
    kronecker_trans, transpose_one, transpose_one]
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · rw [rowAbs_blocks_left, rowAbs_zero, rowAbs_zero]; norm_num
  · rw [rowAbs_blocks_right, rowAbs_kron, rowAbs_kron, rowAbs_one, rowAbs_one, mul_one, one_mul]
    have h := add_le_add (D_colAbs n i) (E_colAbs m j)
    linarith

lemma blockB_colAbs (n m : ℕ) (i : Block n m) : rowAbs (blockB n m)ᵀ i ≤ 5 := by
  rw [blockB, fromBlocks_transpose, transpose_zero, transpose_zero, transpose_neg, kronecker_trans,
    kronecker_trans, transpose_one, transpose_one, transpose_transpose, transpose_transpose]
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · rw [rowAbs_blocks_left, rowAbs_neg, rowAbs_kron, rowAbs_kron, rowAbs_one, rowAbs_one, one_mul, mul_one]
    have h := add_le_add (E_rowAbs m j) (D_rowAbs n i)
    linarith
  · rw [rowAbs_blocks_right, rowAbs_zero, rowAbs_zero]; norm_num

def Signed (x : ℝ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

lemma signed_zero : Signed 0 := Or.inr (Or.inl rfl)
lemma signed_neg {x : ℝ} (h : Signed x) : Signed (-x) := by
  rcases h with rfl | rfl | rfl <;> norm_num [Signed]

lemma signed_mul {x y : ℝ} (hx : Signed x) (hy : Signed y) : Signed (x*y) := by
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> norm_num [Signed]

lemma signed_δ_sub {ι : Type*} [DecidableEq ι] (a b c : ι) : Signed (δ a c - δ b c) := by
  unfold δ
  split <;> split <;> norm_num [Signed]

lemma D_signed (n : ℕ) (i : U n) (j : V n) : Signed (D n i j) := by
  rcases i with i | (i | (_ | i))
  · change Signed (δ (vX i.castSucc) j - δ (vX i.succ) j - δ (vY i) j)
    rcases j with j | (j | j)
    · simpa [δ] using signed_δ_sub (vX i.castSucc) (vX i.succ) (vX j)
    · by_cases h : j = i <;> simp [δ, Signed,h]
    · simp [δ, Signed]
  · exact signed_δ_sub _ _ _
  · exact signed_δ_sub _ _ _
  · exact signed_δ_sub _ _ _

lemma E_signed (m : ℕ) (i j : Ticks m) : Signed (E m i j) := by
  unfold E δ
  split <;> split <;> norm_num [Signed]

lemma entry_id_signed {ι : Type*} [DecidableEq ι] (i j : ι) :
    Signed ((1 : Matrix ι ι ℝ) i j) := by rw [Matrix.one_apply]; split <;> norm_num [Signed]

lemma blockA_signed (n m : ℕ) (i j : Block n m) : Signed (blockA n m i j) := by
  rcases i with ⟨i,k⟩ | ⟨i,k⟩ <;> rcases j with ⟨j,l⟩ | ⟨j,l⟩
  · exact signed_zero
  · exact signed_mul (D_signed _ _ _) (entry_id_signed _ _)
  · exact signed_zero
  · exact signed_mul (entry_id_signed _ _) (E_signed _ _ _)

lemma blockB_signed (n m : ℕ) (i j : Block n m) : Signed (blockB n m i j) := by
  rcases i with ⟨i,k⟩ | ⟨i,k⟩ <;> rcases j with ⟨j,l⟩ | ⟨j,l⟩
  · exact signed_neg (signed_mul (entry_id_signed _ _) (E_signed _ _ _))
  · exact signed_zero
  · exact signed_mul (D_signed _ _ _) (entry_id_signed _ _)
  · exact signed_zero

lemma signed_abs {x : ℝ} (h : Signed x) : |x| = if x = 0 then 0 else 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

end Sparsity

section Global

open OMA.S_mo_104683
open scoped Topology

abbrev BlockId := ℕ × ℕ
abbrev Index (s : BlockId) := Block s.1 s.2
abbrev SpaceCoord := (s : BlockId) × Index s
abbrev LpN (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p
abbrev Family := (s : BlockId) → Matrix (Index s) (Index s) ℝ

instance : Infinite SpaceCoord :=
  Infinite.of_injective (fun n : ℕ => ⟨(n,0),Sum.inr (vX 0,0)⟩)
    (fun n m h => congrArg (fun s : SpaceCoord => s.1.1) h)

noncomputable def coordEquiv : SpaceCoord ≃ ℕ :=
  Classical.choice (inferInstance : Nonempty (SpaceCoord ≃ ℕ))

noncomputable def idx (s : BlockId) : Index s ↪ ℕ where
  toFun j := coordEquiv ⟨s,j⟩
  inj' := fun i j h => by cases coordEquiv.injective h; rfl

lemma idx_apply (s : BlockId) (i : Index s) : idx s i = coordEquiv ⟨s,i⟩ := rfl

lemma idx_disjoint {s t : BlockId} (h : s ≠ t) (i : Index s) (j : Index t) :
    idx s i ≠ idx t j := by
  intro he
  exact h (congrArg Sigma.fst (coordEquiv.injective he))

lemma idx_cover (k : ℕ) : ∃ s : BlockId, ∃ i : Index s, idx s i = k := by
  obtain ⟨⟨s,i⟩,hi⟩ := coordEquiv.surjective k
  exact ⟨s,i,hi⟩

noncomputable def entry (M : Family) (x y : SpaceCoord) : ℝ :=
  if h : y.1 = x.1 then M x.1 (h ▸ y.2) x.2 else 0

noncomputable def global (M : Family) (j i : ℕ) : ℝ :=
  entry M (coordEquiv.symm j) (coordEquiv.symm i)

lemma global_same (M : Family) (s : BlockId) (i j : Index s) :
    global M (idx s j) (idx s i) = M s i j := by
  simp only [global, idx_apply, Equiv.symm_apply_apply]
  simp [entry]

lemma global_diff (M : Family) {s t : BlockId} (h : t ≠ s) (i : Index t) (j : Index s) :
    global M (idx s j) (idx t i) = 0 := by
  simp only [global, idx_apply, Equiv.symm_apply_apply]
  simp [entry,h]

noncomputable def liftBlock (p : ℝ≥0∞) (s : BlockId) : (Index s → ℝ) →ₗ[ℝ] LpN p where
  toFun f := ∑ i, lp.single p (idx s i) (f i)
  map_add' f g := by simp [Pi.add_apply, lp.single_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, lp.single_smul, Finset.smul_sum, RingHom.id_apply]

lemma liftBlock_def (p : ℝ≥0∞) (s : BlockId) (f : Index s → ℝ) :
    liftBlock p s f = ∑ i, lp.single p (idx s i) (f i) := rfl

lemma liftBlock_same (p : ℝ≥0∞) (s : BlockId) (f : Index s → ℝ) (i : Index s) :
    liftBlock p s f (idx s i) = f i := by
  rw [liftBlock_def]
  simp only [lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
    lp.single_apply_ne p _ _ (fun he => hj ((idx s).injective he).symm))]
  exact lp.single_apply_self p _ _

lemma liftBlock_diff (p : ℝ≥0∞) {s t : BlockId} (h : t ≠ s)
    (f : Index s → ℝ) (i : Index t) : liftBlock p s f (idx t i) = 0 := by
  rw [liftBlock_def]
  simp only [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => lp.single_apply_ne p _ _ (idx_disjoint h i j)

lemma liftColumn_global (p : ℝ≥0∞) (M : Family) (s : BlockId) (j : Index s) (k : ℕ) :
    liftBlock p s (fun i => M s i j) k = global M (idx s j) k := by
  obtain ⟨t,i,rfl⟩ := idx_cover k
  by_cases h : t=s
  · subst t
    rw [liftBlock_same, global_same]
  · rw [liftBlock_diff p h, global_diff M h]

lemma liftColumn_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Family) (s : BlockId) (j : Index s) :
    liftBlock p s (fun i => M s i j) ∈ spanClosure p (global M) := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨idx s j, liftColumn_global p M s j⟩

lemma liftMulVec_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Family) (s : BlockId) (v : Index s → ℝ) :
    liftBlock p s (M s *ᵥ v) ∈ spanClosure p (global M) := by
  have he : M s *ᵥ v = ∑ i, v i • (fun j => M s j i) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [he, map_sum]
  refine (spanClosure p (global M)).sum_mem fun i hi => ?_
  rw [map_smul]
  exact (spanClosure p (global M)).smul_mem _ (liftColumn_mem p M s i)

noncomputable def blockTest (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : BlockId)
    (f : Index s → ℝ) : LpN p →L[ℝ] ℝ :=
  ∑ i, f i • lp.evalCLM ℝ (fun _ : ℕ => ℝ) p (idx s i)

lemma blockTest_eval (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : BlockId) (f : Index s → ℝ) (g : LpN p) :
    blockTest p s f g = ∑ i, f i*g (idx s i) := by
  simp [blockTest, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    lp.evalCLM, lp.evalₗ_apply]

lemma blockTest_columns (p : ℝ≥0∞) [Fact (1 ≤ p)] (M N : Family)
    (h : ∀ s (i j : Index s), (∑ k, M s k i * N s k j) = 0)
    (s : BlockId) (i : Index s) {g : LpN p} (hg : g ∈ spanClosure p (global N)) :
    blockTest p s (fun j => M s j i) g = 0 := by
  let T := blockTest p s (fun j => M s j i)
  have hspan : Submodule.span ℝ
      {f : LpN p | ∃ j, ∀ k, f k = global N j k} ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro f ⟨l,hl⟩
    obtain ⟨t,j,rfl⟩ := idx_cover l
    change blockTest p s (fun k => M s k i) f = 0
    rw [blockTest_eval]
    simp_rw [hl]
    by_cases hst : s=t
    · subst t
      simp_rw [global_same]
      exact h s i j
    · simp_rw [global_diff N hst]
      simp
  have hclosed := ContinuousLinearMap.isClosed_ker T
  have hcl := Submodule.topologicalClosure_mono hspan
  have he : T.ker.topologicalClosure = T.ker := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, hclosed.closure_eq]
  rw [he] at hcl
  exact hcl hg

noncomputable def famA : Family := fun s => blockA s.1 s.2
noncomputable def famB : Family := fun s => blockB s.1 s.2

noncomputable def trialA : ℕ → ℕ → ℝ := global famA
noncomputable def trialB : ℕ → ℕ → ℝ := global famB

lemma family_orthog (s : BlockId) (i j : Index s) :
    (∑ k, famA s k i*famB s k j) = 0 := by
  exact congrFun (congrFun (block_cross s.1 s.2) i) j

lemma family_orthog_symm (s : BlockId) (i j : Index s) :
    (∑ k, famB s k i*famA s k j) = 0 := by
  simpa only [mul_comm] using family_orthog s j i

lemma global_separation (p : ℝ≥0∞) (f : LpN p)
    (hA : ∀ s i, (∑ k, famA s k i*f (idx s k)) = 0)
    (hB : ∀ s i, (∑ k, famB s k i*f (idx s k)) = 0) : f = 0 := by
  apply lp.ext
  funext k
  obtain ⟨s,i,rfl⟩ := idx_cover k
  exact congrFun (local_separation s.1 s.2 (fun i => f (idx s i)) (hA s) (hB s)) i

lemma global_disjoint (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Disjoint (spanClosure p trialA) (spanClosure p trialB) := by
  rw [disjoint_iff_inf_le]
  intro f hf
  rw [Submodule.mem_bot]
  have h1 := blockTest_columns p famA famB family_orthog
  have h2 := blockTest_columns p famB famA family_orthog_symm
  apply global_separation p f
  · intro s i
    exact (blockTest_eval p s _ f).symm.trans (h1 s i hf.2)
  · intro s i
    exact (blockTest_eval p s _ f).symm.trans (h2 s i hf.1)

lemma inner_liftColumn (s : BlockId) (v : Index s → ℝ) (f : LpN 2) :
    ⟪liftBlock 2 s v, f⟫_ℝ = ∑ i, v i*f (idx s i) := by
  rw [liftBlock_def, sum_inner]
  simp [lp.inner_single_left, RCLike.inner_apply', mul_comm]

lemma global_hilbert : spanClosure 2 trialA = (spanClosure 2 trialB)ᗮ := by
  let A := spanClosure 2 trialA
  let B := spanClosure 2 trialB
  change A = Bᗮ
  have hAB : A ≤ Bᗮ := by
    intro f hf
    change f ∈ (Submodule.span ℝ
      {g : LpN 2 | ∃ i, ∀ n, g n = trialB i n}).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    apply Submodule.span_induction
    · intro g hg
      obtain ⟨j,hj⟩ := hg
      obtain ⟨s,i,rfl⟩ := idx_cover j
      have he : g = liftBlock 2 s (fun k => famB s k i) := by
        apply lp.ext
        funext k
        exact (hj k).trans (liftColumn_global 2 famB s i k).symm
      rw [he, inner_liftColumn]
      exact (blockTest_eval 2 s _ f).symm.trans
        (blockTest_columns 2 famB famA family_orthog_symm s i hf)
    · simp
    · intro u v hu hv h₁ h₂
      rw [inner_add_left, h₁, h₂, add_zero]
    · intro c u hu h₁
      simp [inner_smul_left, h₁]
  have hSep : Aᗮ ⊓ Bᗮ = ⊥ := by
    apply bot_unique
    intro f hf
    rw [Submodule.mem_bot]
    apply global_separation 2 f
    · intro s i
      rw [← inner_liftColumn]
      exact hf.1 _ (liftColumn_mem 2 famA s i)
    · intro s i
      rw [← inner_liftColumn]
      exact hf.2 _ (liftColumn_mem 2 famB s i)
  have hAc : IsClosed (A : Set (LpN 2)) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace A := hAc.completeSpace_coe
  refine le_antisymm hAB ?_
  intro f hf
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp
    (show f ∈ A ⊔ Aᗮ by rw [A.isCompl_orthogonal.sup_eq_top]; trivial)
  have hmem : v ∈ Aᗮ ⊓ Bᗮ := by
    refine ⟨hv,?_⟩
    have h : v = f-u := eq_sub_of_add_eq' he
    exact h ▸ (Bᗮ.sub_mem hf (hAB hu))
  rw [hSep, Submodule.mem_bot] at hmem
  rw [hmem, add_zero] at he
  exact he ▸ hu

end Global

section Estimates

open OMA.S_mo_104683

noncomputable def energy {ι : Type*} [Fintype ι] (r : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, |x i|^r

lemma energy_nonneg {ι : Type*} [Fintype ι] (r : ℝ) (x : ι → ℝ) :
    0 ≤ energy r x := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

lemma liftBlock_energy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (s : BlockId) (v : Index s → ℝ) :
    ‖liftBlock p s v‖ ^ p.toReal = energy p.toReal v := by
  apply (lp.hasSum_norm hp (liftBlock p s v)).unique
  let I := (Finset.univ : Finset (Index s)).map (idx s)
  have hh : ∀ k ∉ I, ‖liftBlock p s v k‖ ^ p.toReal = 0 := by
    intro k hk
    obtain ⟨t,i,rfl⟩ := idx_cover k
    have hst : t ≠ s := by
      rintro rfl
      exact hk (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [liftBlock_diff p hst, norm_zero, Real.zero_rpow hp.ne']
  have h : HasSum (fun k : ℕ => ‖liftBlock p s v k‖ ^ p.toReal)
      (∑ k ∈ I, ‖liftBlock p s v k‖ ^ p.toReal) := hasSum_sum_of_ne_finset_zero hh
  simpa only [I, Finset.sum_map, liftBlock_same, Real.norm_eq_abs, energy] using h

noncomputable def fromStart (n : ℕ) : V n → ℝ := δ (vX 0)
def fromClones (n : ℕ) : V n → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

lemma energy_start (r : ℝ) (hr : 0 < r) (n : ℕ) : energy r (fromStart n) = 1 := by
  classical
  unfold energy fromStart
  simp [δ, abs_ite, ite_pow, Real.one_rpow, Real.zero_rpow hr.ne']

lemma energy_clones (r : ℝ) (hr : 0 < r) (n : ℕ) :
    energy r (fromClones n) = (Width n + 1 : ℕ) := by
  simp [energy, fromClones, Fintype.sum_sum_type, Real.zero_rpow hr.ne', Real.one_rpow,
    nsmul_eq_mul]

lemma alpha_start (n : ℕ) : alpha n (fromStart n) = 1 / wSquare n := by
  rw [alpha, fromStart, δ_sum, w_start]

lemma alpha_clones (n : ℕ) :
    alpha n (fromClones n) = (((Width n+1 : ℕ) : ℝ)*(1/2:ℝ)^n)/wSquare n := by
  rw [alpha]
  simp [fromClones, Fintype.sum_sum_type, w_clone, nsmul_eq_mul]

lemma energy_lower_clones (r : ℝ) (hr : 0 < r) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ((Width n+1 : ℕ) : ℝ) * (c*(1/2:ℝ)^n)^r ≤ energy r (fun i => c*w n i) := by
  unfold energy
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h₁ : 0 ≤ ∑ i : Fin (n+1), |c*w n (vX i)|^r :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have h₂ : 0 ≤ ∑ i : Fin n, |c*w n (vY i)|^r :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  simp only [w_clone, abs_of_nonneg (by positivity : 0 ≤ c*(1/2:ℝ)^n), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

lemma energy_lower_start (r : ℝ) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    c^r ≤ energy r (fun i => c*w n i) := by
  have hh : |c*w n (vX 0)|^r ≤ energy r (fun i => c*w n i) :=
    Finset.single_le_sum (f := fun i : V n => |c*w n i|^r)
      (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ _)
  rwa [w_start, mul_one, abs_of_nonneg hc] at hh

/-- The rank-one projection onto the halving-chain vector has no uniform ℓ^p bound. -/
lemma no_uniform_energy (r : ℝ) (hr : 0 < r) (hr₂ : r ≠ 2) (C : ℝ) (hC : 0 ≤ C) :
    ∃ n x, 1 ≤ energy r x ∧ 2*C^r*energy r x < energy r (fun i => alpha n x*w n i) := by
  have hCr : 0 ≤ C^r := Real.rpow_nonneg hC _
  have hh : 0 < (1/6:ℝ)^r := Real.rpow_pos_of_pos (by norm_num) _
  rcases lt_or_gt_of_ne hr₂ with hrlt | hrgt
  · have hb : 1 < (4:ℝ)*(1/2:ℝ)^r := by
      have hp := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
        (by norm_num : (1/2:ℝ) < 1) hrlt
      rw [Real.rpow_two] at hp
      nlinarith
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*C^r/((1/6:ℝ)^r)) hb
    refine ⟨n,fromStart n,by rw [energy_start r hr],?_⟩
    have hc : (1/6:ℝ) ≤ alpha n (fromStart n) := by
      rw [alpha_start n]
      exact one_div_le_one_div_of_le (wSquare_pos n) (wSquare_le n)
    have hz : 0 ≤ alpha n (fromStart n) := (by norm_num : (0:ℝ) ≤ 1/6).trans hc
    have hcount : (4:ℝ)^n ≤ ((Width n+1 : ℕ) : ℝ) := by simp [Width]
    have hpow : ((1/6:ℝ)*(1/2:ℝ)^n)^r ≤ (alpha n (fromStart n)*(1/2:ℝ)^n)^r :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hc (by positivity)) hr.le
    have hform : (4:ℝ)^n * ((1/6:ℝ)*(1/2:ℝ)^n)^r =
        ((1/6:ℝ)^r)*((4:ℝ)*(1/2:ℝ)^r)^n := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (n:ℝ) r, Real.rpow_mul_natCast (by norm_num), mul_pow]
      ring
    rw [energy_start r hr, mul_one]
    apply lt_of_lt_of_le ((div_lt_iff₀ hh).mp hn |>.trans_eq (mul_comm _ _))
    rw [← hform]
    exact (mul_le_mul hcount hpow (by positivity) (by positivity)).trans
      (energy_lower_clones r hr n _ hz)
  · have hb : 1 < (2:ℝ)^r/4 := by
      have hp := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hrgt
      rw [Real.rpow_two] at hp
      linarith
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*C^r/((1/6:ℝ)^r)) hb
    refine ⟨n,fromClones n,by rw [energy_clones r hr]; push_cast; apply le_add_of_nonneg_left; positivity,?_⟩
    have hcount : (4:ℝ)^n ≤ ((Width n+1 : ℕ) : ℝ) := by simp [Width]
    have hk : (4:ℝ)^n*(1/2:ℝ)^n = 2^n := by rw [← mul_pow]; norm_num
    have hc : (1/6:ℝ)*2^n ≤ alpha n (fromClones n) := by
      rw [alpha_clones n, le_div_iff₀ (wSquare_pos n)]
      calc
        _ ≤ ((1/6:ℝ)*2^n)*6 := mul_le_mul_of_nonneg_left (wSquare_le n) (by positivity)
        _ = (4:ℝ)^n*(1/2:ℝ)^n := by rw [hk]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
    have hz : 0 ≤ alpha n (fromClones n) := (by positivity : 0 ≤ (1/6:ℝ)*2^n).trans hc
    have hE := energy_lower_start r n _ hz
    have hbound : ((1/6:ℝ)*2^n)^r ≤ (alpha n (fromClones n))^r :=
      Real.rpow_le_rpow (by positivity) hc hr.le
    have hpow : (4:ℝ)^n * ((2:ℝ)^r/4)^n = (2^n:ℝ)^r := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
        mul_comm r, Real.rpow_natCast_mul (by norm_num)]
    have hv : ((Width n+1 : ℕ) : ℝ) ≤ 2*(4:ℝ)^n := by
      have hg : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
      push_cast [Width]
      linarith
    have hstrict : 4*C^r*(4:ℝ)^n < ((1/6:ℝ)*2^n)^r := by
      have hh' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hh).mp hn) (by positivity : (0:ℝ) < 4^n)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← hpow]
      nlinarith
    rw [energy_clones r hr]
    exact ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)).trans_lt
      ((hstrict.trans_le hbound).trans_le hE)

lemma energy_block_repeated {n m : ℕ} (r : ℝ) (hr : 0 < r) (f : V n → ℝ) :
    energy r (Sum.elim (fun _ => 0) (fun (i,_) => f i) : Block n m → ℝ) =
      (m+1 : ℝ)*energy r f := by
  unfold energy
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, abs_zero, Real.zero_rpow hr.ne', Finset.sum_const_zero,
    zero_add]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]

set_option maxHeartbeats 1000000 in
lemma energy_block_sum {n m : ℕ} (r : ℝ) (hr : 0 < r) (x : V n → ℝ) (y : U n → ℝ) :
    energy r (Sum.elim (fun (i,j) => -y i*δ (Fin.last m) j) (fun (i,_) => x i) :
      Block n m → ℝ) = (m+1 : ℝ)*energy r x + energy r y := by
  unfold energy
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h (i : U n) : (∑ j : Ticks m, |-y i*δ (Fin.last m) j|^r) = |y i|^r := by
    rw [Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _) (fun j _ hj => by
      rw [δ_other hj, mul_zero, abs_zero, Real.zero_rpow hr.ne'])]
    rw [δ_same, mul_one, abs_neg]
  simp only [Sum.elim_inl, Sum.elim_inr, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.mul_sum]
  exact add_comm _ _

lemma norm_bound_from_sup {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hsup : spanClosure p trialA ⊔ spanClosure p trialB = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : LpN p, a ∈ spanClosure p trialA → b ∈ spanClosure p trialB →
      ‖a‖ ≤ C*‖a+b‖ := by
  let A := spanClosure p trialA
  let B := spanClosure p trialB
  have hAc : IsClosed (A : Set (LpN p)) := Submodule.isClosed_topologicalClosure _
  have hBc : IsClosed (B : Set (LpN p)) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace A := hAc.completeSpace_coe
  letI : CompleteSpace B := hBc.completeSpace_coe
  let T : A × B →L[ℝ] LpN p := A.subtypeL.coprod B.subtypeL
  have hker : T.ker = ⊥ := by
    change (A.subtypeL.coprod B.subtypeL).ker = _
    rw [ContinuousLinearMap.ker_coprod_of_disjoint_range]
    · simp
    · simpa using global_disjoint p
  have hrange : T.range = ⊤ := by
    change (A.subtype.coprod B.subtype).range = ⊤
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
    exact hsup
  let H := ContinuousLinearEquiv.ofBijective T hker hrange
  let P := H.symm.toContinuousLinearMap
  refine ⟨‖P‖,P.opNorm_nonneg,?_⟩
  intro a b ha hb
  let z : A × B := (⟨a,ha⟩,⟨b,hb⟩)
  have hz : P (a+b) = z := ContinuousLinearEquiv.ofBijective_symm_apply_apply T hker hrange z
  calc
    ‖a‖ ≤ ‖z‖ := le_max_left _ _
    _ = ‖P (a+b)‖ := by rw [hz]
    _ ≤ _ := P.le_opNorm _

lemma not_sup_finite {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hp₂ : p ≠ 2) :
    spanClosure p trialA ⊔ spanClosure p trialB ≠ ⊤ := by
  intro hs
  obtain ⟨C,hC,hbound⟩ := norm_bound_from_sup hs
  let r := p.toReal
  have hr : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hpt
  have hr₂ : r ≠ 2 := by
    intro h
    apply hp₂
    change p.toReal = 2 at h
    rw [← ENNReal.ofReal_toReal hpt, h]
    norm_num
  obtain ⟨n,x,hx,hbad⟩ := no_uniform_energy r hr hr₂ C hC
  obtain ⟨y,hy⟩ := D_adjoint_range n x
  obtain ⟨m,hm⟩ := exists_nat_ge (energy r y)
  let s : BlockId := (n,m)
  let fa : Index s → ℝ := blockA n m *ᵥ blockX n m x
  let fb : Index s → ℝ := blockB n m *ᵥ blockY n m y
  let a := liftBlock p s fa
  let b := liftBlock p s fb
  have ha : a ∈ spanClosure p trialA := liftMulVec_mem p famA s (blockX n m x)
  have hb : b ∈ spanClosure p trialB := liftMulVec_mem p famB s (blockY n m y)
  have h := Real.rpow_le_rpow (norm_nonneg a) (hbound a b ha hb) hr.le
  rw [Real.mul_rpow hC (norm_nonneg _)] at h
  have h₁ : ‖a‖^r = (m+1:ℝ)*energy r (fun i => alpha n x*w n i) := by
    change ‖liftBlock p s fa‖^r = _
    rw [liftBlock_energy hr, show p.toReal = r by rfl]
    dsimp [fa]
    rw [blockX_image]
    exact energy_block_repeated (n:=n) (m:=m) r hr (fun i => alpha n x*w n i)
  have h₂ : ‖a+b‖^r = (m+1:ℝ)*energy r x + energy r y := by
    change ‖liftBlock p s fa+liftBlock p s fb‖^r = _
    rw [← map_add, liftBlock_energy hr, show p.toReal = r by rfl]
    dsimp [fa, fb]
    rw [blockX_image, blockY_image _ _ _ _ hy]
    have he : (Sum.elim (fun _ : U n × Ticks m => (0:ℝ))
          (fun (i,_) => alpha n x*w n i) +
        Sum.elim (fun (i,j) => -y i*δ (Fin.last m) j) (fun (i,_) => x i-alpha n x*w n i)) =
        (Sum.elim (fun (i,j) => -y i*δ (Fin.last m) j) (fun (i,_) => x i) :
          Index s → ℝ) := by
      funext j
      rcases j with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [Pi.add_apply]
    rw [he]
    exact energy_block_sum (n:=n) (m:=m) r hr x y
  change ‖a‖^r ≤ C^r*‖a+b‖^r at h
  rw [h₁,h₂] at h
  have hm' : energy r y ≤ (m+1:ℝ)*energy r x := by
    calc
      _ ≤ (m:ℝ) := hm
      _ ≤ (m+1:ℝ)*1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have hc : 0 ≤ C^r := Real.rpow_nonneg hC _
  have hineq := mul_le_mul_of_nonneg_left
    (add_le_add_left hm' ((m+1:ℝ)*energy r x)) hc
  have hlt := mul_lt_mul_of_pos_left hbad (by positivity : (0:ℝ) < (m:ℝ)+1)
  nlinarith only [h,hineq,hlt]

end Estimates

section Generators

open OMA.S_mo_104683

noncomputable def nonzeroEntries {ι : Type*} [Fintype ι] (f : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => f i ≠ 0)

lemma card_nonzeroEntries {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, Signed (f i)) :
    ((nonzeroEntries f).card : ℝ) = ∑ i, |f i| := by
  classical
  have h (i : ι) : |f i| = if f i ≠ 0 then 1 else 0 := by
    rcases hf i with h | h | h <;> rw [h] <;> norm_num
  simp_rw [h]
  exact Finset.natCast_card_filter (fun i => f i ≠ 0) Finset.univ

lemma global_column_signed (M : Family) (hM : ∀ s i j, Signed (M s i j))
    (hc : ∀ s j, rowAbs (M s)ᵀ j < 20) (k : ℕ) :
    ∃ S T : Finset ℕ, (S.card : ℝ) < 20 ∧ (T.card : ℝ) < 20 ∧
      global M k = fun i => (S : Set ℕ).indicator (fun _ => (1 : ℝ)) i
        - (T : Set ℕ).indicator (fun _ => (1 : ℝ)) i := by
  classical
  obtain ⟨s,j,rfl⟩ := idx_cover k
  let S₀ := Finset.univ.filter (fun i => M s i j = 1)
  let T₀ := Finset.univ.filter (fun i => M s i j = -1)
  have hcard : ((nonzeroEntries (fun i => M s i j)).card : ℝ) < 20 := by
    rw [card_nonzeroEntries _ (fun i => hM s i j)]
    exact hc s j
  have hsub (c : ℝ) (hc : c ≠ 0) : Finset.univ.filter (fun i => M s i j = c) ⊆
      nonzeroEntries (fun i => M s i j) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz => hc (h.symm.trans hz)⟩
  refine ⟨S₀.map (idx s), T₀.map (idx s), ?_, ?_, ?_⟩
  · rw [Finset.card_map]
    exact (Nat.cast_le.mpr (Finset.card_le_card (hsub 1 one_ne_zero))).trans_lt hcard
  · rw [Finset.card_map]
    exact (Nat.cast_le.mpr (Finset.card_le_card (hsub (-1) (by norm_num)))).trans_lt hcard
  · funext k
    obtain ⟨t,i,rfl⟩ := idx_cover k
    have hmem (P : Finset (Index s)) : idx t i ∈ P.map (idx s) ↔ ∃ j ∈ P, idx s j = idx t i :=
      Finset.mem_map
    by_cases hst : t=s
    · subst t
      have hmem' (P : Finset (Index s)) : idx s i ∈ P.map (idx s) ↔ i ∈ P :=
        Finset.mem_map' (idx s)
      rw [global_same]
      simp only [Set.indicator, Finset.mem_coe, hmem', S₀, T₀, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases hM s i j with h | h | h <;> rw [h] <;> norm_num
    · have hno (P : Finset (Index s)) : idx t i ∉ P.map (idx s) := by
        rw [hmem]
        rintro ⟨j,_,he⟩
        exact idx_disjoint hst i j he.symm
      simp only [global_diff M hst, Set.indicator, Finset.mem_coe, if_neg (hno _), sub_zero]

lemma trials_column_signed :
    ∀ v ∈ ({trialA,trialB} : Set (ℕ → ℕ → ℝ)), ∀ i, ∃ S T : Finset ℕ,
      (S.card : ℝ) < 20 ∧ (T.card : ℝ) < 20 ∧
      v i = fun n => (S : Set ℕ).indicator (fun _ => (1 : ℝ)) n
                    - (T : Set ℕ).indicator (fun _ => (1 : ℝ)) n := by
  intro v hv i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact global_column_signed famA (fun s => blockA_signed s.1 s.2)
      (fun s j => (blockA_colAbs s.1 s.2 j).trans_lt (by norm_num)) i
  · exact global_column_signed famB (fun s => blockB_signed s.1 s.2)
      (fun s j => (blockB_colAbs s.1 s.2 j).trans_lt (by norm_num)) i

lemma trials_row_sparse (k : ℕ) :
    {i | trialA i k ≠ 0 ∨ trialB i k ≠ 0}.Finite ∧
      (({i | trialA i k ≠ 0 ∨ trialB i k ≠ 0} : Set ℕ).ncard : ℝ) < 20 := by
  classical
  obtain ⟨s,i,rfl⟩ := idx_cover k
  let A := nonzeroEntries (famA s i)
  let B := nonzeroEntries (famB s i)
  have he : {j | trialA j (idx s i) ≠ 0 ∨ trialB j (idx s i) ≠ 0} =
      (((A ∪ B).map (idx s) : Finset ℕ) : Set ℕ) := by
    ext k
    obtain ⟨t,j,rfl⟩ := idx_cover k
    by_cases hst : s=t
    · subst t
      simp only [Set.mem_setOf_eq, Finset.mem_coe, trialA, trialB, global_same,
        Finset.mem_map' (idx s), Finset.mem_union, A, B, nonzeroEntries, Finset.mem_filter,
        Finset.mem_univ, true_and]
    · have hno : idx t j ∉ (A ∪ B).map (idx s) := by
        rintro h
        obtain ⟨j',_,hj'⟩ := Finset.mem_map.mp h
        exact idx_disjoint hst j' j hj'
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, trialA, trialB, global_diff famA hst,
        global_diff famB hst, ne_self_iff_false, or_self, hno]
  rw [he, Set.ncard_coe_finset, Finset.card_map]
  refine ⟨Finset.finite_toSet _,?_⟩
  have ha : (A.card : ℝ) ≤ 3 := by
    change ((nonzeroEntries (famA s i)).card : ℝ) ≤ 3
    rw [card_nonzeroEntries (famA s i) (fun j => blockA_signed s.1 s.2 i j)]
    exact blockA_rowAbs s.1 s.2 i
  have hb : (B.card : ℝ) ≤ 9 := by
    change ((nonzeroEntries (famB s i)).card : ℝ) ≤ 9
    rw [card_nonzeroEntries (famB s i) (fun j => blockB_signed s.1 s.2 i j)]
    exact blockB_rowAbs s.1 s.2 i
  have hc : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ)+(B.card : ℝ) := by
    exact_mod_cast Finset.card_union_le A B
  linarith

end Generators

section Infinity

open OMA.S_mo_104683

def finiteSupport : Submodule ℝ (LpN ∞) where
  carrier := {f | (Function.support (f : ℕ → ℝ)).Finite}
  zero_mem' := by simp [Function.support]
  add_mem' := by
    intro f g hf hg
    apply (hf.union hg).subset
    intro i hi
    simp only [Set.mem_union, Function.mem_support, lp.coeFn_add, Pi.add_apply] at *
    contrapose! hi
    rw [hi.1,hi.2,add_zero]
  smul_mem' := by
    intro c f hf
    apply hf.subset
    intro i hi
    simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply] at *
    contrapose! hi
    rw [hi, smul_zero]

lemma spanClosure_finiteSupport (M : Family) :
    spanClosure ∞ (global M) ≤ finiteSupport.topologicalClosure := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro f ⟨l,hl⟩
  obtain ⟨s,j,rfl⟩ := idx_cover l
  change (Function.support (f : ℕ → ℝ)).Finite
  apply (Finset.finite_toSet ((Finset.univ : Finset (Index s)).map (idx s))).subset
  intro k hk
  obtain ⟨t,i,rfl⟩ := idx_cover k
  have hst : t=s := by
    by_contra hst
    exact hk ((hl _).trans (global_diff M hst i j))
  subst t
  exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma not_sup_infty :
    spanClosure ∞ trialA ⊔ spanClosure ∞ trialB ≠ ⊤ := by
  intro hh
  have hcl := sup_le (spanClosure_finiteSupport famA) (spanClosure_finiteSupport famB)
  change spanClosure ∞ trialA ⊔ spanClosure ∞ trialB ≤ _ at hcl
  rw [hh] at hcl
  have h1 : (1 : LpN ∞) ∈ finiteSupport.topologicalClosure := hcl Submodule.mem_top
  have h1' : (1 : LpN ∞) ∈ closure (finiteSupport : Set (LpN ∞)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact h1
  obtain ⟨f,hf,hd⟩ := Metric.mem_closure_iff.mp h1' 1 zero_lt_one
  have hfin : (Function.support (f : ℕ → ℝ)).Finite := hf
  obtain ⟨i,hi⟩ := hfin.exists_notMem
  have hz : f i = 0 := by simpa only [Function.mem_support, not_not] using hi
  have h := lp.norm_apply_le_norm (by norm_num : (∞ : ℝ≥0∞) ≠ 0) ((1 : LpN ∞) - f) i
  simp only [lp.coeFn_sub, lp.infty_coeFn_one, Pi.sub_apply, Pi.one_apply, hz, sub_zero,
    norm_one] at h
  rw [dist_eq_norm] at hd
  exact (not_lt_of_ge h) hd

end Infinity

lemma negate_main : ¬ (type_of% @OMA.S_mo_104683.main) := by
  intro h
  obtain ⟨p,hp,h₂,hp'⟩ := h 20 (by norm_num)
  letI : Fact (1 ≤ p) := hp
  have hs := hp' trialA trialB trials_column_signed trials_row_sparse global_hilbert
  by_cases ht : p = ∞
  · subst p
    exact not_sup_infty hs
  · exact not_sup_finite ht h₂ hs

end OMA.X_mo_104683

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104683.main) := by
  exact OMA.X_mo_104683.negate_main
