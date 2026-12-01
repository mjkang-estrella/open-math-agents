import OMAStatements.S_mo_477021

namespace OMA.X_mo_477021

theorem box {n M : ℕ} (hM : 0 < M) (y : Fin n → ℝ) (a b : ℕ) (hab : a < b)
    (heq : ∀ k, ⌊(M : ℝ) * Int.fract ((a : ℝ) * y k)⌋₊ = ⌊(M : ℝ) * Int.fract ((b : ℝ) * y k)⌋₊) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ k, ∃ m : ℤ, |(q : ℝ) * y k - m| ≤ 1 / M := by
  refine ⟨b - a, by omega, fun k => ⟨⌊(b : ℝ) * y k⌋ - ⌊(a : ℝ) * y k⌋, ?_⟩⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set u := Int.fract ((a : ℝ) * y k) with hu
  set v := Int.fract ((b : ℝ) * y k) with hv
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hv0 : 0 ≤ v := Int.fract_nonneg _
  have h1 := heq k
  have hu1 := Nat.floor_le (mul_nonneg hMr.le hu0)
  have hu2 := Nat.lt_floor_add_one ((M : ℝ) * u)
  have hv1 := Nat.floor_le (mul_nonneg hMr.le hv0)
  have hv2 := Nat.lt_floor_add_one ((M : ℝ) * v)
  rw [h1] at hu1 hu2
  have hd : |(M : ℝ) * (v - u)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by
    rw [Nat.cast_sub hab.le]
  have key : ((b - a : ℕ) : ℝ) * y k - ((⌊(b : ℝ) * y k⌋ - ⌊(a : ℝ) * y k⌋ : ℤ) : ℝ) = v - u := by
    rw [hcast, hu, hv, Int.fract, Int.fract]
    push_cast
    ring
  rw [key, le_div_iff₀ hMr]
  rw [abs_mul, abs_of_pos hMr] at hd
  linarith

theorem pigeon (n M : ℕ) (hM : 0 < M) (y : Fin n → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ k, ∃ m : ℤ, |(q : ℝ) * y k - m| ≤ 1 / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let f : Fin (M ^ n + 1) → (Fin n → Fin M) := fun i k =>
    ⟨⌊(M : ℝ) * Int.fract (((i : ℕ) : ℝ) * y k)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hMr.le (Int.fract_nonneg _))]
      have := Int.fract_lt_one (((i : ℕ) : ℝ) * y k)
      nlinarith⟩
  have hc : Fintype.card (Fin n → Fin M) < Fintype.card (Fin (M ^ n + 1)) := by
    simp
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have heq : ∀ k, ⌊(M : ℝ) * Int.fract (((i : ℕ) : ℝ) * y k)⌋₊ =
      ⌊(M : ℝ) * Int.fract (((j : ℕ) : ℝ) * y k)⌋₊ := by
    intro k
    have := congrArg (fun g => ((g k : Fin M) : ℕ)) hfij
    exact this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact box hM y i j h heq
  · exact box hM y j i h (fun k => (heq k).symm)

theorem far (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (j : ℤ) : min x (1 - x) ≤ |x - j| := by
  rcases le_or_gt j 0 with hj | hj
  · have : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    rw [abs_of_pos (by linarith)]
    have := min_le_left x (1 - x)
    linarith
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_of_neg (by linarith)]
    have := min_le_right x (1 - x)
    linarith

end OMA.X_mo_477021

open OMA.X_mo_477021 in
theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  intro n x hx
  let d : Fin n → ℝ := fun k => min (x k) (1 - x k)
  let M : ℕ := 1 + ∑ k, ⌈2 / d k⌉₊
  have hM : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMd : ∀ k, 0 < x k → x k < 1 → 2 / (M : ℝ) ≤ d k := by
    intro k h0 h1
    have hdpos : 0 < d k := lt_min h0 (by linarith)
    have hle : ⌈2 / d k⌉₊ ≤ M := by
      have := Finset.single_le_sum (f := fun k => ⌈2 / d k⌉₊) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
      omega
    have h2 : 2 / d k ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
    rw [div_le_iff₀ hMr]
    rw [div_le_iff₀ hdpos] at h2
    linarith
  refine ⟨1 / M, by positivity, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hq, hm⟩ := pigeon n M hM (fun k => (N : ℝ) * x k)
  refine ⟨q * N + 1, ⟨by omega, ?_⟩, by nlinarith⟩
  intro k l hl
  rw [Finset.mem_Icc] at hl
  have hL : (0 : ℝ) < ((q * N + 1 : ℕ) : ℝ) := by positivity
  set Lr : ℝ := ((q * N + 1 : ℕ) : ℝ) with hLr
  have hrw : |x k - (l : ℝ) / Lr| = |Lr * x k - l| / Lr := by
    rw [← abs_of_pos hL, ← abs_div, abs_of_pos hL]
    congr 1
    field_simp
  rw [hrw, div_le_div_iff_of_pos_right hL]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl.1
  have hl2 : (l : ℝ) + 1 ≤ Lr := by
    rw [hLr]
    have : l + 1 ≤ q * N + 1 := by omega
    exact_mod_cast this
  have hM1 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMr]
    exact_mod_cast hM
  obtain ⟨h0, h1⟩ := hx k
  rcases eq_or_lt_of_le h0 with e0 | p0
  · rw [← e0, mul_zero, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  rcases eq_or_lt_of_le h1 with e1 | p1
  · rw [e1, mul_one, abs_of_pos (by linarith)]
    linarith
  obtain ⟨m, hmk⟩ := hm k
  have hd := hMd k p0 p1
  have hfar := far (x k) p0 p1 ((l : ℤ) - m)
  have expand : Lr * x k - l = ((q : ℝ) * ((N : ℝ) * x k) - m) + (x k - (((l : ℤ) - m : ℤ) : ℝ)) := by
    rw [hLr]
    push_cast
    ring
  rw [expand]
  have tri := abs_sub_abs_le_abs_sub (x k - (((l : ℤ) - m : ℤ) : ℝ)) (-((q : ℝ) * ((N : ℝ) * x k) - m))
  rw [abs_neg, sub_neg_eq_add, add_comm] at tri
  have : 2 / (M : ℝ) = 1 / M + 1 / M := by ring
  linarith
