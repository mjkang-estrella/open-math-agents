import OMAStatements.S_oeis_a353063

open OMA.S_oeis_a353063

private theorem orbitFirst (m k : ℕ) : orbit (m + 1) k = orbit m (step k) :=
  Function.iterate_succ_apply _ _ _

private theorem orbitLast (m k : ℕ) : orbit (m + 1) k = step (orbit m k) :=
  Function.iterate_succ_apply' _ _ _

private def multiplier (k : ℕ) : ℕ :=
  if k % 2 = 0 then 1 else 3

private def orbitStride : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, k => orbitStride m (step k) * multiplier k

private theorem stepAffine (k a : ℕ) : step (k + 2 * a) = step k + multiplier k * a := by
  have hmod : (k + 2 * a) % 2 = k % 2 := by omega
  by_cases hk : k % 2 = 0
  · simp only [step, multiplier, hmod, hk, if_true, one_mul]
    omega
  · simp only [step, multiplier, hmod, hk, if_false]
    rw [show 3 * (k + 2 * a) + 1 = 3 * k + 1 + 2 * (3 * a) by ring]
    omega

private theorem stepPositive {k : ℕ} (hk : 0 < k) : 0 < step k := by
  unfold step
  split_ifs <;> omega

private theorem orbitPositive (m : ℕ) {k : ℕ} (hk : 0 < k) : 0 < orbit m k := by
  induction m generalizing k with
  | zero => exact hk
  | succ m ih => rw [orbitFirst]; exact ih (stepPositive hk)

private theorem slopeOdd (m k : ℕ) : orbitStride m k % 2 = 1 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [orbitStride, Nat.mul_mod, ih]
    unfold multiplier
    split_ifs <;> decide

private theorem orbitAffine (m k t : ℕ) :
    orbit m (k + 2 ^ m * t) = orbit m k + orbitStride m k * t := by
  induction m generalizing k t with
  | zero => simp [orbit, orbitStride]
  | succ m ih =>
    rw [pow_succ, orbitFirst, orbitFirst, orbitStride,
      show k + 2 ^ m * 2 * t = k + 2 * (2 ^ m * t) by ring,
      stepAffine, show multiplier k * (2 ^ m * t) = 2 ^ m * (multiplier k * t) by ring,
      ih]
    ring

private theorem slopeShift (m k q : ℕ) : orbitStride m (k + 2 ^ m * q) = orbitStride m k := by
  have h := orbitAffine m (k + 2 ^ m * q) 1
  rw [mul_one, mul_one, show k + 2 ^ m * q + 2 ^ m = k + 2 ^ m * (q + 1) by ring,
    orbitAffine m k (q + 1), orbitAffine m k q, mul_add, mul_one] at h
  omega

private theorem orbitBound (m k : ℕ) (hk : 0 < k) (hkL : k ≤ 2 ^ m) :
    orbit m k ≤ orbitStride m k ∧ (k < 2 ^ m → orbit m k < orbitStride m k) := by
  induction m generalizing k with
  | zero =>
    norm_num at hkL
    have hk1 : k = 1 := by omega
    subst k
    decide
  | succ m ih =>
    let L := 2 ^ m
    have hL : 0 < L := by dsimp [L]; positivity
    rw [pow_succ] at hkL ⊢
    change k ≤ L * 2 at hkL
    change _ ∧ (k < L * 2 → _)
    have hstep := stepPositive hk
    rw [orbitFirst, orbitStride]
    by_cases he : k % 2 = 0
    · have hy : step k = k / 2 := by simp [step, he]
      have hle : step k ≤ L := by omega
      have hb := ih (step k) hstep hle
      simp only [multiplier, he, if_true, mul_one]
      exact ⟨hb.1, fun hlt => hb.2 (by omega)⟩
    · let y := step k
      have hypos : 0 < y := hstep
      have hylt : y < 3 * L := by
        dsimp [y]
        rw [step, if_neg he]
        omega
      -- Use the positive representative in the interval from 1 through L.
      let q := (y - 1) / L
      let r := (y - 1) % L + 1
      have hyr : y = r + L * q := by
        have hm := Nat.mod_add_div (y - 1) L
        dsimp [q, r]
        omega
      have hrpos : 0 < r := by dsimp [r]; omega
      have hrle : r ≤ L := by
        have hm := Nat.mod_lt (y - 1) hL
        dsimp [r]
        omega
      have hq : q < 3 := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
      have hb := ih r hrpos hrle
      have hyOrbit : orbit m y = orbit m r + orbitStride m r * q := by rw [hyr, orbitAffine]
      have hySlope : orbitStride m y = orbitStride m r := by rw [hyr, slopeShift]
      simp only [multiplier, he, if_false]
      change orbit m y ≤ orbitStride m y * 3 ∧ (k < L * 2 → orbit m y < orbitStride m y * 3)
      rw [hyOrbit, hySlope]
      have ht : orbit m r + orbitStride m r * q < orbitStride m r * 3 := by
        by_cases hq₂ : q = 2
        · have hrl : r < L := by rw [hq₂] at hyr; omega
          have ht := hb.2 hrl
          rw [hq₂]
          omega
        · have hs : 0 < orbitStride m r := by have := slopeOdd m r; omega
          have hmul := Nat.mul_le_mul_left (orbitStride m r) (show q ≤ 1 by omega)
          simp only [mul_one] at hmul
          omega
      exact ⟨ht.le, fun _ => ht⟩

private def paritySign (y : ℕ) : ℤ :=
  if y % 2 = 0 then -1 else 1

private theorem signAbs (y : ℕ) : |paritySign y| = 1 := by
  unfold paritySign
  split_ifs <;> norm_num

private theorem signShift (a : ℕ) {b : ℕ} (hb : b % 2 = 1) :
    paritySign (a + b) = -paritySign a := by
  unfold paritySign
  by_cases h : a % 2 = 0
  · simp [h, show (a + b) % 2 ≠ 0 by omega]
  · simp [h, show (a + b) % 2 = 0 by omega]

private theorem centeredOrbit (m k : ℕ) :
    centeredDifference m k = paritySign (orbit m k) * (2 * (orbit m k : ℤ) + 1) := by
  rw [centeredDifference, orbitLast]
  generalize orbit m k = y
  unfold step paritySign
  split_ifs <;> omega

private theorem centeredInitial (m k : ℕ) :
    centeredDifference m k = paritySign (orbit m k) * (2 * (orbit m k : ℤ) + 1) ∧
    centeredDifference m (k + 2 ^ m) = -paritySign (orbit m k) *
      (2 * (orbit m k : ℤ) + 1 + 2 * (orbitStride m k : ℤ)) := by
  refine ⟨centeredOrbit m k, ?_⟩
  have h := orbitAffine m k 1
  simp only [mul_one] at h
  rw [centeredOrbit, h, signShift _ (slopeOdd m k)]
  push_cast
  ring

private theorem centeredTail (m k t : ℕ) :
    centeredDifference m (k + 2 ^ m * (t + 2)) +
      2 * centeredDifference m (k + 2 ^ m * (t + 1)) +
      centeredDifference m (k + 2 ^ m * t) = 0 := by
  let y := orbit m k + orbitStride m k * t
  let s := orbitStride m k
  have h₁ : orbit m k + orbitStride m k * (t + 1) = y + s := by dsimp [y, s]; ring
  have h₂ : orbit m k + orbitStride m k * (t + 2) = y + s + s := by dsimp [y, s]; ring
  simp only [centeredOrbit, orbitAffine, h₁, h₂]
  change paritySign (y + s + s) * (2 * (↑(y + s + s) : ℤ) + 1) +
      2 * (paritySign (y + s) * (2 * (↑(y + s) : ℤ) + 1)) +
      paritySign y * (2 * (y : ℤ) + 1) = 0
  rw [signShift (y + s) (slopeOdd m k), signShift y (slopeOdd m k)]
  push_cast
  ring

private theorem rowExists (m : ℕ) : ∃ first second, IsRow m first second := by
  refine ⟨fun k => paritySign (orbit m k) *
    (2 * (orbit m k : ℤ) + 1 - 2 * (orbitStride m k : ℤ)),
    fun k => paritySign (orbit m k) * (orbitStride m k : ℤ), ?_⟩
  intro k _ _
  obtain ⟨h₀, h₁⟩ := centeredInitial m k
  refine ⟨?_, ?_, centeredTail m k⟩
  · rw [h₀]
    ring
  · rw [h₀, h₁]
    ring

private theorem rowValue (m : ℕ) (first second : ℕ → ℤ) (hrow : IsRow m first second)
    (k : ℕ) (hk : 0 < k) (hl : k < 2 ^ m) :
    pairedValue first second k = (orbit m k : ℚ) := by
  obtain ⟨h₀, h₁, _⟩ := hrow k hk hl.le
  obtain ⟨hc₀, hc₁⟩ := centeredInitial m k
  have h₂ : 2 * second k = 2 * (paritySign (orbit m k) * (orbitStride m k : ℤ)) := by
    linear_combination h₁ - h₀ - hc₀ - hc₁
  have hsecond : second k = paritySign (orbit m k) * (orbitStride m k : ℤ) := by omega
  have hfirst : first k = paritySign (orbit m k) *
      (2 * (orbit m k : ℤ) + 1 - 2 * (orbitStride m k : ℤ)) := by
    linear_combination hc₀ - h₀ - 2 * hsecond
  have hlt := (orbitBound m k hk hl.le).2 hl
  have hn : 2 * (orbit m k : ℤ) + 1 - 2 * (orbitStride m k : ℤ) ≤ 0 := by omega
  rw [pairedValue, hsecond, hfirst]
  simp only [← Int.cast_abs, abs_mul, signAbs, one_mul,
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ (orbitStride m k : ℤ)), abs_of_nonpos hn]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a353063.main := by
  refine ⟨rowExists, rowValue, ?_⟩
  intro h k hk
  obtain ⟨m, first, second, hrow, hl, hb⟩ := h k hk
  rw [rowValue m first second hrow k hk hl] at hb
  have hle : orbit m k ≤ 2 := by exact_mod_cast hb
  have hp := orbitPositive m hk
  obtain h | h : orbit m k = 1 ∨ orbit m k = 2 := by omega
  · exact ⟨m, h⟩
  · exact ⟨m + 1, by rw [orbitLast, h]; decide⟩
