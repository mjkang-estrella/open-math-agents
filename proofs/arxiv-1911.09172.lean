import OMAStatements.S_arxiv_1911_09172

namespace OMA.X_arxiv_1911_09172

open OMA.S_arxiv_1911_09172

theorem cassini (k : ℕ) :
    ((Nat.fib (k + 1) : ℤ)) ^ 2 - (Nat.fib (k + 1) : ℤ) * (Nat.fib k) - (Nat.fib k : ℤ) ^ 2 =
      (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem iter_formula (n m : ℕ) (j : ℕ) :
    (@rotationMap n)^[j] (0, (m : ZMod n)) =
      ((-1) ^ (j + 1) * (Nat.fib j : ZMod n) * m, (-1) ^ j * (Nat.fib (j + 1) : ZMod n) * m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rotationMap, Prod.mk.injEq]
    constructor
    · ring
    · rw [Nat.fib_add_two]; push_cast; ring

theorem fib_shift_iff (n k : ℕ) :
    (∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n)) ↔
      ((Nat.fib k : ZMod n) = 0 ∧ (Nat.fib (k + 1) : ZMod n) = 1) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    have := h 1
    rw [add_comm] at this
    simpa using this
  · rintro ⟨h0, h1⟩ j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      match j with
      | 0 => simpa using h0
      | 1 => rw [add_comm]; simpa using h1
      | j + 2 =>
        have e : j + 2 + k = (j + k) + 2 := by ring
        rw [e, Nat.fib_add_two, Nat.fib_add_two]
        push_cast
        have a1 := ih j (by omega)
        have a2 := ih (j + 1) (by omega)
        rw [show j + k + 1 = j + 1 + k by ring, a1, a2]

end OMA.X_arxiv_1911_09172

open OMA.S_arxiv_1911_09172 OMA.X_arxiv_1911_09172 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_09172.main := by
  intro m n hn
  haveI : NeZero n := ⟨hn.ne'⟩
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (@rotationMap n) := by
      intro p q h
      simp only [rotationMap, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have : p.1 = q.1 := by rw [h1] at h2; simpa using h2
      exact Prod.ext this h1
    exact hinj.mem_periodicPts _
  · intro hcop k
    rw [fib_shift_iff]
    have hu : IsUnit ((m : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
    obtain ⟨u, hu⟩ := hu
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [iter_formula, Prod.mk.injEq]
    have cas := congrArg (fun z : ℤ => (z : ZMod n)) (cassini k)
    push_cast at cas
    set a := (Nat.fib k : ZMod n)
    set b := (Nat.fib (k + 1) : ZMod n)
    rw [← hu]
    have hsgn : ((-1 : ZMod n) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    constructor
    · rintro ⟨h1, h2⟩
      have ha : a = 0 := by
        have := congrArg (fun z => z * (↑u⁻¹ : ZMod n) * ((-1) ^ (k + 1))) h1
        simp only [zero_mul] at this
        rw [← this]
        rw [pow_succ]
        calc a = a * ((u : ZMod n) * ↑u⁻¹) * ((-1) ^ k * (-1) ^ k) * ((-1) * (-1)) := by
              rw [Units.mul_inv, hsgn]; ring
          _ = _ := by ring
      refine ⟨ha, ?_⟩
      have hb : (-1) ^ k * b = 1 := by
        have := congrArg (fun z => z * (↑u⁻¹ : ZMod n)) h2
        simp only [mul_assoc, Units.mul_inv, mul_one] at this
        exact this
      rw [ha] at cas
      rcases Nat.even_or_odd k with he | ho
      · rw [he.neg_one_pow] at hb; simpa using hb
      · rw [ho.neg_one_pow] at hb cas
        have hb' : b = -1 := by linear_combination -hb
        rw [hb'] at cas
        have h11 : (1 : ZMod n) = -1 := by linear_combination cas
        rw [hb']; exact h11.symm
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      constructor
      · ring
      · rw [ha, hb] at cas
        rcases Nat.even_or_odd k with he | ho
        · rw [he.neg_one_pow]; ring
        · rw [ho.neg_one_pow] at cas ⊢
          have h11 : (1 : ZMod n) = -1 := by linear_combination cas
          rw [← h11]; ring
