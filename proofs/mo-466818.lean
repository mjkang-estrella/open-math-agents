import OMAStatements.S_mo_466818

open OMA.S_mo_466818

theorem OMA.solution : type_of% @OMA.S_mo_466818.main := by
  intro A _ f
  let a := f (PresentedGroup.of (rels := rels) 0)
  let b := f (PresentedGroup.of (rels := rels) 1)
  have ha : a ^ (2 : ℕ) = 1 := by
    have h : FreeGroup.of 0 ^ 2 ∈ rels := by simp [rels]
    simpa [a, PresentedGroup.of] using congrArg f (PresentedGroup.one_of_mem h)
  have hb : b ^ (3 : ℕ) = 1 := by
    have h : FreeGroup.of 1 ^ 3 ∈ rels := by simp [rels]
    simpa [b, PresentedGroup.of] using congrArg f (PresentedGroup.one_of_mem h)
  have hab : (a*b) ^ (7 : ℕ) = 1 := by
    have h : (FreeGroup.of 0 * FreeGroup.of 1) ^ 7 ∈ rels := by simp [rels]
    simpa [a, b, PresentedGroup.of] using congrArg f (PresentedGroup.one_of_mem h)
  have h1 : (a*b)^6 = 1 := by
    rw [mul_pow, show (6 : ℕ) = 2*3 by decide, pow_mul a, ha, one_pow, one_mul,
      show (2*3 : ℕ) = 3*2 by decide, pow_mul, hb, one_pow]
  have h2 : a*b = 1 := by simpa [show (7 : ℕ) = 6+1 by decide, pow_succ, h1] using hab
  have hb2 : b^2 = 1 := by
    have h := congrArg (fun z : A => z^2) h2
    simpa [mul_pow, ha] using h
  have hb1 : b = 1 := by simpa [show (3 : ℕ) = 2+1 by decide, pow_succ, hb2] using hb
  have ha1 : a = 1 := by simpa [hb1] using h2
  apply PresentedGroup.ext
  intro j
  fin_cases j
  · simpa using ha1
  · simpa using hb1
