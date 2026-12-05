import OMAStatements.S_mo_202163

open LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_202163.main := by
  intro p _ k A _ _ _ _ _ q
  have : CharP (Module.End k A) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k A)).injective p
  have hcomm : Commute (mulLeft k q) (mulRight k q) := LinearMap.commute_mulLeft_right q q
  have key : ∀ j : ℕ, (mulLeft k q - mulRight k q : Module.End k A) ^ (p ^ j) =
      mulLeft k (q ^ (p ^ j)) - mulRight k (q ^ (p ^ j)) := by
    intro j
    rw [sub_pow_char_pow_of_commute (p := p) (n := j) hcomm, LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun h => ?_⟩
    have hle : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have h0 : (mulLeft k q - mulRight k q : Module.End k A) ^ (p ^ N) = 0 :=
      pow_eq_zero_of_le hle hN
    rw [key] at h0
    have := congrArg (fun φ : Module.End k A => φ h) h0
    simp only [LinearMap.sub_apply, mulLeft_apply, mulRight_apply, LinearMap.zero_apply] at this
    exact sub_eq_zero.mp this
  · rintro ⟨j, hj⟩
    refine ⟨p ^ j, ?_⟩
    rw [key]
    ext h
    simp [hj h]
