import OMAStatements.S_mo_478397

namespace OMA.X_mo_478397

open OMA.S_mo_478397 MvPolynomial

private abbrev PType := MvPolynomial (Option (Fin 1)) ℤ

private noncomputable def quadratic : PType := X none ^ 2 + X none + 1

private noncomputable def input : PType := X (some 0)

private noncomputable def system : Finset PType := by
  classical
  exact {2, quadratic, input}

private theorem mem_system (p : PType) : p ∈ system ↔ p = 2 ∨ p = quadratic ∨ p = input := by
  classical
  simp [system]

private theorem eval_quadratic {R : Type*} [CommRing R] (a : Fin 1 → R) (b : R) :
    polyFun quadratic a b = b ^ 2 + b + 1 := by
  simp [quadratic, polyFun]

private theorem eval_two {R : Type*} [CommRing R] (a : Fin 1 → R) (b : R) :
    polyFun (2 : PType) a b = 2 := by
  simp [polyFun]

private theorem base (n : ℕ) : HasIFP system (ZMod n) := by
  intro a b hb c _
  change (∀ p ∈ system, polyFun p a b = 0) at hb
  have h₂ : (2 : ZMod n) = 0 := by
    simpa only [eval_two] using hb 2 ((mem_system _).2 (Or.inl rfl))
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).1 (by simpa using h₂)
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with rfl | rfl
  · exact Subsingleton.elim _ _
  · have hq : b ^ 2 + b + 1 = 0 := by
      simpa only [eval_quadratic] using hb quadratic ((mem_system _).2 (Or.inr (Or.inl rfl)))
    have hn : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
    exact (hn b hq).elim

private theorem extension :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ HasIFP system (GaloisField 2 2) := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  let K := GaloisField 2 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
    decide
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, 1} : Finset K).card < (Finset.univ : Finset K).card by
      simp [hcard, zero_ne_one])
  have hb₀ : b ≠ 0 := fun hz => hb (by simp [hz])
  have hb₁ : b ≠ 1 := fun hz => hb (by simp [hz])
  have hcub := FiniteField.pow_card_sub_one_eq_one b hb₀
  rw [hcard] at hcub
  have hfactor : (b - 1) * (b ^ 2 + b + 1) = 0 := by
    calc
      _ = b ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hcub
  have hq := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hb₁)
  have h₂ : (2 : K) = 0 := by
    simpa using (CharP.cast_eq_zero K 2)
  have hq' : (b + 1) ^ 2 + (b + 1) + 1 = 0 := by
    calc
      _ = b ^ 2 + b + 1 + (2 : K) * (b + 1) := by ring
      _ = 0 := by rw [h₂, zero_mul, add_zero, hq]
  let a : Fin 1 → K := fun _ => 0
  have hw (x : K) (hx : x ^ 2 + x + 1 = 0) :
      ∀ p ∈ system, polyFun p a x = 0 := by
    intro p hp
    rcases (mem_system p).1 hp with rfl | rfl | rfl
    · simpa only [eval_two] using h₂
    · simpa only [eval_quadratic] using hx
    · simp [input, polyFun, a]
  have heq : b = b + 1 := h a (hw b hq) (hw (b + 1) hq')
  exact one_ne_zero (add_left_cancel (show b + 1 = b + 0 by simpa using heq.symm))

end OMA.X_mo_478397

open OMA.X_mo_478397 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478397.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact extension (h 1 system (fun n _ => base n) 2 2 (by decide))
