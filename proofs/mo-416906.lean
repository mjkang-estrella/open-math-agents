import OMAStatements.S_mo_416906

open Polynomial OMA.S_mo_416906

private theorem length_le_row_sum (μ : List ℕ) (h : ∀ a ∈ μ, 0 < a) :
    μ.length ≤ μ.sum := by
  induction μ with
  | nil => simp
  | cons a μ ih =>
    have ha := h a (by simp)
    have hμ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem shifted_le_head_add_length (μ : List ℕ)
    (h : μ.Pairwise (fun a b => b ≤ a)) :
    ∀ a ∈ shifted μ, a ≤ μ.headD 0 + μ.length := by
  induction μ with
  | nil => simp [shifted]
  | cons b μ ih =>
    obtain ⟨hb, hμ⟩ := List.pairwise_cons.mp h
    have hhead : μ.headD 0 ≤ b := by
      cases μ with
      | nil => simp
      | cons c μ => exact hb c (by simp)
    intro a ha
    simp only [shifted, List.mem_cons] at ha
    simp only [List.headD_cons, List.length_cons]
    rcases ha with rfl | ha
    · omega
    · have := ih hμ a ha
      omega

private theorem shifted_pairwise (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) :
    (shifted μ).Pairwise (fun a b => b ≤ a) := by
  induction μ with
  | nil => simp [shifted]
  | cons b μ ih =>
    obtain ⟨hb, hμ⟩ := List.pairwise_cons.mp h
    have hhead : μ.headD 0 ≤ b := by
      cases μ with
      | nil => simp
      | cons c μ => exact hb c (by simp)
    apply List.pairwise_cons.mpr
    exact ⟨fun a ha => (shifted_le_head_add_length μ hμ a ha).trans
      (Nat.add_le_add_right hhead _), ih hμ⟩

private theorem prod_nonneg_of_mem (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact mul_nonneg (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem vandermonde_nonneg (xs : List ℕ) (h : xs.Pairwise (fun a b => b ≤ a)) :
    0 ≤ vandermonde xs := by
  induction xs with
  | nil => simp [vandermonde]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    rw [vandermonde]
    refine mul_nonneg (prod_nonneg_of_mem _ ?_) (ih hxs)
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    change a ∈ xs.flatMap (fun b : ℕ => [(b : ℚ)]) at ha
    obtain ⟨b, hb, heq⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_singleton] at heq
    rw [heq]
    exact sub_nonneg.mpr (by exact_mod_cast hx b hb)

private theorem factorialProduct_pos (xs : List ℕ) :
    0 < (xs.map (fun a => (a.factorial : ℚ))).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < (x.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos x
    exact mul_pos hx ih

private theorem formula_eval (μ : List ℕ) (m : ℕ) :
    (fixedPointFormula μ).eval (m : ℚ) =
      dimension μ / (μ.sum.factorial : ℚ) *
        (m.descFactorial (μ.sum - μ.length) : ℚ) *
        ((shifted μ).map
          (fun a => (m : ℚ) - ((μ.sum - μ.length : ℕ) + (a : ℚ)))).prod := by
  simp [fixedPointFormula, Polynomial.eval_list_prod, descPochhammer_eval_eq_descFactorial,
    List.map_map, Function.comp_def]

private theorem formula_stable (μ : List ℕ) (hlen : μ.length ≤ μ.sum) :
    IsFixedPointSpecialization μ (fixedPointFormula μ) := by
  intro m hm
  have hmk : μ.sum ≤ m := by omega
  let d := μ.sum - μ.length
  have hd : d ≤ m := by dsimp [d]; omega
  have hshift : m - μ.sum + μ.length = m - d := by dsimp [d]; omega
  have hfac : (((m - d).factorial : ℕ) : ℚ) * (m.descFactorial d : ℚ) =
      (m.factorial : ℚ) := by exact_mod_cast Nat.factorial_mul_descFactorial hd
  have hfac₁ : (μ.sum.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero μ.sum
  have hfac₂ : ((m - d).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - d)
  have hprod := (factorialProduct_pos (shifted μ)).ne'
  rw [formula_eval]
  unfold dimension
  simp only [List.sum_cons, Nat.sub_add_cancel hmk, shifted, vandermonde, List.map_cons,
    List.prod_cons, hshift, Nat.cast_sub hd, sub_sub]
  change (μ.sum.factorial : ℚ) * vandermonde (shifted μ) /
      ((shifted μ).map (fun a => (a.factorial : ℚ))).prod / (μ.sum.factorial : ℚ) *
        (m.descFactorial d : ℚ) *
        ((shifted μ).map (fun a => (m : ℚ) - ((d : ℚ) + (a : ℚ)))).prod =
      (m.factorial : ℚ) *
        (((shifted μ).map (fun a => (m : ℚ) - ((d : ℚ) + (a : ℚ)))).prod *
          vandermonde (shifted μ)) /
        (((m - d).factorial : ℚ) * ((shifted μ).map (fun a => (a.factorial : ℚ))).prod)
  rw [← hfac]
  field_simp

private theorem specialization_eq_formula (μ : List ℕ) (p : ℚ[X])
    (hp : IsFixedPointSpecialization μ p) (hlen : μ.length ≤ μ.sum) :
    p = fixedPointFormula μ := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → ℚ := fun n => ((n + (μ.sum + μ.headD 0) : ℕ) : ℚ)
  have hf : Function.Injective f := by
    intro a b hab
    change ((a + (μ.sum + μ.headD 0) : ℕ) : ℚ) =
      ((b + (μ.sum + μ.headD 0) : ℕ) : ℚ) at hab
    exact Nat.add_right_cancel (by exact_mod_cast hab)
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro x ⟨n, rfl⟩
  exact (hp _ (by omega)).trans ((formula_stable μ hlen _ (by omega)).symm)

private theorem rowFactors_le (μ : List ℕ) (A : ℕ)
    (h : ∀ a ∈ shifted μ, a ≤ A) :
    0 ≤ ((shifted μ).map (fun a => (A : ℚ) - a)).prod ∧
      ((shifted μ).map (fun a => (A : ℚ) - a)).prod ≤ (A.descFactorial μ.length : ℚ) := by
  induction μ with
  | nil => simp [shifted]
  | cons a μ ih =>
    have ha := h (a + μ.length) (by simp [shifted])
    have hle : μ.length ≤ A := by omega
    obtain ⟨h₀, h₁⟩ := ih (fun b hb => h b (by simp [shifted, hb]))
    have ha₀ : 0 ≤ (A : ℚ) - ((a + μ.length : ℕ) : ℚ) :=
      sub_nonneg.mpr (by exact_mod_cast ha)
    simp only [shifted, List.length_cons,
      Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle]
    refine ⟨mul_nonneg ha₀ h₀, mul_le_mul ?_ h₁ h₀ ?_⟩
    · simp
    · exact sub_nonneg.mpr (by exact_mod_cast hle)

private theorem descFactorial_mul_tail (m d r : ℕ) :
    m.descFactorial d * (m - d).descFactorial r = m.descFactorial (d + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Nat.add_succ, Nat.descFactorial_succ, Nat.sub_sub]
    rw [← ih]
    ac_rfl

private theorem stable_bound (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a))
    (hlen : μ.length ≤ μ.sum) (m : ℕ) (hm : μ.sum + μ.headD 0 ≤ m) :
    |(fixedPointFormula μ).eval (m : ℚ)| ≤ (m.choose μ.sum : ℚ) * dimension μ := by
  let d := μ.sum - μ.length
  let A := m - d
  have hd : d ≤ m := by dsimp [d]; omega
  have hdlen : d + μ.length = μ.sum := by dsimp [d]; omega
  have hA : μ.headD 0 + μ.length ≤ A := by dsimp [A, d]; omega
  have hArow : ∀ a ∈ shifted μ, a ≤ A :=
    fun a ha => (shifted_le_head_add_length μ h a ha).trans hA
  have hdim : 0 ≤ dimension μ := by
    apply div_nonneg
    · exact mul_nonneg (by positivity) (vandermonde_nonneg _ (shifted_pairwise μ h))
    · exact (factorialProduct_pos _).le
  let coefficient := dimension μ / (μ.sum.factorial : ℚ)
  have hcoef : 0 ≤ coefficient := div_nonneg hdim (by positivity)
  obtain ⟨hrows₀, hrows₁⟩ := rowFactors_le μ A hArow
  have hcast : (A : ℚ) = (m : ℚ) - (d : ℚ) := Nat.cast_sub hd
  have heval : (fixedPointFormula μ).eval (m : ℚ) =
      coefficient * (m.descFactorial d : ℚ) *
        ((shifted μ).map (fun a => (A : ℚ) - a)).prod := by
    rw [formula_eval]
    simp only [hcast, sub_sub, coefficient, d]
  have hcoeff : 0 ≤ coefficient * (m.descFactorial d : ℚ) :=
    mul_nonneg hcoef (by positivity)
  have hfalling : (m.descFactorial d : ℚ) * (A.descFactorial μ.length : ℚ) =
      (μ.sum.factorial : ℚ) * (m.choose μ.sum : ℚ) := by
    exact_mod_cast ((descFactorial_mul_tail m d μ.length).trans
      (by rw [hdlen, Nat.descFactorial_eq_factorial_mul_choose]))
  have hfac : (μ.sum.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero μ.sum
  rw [heval, abs_of_nonneg (mul_nonneg hcoeff hrows₀)]
  calc
    _ ≤ coefficient * (m.descFactorial d : ℚ) * (A.descFactorial μ.length : ℚ) :=
      mul_le_mul_of_nonneg_left hrows₁ hcoeff
    _ = _ := by
      rw [mul_assoc, hfalling]
      dsimp only [coefficient]
      field_simp

theorem OMA.solution : type_of% @OMA.S_mo_416906.main := by
  refine ⟨?_, formula_stable [1, 1] (by decide), ?_, ?_⟩
  · intro μ p h hpos hp
    have hlen := length_le_row_sum μ hpos
    have heq := specialization_eq_formula μ p hp hlen
    exact ⟨heq, heq ▸ stable_bound μ h hlen⟩
  · change (fixedPointFormula [1, 1]).eval ((0 : ℕ) : ℚ) = 1
    rw [formula_eval]
    norm_num [dimension, shifted, vandermonde, Nat.descFactorial]
  · norm_num [dimension, shifted, vandermonde]
