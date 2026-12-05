import OMAStatements.S_mo_190890
import Mathlib

theorem OMA.X_mo_190890.pf2 (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    (a * b).primeFactorsList = [a, b] := by
  have hperm : [a, b].Perm (a * b).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by simp [ha, hb])
  have hs : [a, b].SortedLE := by
    rw [List.sortedLE_iff_pairwise]
    simp [hab]
  exact (hperm.eq_of_sortedLE hs (Nat.primeFactorsList_sorted _)).symm

open OMA.S_mo_190890 in
theorem OMA.solution : type_of% @OMA.S_mo_190890.main := by
  intro S hS s hs
  set E : ℕ → ℝ := fun q => eulerFactor s q with hE
  have hpos : ∀ q : ℕ, 2 ≤ q → 0 < eulerFactor s q := by
    intro q hq
    unfold eulerFactor
    have h1 : (q : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < q by omega)) (by linarith)
    exact inv_pos.2 (by linarith)
  set D := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 ≤ p.2) with hD
  set D' := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 < p.2) with hD'
  have hT : semiprimesOver S = D.image (fun p => p.1 * p.2) := by
    ext q
    simp only [semiprimesOver, Finset.mem_filter, Finset.mem_range, Finset.mem_image, hD,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨_, hlen, hsub⟩
      obtain ⟨a, b, hl⟩ := List.length_eq_two.1 hlen
      have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hl
      have hqab : q = a * b := by
        have := Nat.prod_primeFactorsList hq0
        rw [hl] at this
        simpa using this.symm
      have ha : a ∈ q.primeFactorsList := by rw [hl]; simp
      have hb : b ∈ q.primeFactorsList := by rw [hl]; simp
      have hsorted := Nat.primeFactorsList_sorted q
      rw [hl] at hsorted
      have hab : a ≤ b := by
        rw [List.sortedLE_iff_pairwise] at hsorted
        simpa using hsorted
      refine ⟨a, b, ⟨⟨hsub ?_, hsub ?_⟩, hab⟩, hqab.symm⟩
      · exact Nat.mem_primeFactors_iff_mem_primeFactorsList.2 ha
      · exact Nat.mem_primeFactors_iff_mem_primeFactorsList.2 hb
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      have hpa := hS a ha
      have hpb := hS b hb
      refine ⟨?_, ?_, ?_⟩
      · have h1 : a ≤ S.sup id := Finset.le_sup (f := id) ha
        have h2 : b ≤ S.sup id := Finset.le_sup (f := id) hb
        have := Nat.mul_le_mul h1 h2
        nlinarith
      · rw [OMA.X_mo_190890.pf2 a b hpa hpb hab]
        rfl
      · intro p hp
        rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, OMA.X_mo_190890.pf2 a b hpa hpb hab] at hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ha
        · exact hb
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) D := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [hD, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hab hcd h
    have e1 := OMA.X_mo_190890.pf2 a b (hS a hab.1.1) (hS b hab.1.2) hab.2
    have e2 := OMA.X_mo_190890.pf2 c d (hS c hcd.1.1) (hS d hcd.1.2) hcd.2
    rw [h, e2] at e1
    simp only [List.cons.injEq, and_true] at e1
    rw [e1.1, e1.2]
  -- product over D splits into the diagonal and D'
  have hDsplit : ∏ p ∈ D, E (p.1 * p.2) = (∏ p ∈ D', E (p.1 * p.2)) * ∏ i ∈ S, E (i ^ 2) := by
    have hdisj : Disjoint D' ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 = p.2)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hunion : D = D' ∪ (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 = p.2) := by
      ext p
      simp only [hD, hD', Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h, hle⟩
        rcases lt_or_eq_of_le hle with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨h, h'.le⟩
        · exact ⟨h, h'.le⟩
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_nbij' (fun p => p.1) (fun i => (i, i)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hi ⊢
      exact ⟨⟨hi, hi⟩, trivial⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      ext
      · rfl
      · exact hp.2
    · intro i _
      rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rw [← hp.2, sq]
  -- product over S × S
  have hSS : ∏ i ∈ S, ∏ j ∈ S, E (i * j) = (∏ p ∈ D', E (p.1 * p.2)) ^ 2 * ∏ i ∈ S, E (i ^ 2) := by
    rw [← Finset.prod_product' (f := fun i j => E (i * j))]
    have h3 : S ×ˢ S = D ∪ (S ×ˢ S).filter (fun p : ℕ × ℕ => p.2 < p.1) := by
      ext p
      simp only [hD, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases le_or_gt p.1 p.2 with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint D ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.2 < p.1)) := by
      rw [hD, Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    rw [h3, Finset.prod_union hdisj, hDsplit]
    have hswap : ∏ p ∈ (S ×ˢ S).filter (fun p : ℕ × ℕ => p.2 < p.1), E (p.1 * p.2) =
        ∏ p ∈ D', E (p.1 * p.2) := by
      refine Finset.prod_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [hD', Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p hp
        simp only [hD', Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p _
        rfl
      · intro p _
        rfl
      · intro p _
        simp only
        rw [mul_comm]
    rw [hswap]
    ring
  have hPpos : 0 < ∏ p ∈ D', E (p.1 * p.2) := by
    refine Finset.prod_pos (fun p hp => hpos _ ?_)
    simp only [hD', Finset.mem_filter, Finset.mem_product] at hp
    have h1 := (hS p.1 hp.1.1).two_le
    have h2 := (hS p.2 hp.1.2).two_le
    nlinarith
  have hQpos : 0 < ∏ i ∈ S, E (i ^ 2) := by
    refine Finset.prod_pos (fun i hi => hpos _ ?_)
    have := (hS i hi).two_le
    nlinarith
  rw [hT, Finset.prod_image hinj]
  show ∏ p ∈ D, E (p.1 * p.2) = (∏ i ∈ S, ∏ j ∈ S, E (i * j)) ^ (1 / 2 : ℝ) * (∏ i ∈ S, E (i ^ 2)) ^ (1 / 2 : ℝ)
  rw [hSS, hDsplit, ← Real.mul_rpow (by positivity) hQpos.le,
    show (∏ p ∈ D', E (p.1 * p.2)) ^ 2 * (∏ i ∈ S, E (i ^ 2)) * (∏ i ∈ S, E (i ^ 2)) =
      ((∏ p ∈ D', E (p.1 * p.2)) * ∏ i ∈ S, E (i ^ 2)) ^ 2 by ring,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
