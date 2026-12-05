import OMAStatements.S_mo_413429

open Finset Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_413429.main := by
  classical
  intro G _ _ h a b
  by_contra hcomm
  let Z := Subgroup.center G
  let N := Nat.card G
  let Q := G ⧸ Z
  have hcyc : ¬ IsCyclic Q := by
    intro hc
    letI : IsCyclic (G ⧸ Subgroup.center G) := hc
    exact hcomm ((isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm a b)
  have hq : 4 ≤ Nat.card Q := by
    by_contra! hn
    have hp : 0 < Nat.card Q := Nat.card_pos
    have he : Nat.card Q = 1 ∨ Nat.card Q = 2 ∨ Nat.card Q = 3 := by omega
    rcases he with he | he | he
    · letI : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp he).1
      exact hcyc inferInstance
    · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact hcyc (isCyclic_of_prime_card he)
    · letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact hcyc (isCyclic_of_prime_card he)
  have hz : 4 * Nat.card Z ≤ N := calc
    _ = Nat.card Z * 4 := Nat.mul_comm _ _
    _ ≤ Nat.card Z * Z.index := Nat.mul_le_mul_left _ (by rwa [Subgroup.index_eq_card])
    _ = _ := Z.card_mul_index
  let C (x : G) := Subgroup.centralizer ({x} : Set G)
  let P := {p : G × G // Commute p.1 p.2}
  letI : Fintype G := Fintype.ofFinite G
  letI : ∀ x : G, Fintype (C x) := fun _ => Fintype.ofFinite _
  letI : Fintype P := Fintype.ofFinite P
  letI : Fintype Z := Fintype.ofFinite Z
  let e : P ≃ Σ x : G, C x :=
    { toFun := fun ⟨(x,y), hp⟩ => ⟨x, ⟨y, mem_centralizer_singleton_iff.mpr hp.eq.symm⟩⟩
      invFun := fun ⟨x,y⟩ => ⟨(x,y), (mem_centralizer_singleton_iff.mp y.property).symm⟩
      left_inv := by rintro ⟨⟨x,y⟩,h⟩; rfl
      right_inv := by rintro ⟨x,⟨y,h⟩⟩; rfl }
  have hcount : Nat.card P = ∑ x : G, Nat.card (C x) := by
    rw [Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hpt (x : G) : 2 * Nat.card (C x) ≤ N + (if x ∈ Z then N else 0) := by
    by_cases hx : x ∈ Z
    · have hc : C x = ⊤ := by
        apply top_unique
        intro y _
        exact mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hx y)
      have hi : (C x).index = 1 := index_eq_one.mpr hc
      have he := (C x).card_mul_index
      rw [hi, mul_one] at he
      rw [he, if_pos hx]
      omega
    · have hc : C x ≠ ⊤ := by
        intro he
        apply hx
        apply mem_center_iff.mpr
        intro y
        exact mem_centralizer_singleton_iff.mp (show y ∈ C x by rw [he]; trivial)
      have hi : 2 ≤ (C x).index := (one_lt_index_of_ne_top hc)
      simp only [if_neg hx, add_zero]
      calc
        _ = Nat.card (C x) * 2 := Nat.mul_comm _ _
        _ ≤ Nat.card (C x) * (C x).index := Nat.mul_le_mul_left _ hi
        _ = _ := (C x).card_mul_index
  have hcardZ : (univ.filter (fun x : G => x ∈ Z)).card = Nat.card Z := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ (fun _ => by simp)).symm
  have hbound : 2 * Nat.card P ≤ N*N + Nat.card Z*N := by
    rw [hcount, mul_sum]
    refine (sum_le_sum (fun x _ => hpt x)).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_univ, ← sum_filter, sum_const, hcardZ]
    simp [nsmul_eq_mul, N, Nat.card_eq_fintype_card]
  rw [commProb_def] at h
  have hN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card G)
  have hcontr : (5/8 : ℚ) * (N : ℚ)^2 < (Nat.card P : ℚ) :=
    (lt_div_iff₀ (pow_pos hN 2)).mp h
  have hbq : (2:ℚ) * (Nat.card P:ℚ) ≤ (N:ℚ)*(N:ℚ) + (Nat.card Z:ℚ)*(N:ℚ) := by
    exact_mod_cast hbound
  have hq : (4:ℚ)*(Nat.card Z:ℚ) ≤ (N:ℚ) := by exact_mod_cast hz
  have hzz := mul_le_mul_of_nonneg_right hq hN.le
  nlinarith only [hcontr, hbq, hzz]
