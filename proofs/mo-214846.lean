import OMAStatements.S_mo_214846

open Finset OMA.S_mo_214846

namespace OMA.X_mo_214846

theorem multiples (n d : ℕ) : ((Icc 1 n).filter (d ∣ ·)).card = n / d := by
  rw [← Nat.card_multiples n d]
  let e : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => by
    change _ + 1 = _ + 1 at h
    omega⟩
  have hm : ((range n).filter (fun i => d ∣ i + 1)).map e =
      (Icc 1 n).filter (d ∣ ·) := by
    ext i
    simp only [mem_map, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨a, ⟨ha, hd⟩, rfl⟩
      change (1 ≤ a + 1 ∧ a + 1 ≤ n) ∧ d ∣ (a + 1)
      exact ⟨⟨by omega, by omega⟩, hd⟩
    · rintro ⟨⟨hi, hin⟩, hd⟩
      exact ⟨i - 1, ⟨by omega, by rwa [show i - 1 + 1 = i by omega]⟩, by
        change i - 1 + 1 = i
        omega⟩
  rw [← hm, card_map]

theorem gcd_sum (n i j : ℕ) (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) :
    i.gcd j = ∑ d ∈ Icc 1 n, if d ∣ i ∧ d ∣ j then d.totient else 0 := by
  have hi' : 0 < i := (mem_Icc.mp hi).1
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hg : 0 < i.gcd j := Nat.gcd_pos_of_pos_left _ hi'
  have hs : (i.gcd j).divisors = (Icc 1 n).filter (fun d => d ∣ i ∧ d ∣ j) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      have hdi := dvd_trans hd (Nat.gcd_dvd_left i j)
      have hdj := dvd_trans hd (Nat.gcd_dvd_right i j)
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdi hi',
        (Nat.le_of_dvd hi' hdi).trans (mem_Icc.mp hi).2⟩, hdi, hdj⟩
    · rintro ⟨_, hdi, hdj⟩
      exact ⟨Nat.dvd_gcd hdi hdj, hg.ne'⟩
  rw [← sum_filter, ← hs, Nat.sum_totient]

end OMA.X_mo_214846

open OMA.X_mo_214846

theorem OMA.solution : type_of% @OMA.S_mo_214846.main := by
  intro n
  let s : Finset ℕ := Icc 1 n
  change (∑ i ∈ s, ∑ j ∈ s, Nat.gcd i j) = ∑ d ∈ s, d.totient * (n / d) ^ 2
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ s, if d ∣ i ∧ d ∣ j then d.totient else 0 := by
      exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => gcd_sum n i j hi hj
    _ = ∑ d ∈ s, ∑ i ∈ s, ∑ j ∈ s, if d ∣ i ∧ d ∣ j then d.totient else 0 := by
      simp_rw [sum_comm (s := s) (t := s) (f := fun j d => if d ∣ _ ∧ d ∣ j then d.totient else 0)]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      let m := s.filter (d ∣ ·)
      have hm : m.card = n / d := multiples n d
      have he : ∀ i j : ℕ, (if d ∣ i ∧ d ∣ j then d.totient else 0) =
          if d ∣ i then (if d ∣ j then d.totient else 0) else 0 := by
        intro i j
        by_cases hi : d ∣ i <;> simp [hi]
      have hi (i : ℕ) :
          (∑ j ∈ s, if d ∣ i ∧ d ∣ j then d.totient else 0) =
            if d ∣ i then (∑ _j ∈ m, d.totient) else 0 := by
        by_cases h : d ∣ i
        · simp only [h, true_and, if_true]
          exact (sum_filter (d ∣ ·) (fun _ => d.totient)).symm
        · simp [he, h]
      simp_rw [hi]
      rw [← sum_filter (d ∣ ·) (fun _ => ∑ _j ∈ m, d.totient)]
      change (∑ _i ∈ m, ∑ _j ∈ m, d.totient) = d.totient * (n / d) ^ 2
      simp [hm]
      ring
