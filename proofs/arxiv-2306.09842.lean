import OMAStatements.S_arxiv_2306_09842

open Finset OMA.S_arxiv_2306_09842

namespace OMA.X_arxiv_2306_09842

variable {R : Type*} [CommRing R]

def weight (ψ φ : ℕ →* R) (k n d : ℕ) : R :=
  ψ (n / d) * φ d * (d : R) ^ (k - 1)

noncomputable def other (ψ φ : ℕ →* R) (k p n : ℕ) : R :=
  ∑ d ∈ n.divisors with ¬ p ∣ d, weight ψ φ k n d

theorem other_mul (ψ φ : ℕ →* R) (k p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    other ψ φ k p (n*p) = ψ p * other ψ φ k p n := by
  unfold other
  have hs : ((n*p).divisors.filter fun d => ¬ p ∣ d) =
      n.divisors.filter (fun d => ¬ p ∣ d) := by
    ext d
    simp only [mem_filter]
    constructor
    · rintro ⟨hd, hpd⟩
      have hd' := (Nat.mem_divisors.mp hd).1
      exact ⟨Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd', hn.ne'⟩, hpd⟩
    · rintro ⟨hd, hpd⟩
      exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hd).1 _,
        mul_ne_zero hn.ne' hp.ne_zero⟩, hpd⟩
  rw [hs, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdn : d ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  rw [weight, weight, mul_comm n p, Nat.mul_div_assoc _ hdn, map_mul]
  ring

theorem sigma_mul (ψ φ : ℕ →* R) (k p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    sigma ψ φ k (n*p) = (φ p * (p : R) ^ (k-1)) * sigma ψ φ k n + other ψ φ k p (n*p) := by
  unfold sigma other
  let e : ℕ ↪ ℕ := ⟨(· * p), fun _ _ h => Nat.mul_right_cancel hp.pos h⟩
  have hs : ((n*p).divisors.filter fun d => p ∣ d) = n.divisors.map e := by
    ext d
    simp only [mem_filter, mem_map]
    constructor
    · rintro ⟨hd, ⟨m, rfl⟩⟩
      have hd' := (Nat.mem_divisors.mp hd).1
      rw [mul_comm p m] at hd'
      exact ⟨m, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos hd', hn.ne'⟩,
        mul_comm m p⟩
    · rintro ⟨m, hm, rfl⟩
      change m * p ∈ (n*p).divisors ∧ p ∣ m*p
      exact ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hm).1 _,
        mul_ne_zero hn.ne' hp.ne_zero⟩, dvd_mul_left _ _⟩
  rw [← sum_filter_add_sum_filter_not (s := (n*p).divisors) (p ∣ ·)]
  change (∑ d ∈ (n*p).divisors with p ∣ d, weight ψ φ k (n*p) d) + _ = _
  rw [hs, sum_map, mul_sum]
  congr 1
  apply sum_congr rfl
  intro d hd
  change weight ψ φ k (n*p) (d*p) = _
  rw [weight, Nat.mul_div_mul_right _ _ hp.pos, map_mul, Nat.cast_mul, mul_pow]
  ring

end OMA.X_arxiv_2306_09842

open OMA.X_arxiv_2306_09842

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09842.main := by
  intro R _ ψ φ k n p hp hn
  have hnp := sigma_mul ψ φ k p n hp hn
  rw [other_mul ψ φ k p n hp hn] at hnp
  have hpart : sigma ψ φ k n =
      (φ p * (p : R) ^ (k-1)) * (if p ∣ n then sigma ψ φ k (n / p) else 0) +
        other ψ φ k p n := by
    by_cases hd : p ∣ n
    · rw [if_pos hd]
      have he : n / p * p = n := Nat.div_mul_cancel hd
      have hpos : 0 < n / p := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, zero_mul] at he
        omega
      simpa only [he] using sigma_mul ψ φ k p (n / p) hp hpos
    · rw [if_neg hd, mul_zero, zero_add]
      unfold sigma other
      have he : n.divisors.filter (fun d => ¬ p ∣ d) = n.divisors := by
        apply filter_true_of_mem
        intro d hdd he
        exact hd (dvd_trans he (Nat.mem_divisors.mp hdd).1)
      rw [he]
      rfl
  rw [hnp, hpart]
  ring
