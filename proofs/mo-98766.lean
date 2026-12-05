import OMAStatements.S_mo_98766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98766.main := by
  intro p q r s hp hq hr hs h
  have hd : p ∣ r*s := (dvd_mul_right p q).trans h
  rcases hp.dvd_mul.mp hd with hpr | hps
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    have hq' : q ∣ s := (Nat.mul_dvd_mul_iff_left hp.pos).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hq hs).mp hq']
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hs).mp hps
    rw [mul_comm r p] at h
    have hq' : q ∣ r := (Nat.mul_dvd_mul_iff_left hp.pos).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp hq', mul_comm]
