import OMAStatements.S_mo_403921

namespace OMA.X_mo_403921

private theorem unit_iff {p : ℕ} [Fact p.Prime] (u : ℤ) :
    IsUnit (u : ℤ_[p]) ↔ (u : ZMod p) ≠ 0 := by
  have h : ¬ IsUnit (u : ℤ_[p]) ↔ (u : ZMod p) = 0 :=
    PadicInt.not_isUnit_iff.trans (PadicInt.norm_intCast_lt_one_iff.trans
      (ZMod.intCast_zmod_eq_zero_iff_dvd u p).symm)
  simpa only [not_not] using not_congr h

private theorem small2 : ∀ x : ZMod 2, x ≠ 0 → x^4 = 1 := by decide +kernel
private theorem small3 : ∀ x : ZMod 3, x ≠ 0 → x^4 = 1 := by decide +kernel
private theorem small5 : ∀ x : ZMod 5, x ≠ 0 → x^4 = 1 := by decide +kernel

theorem result : type_of% @OMA.S_mo_403921.main := by
  intro p _
  have hp : p.Prime := Fact.out
  have hconv (u : ℤ) : IsUnit ((u : ℤ_[p])^4 - 1) ↔ (u : ZMod p)^4 ≠ 1 := by
    rw [← Int.cast_one, ← Int.cast_pow, ← Int.cast_sub, unit_iff]
    push_cast
    exact sub_ne_zero
  constructor
  · rintro ⟨u, hu, hu4⟩
    have hu' := (unit_iff u).1 hu
    have hv := (hconv u).1 hu4
    by_contra! hsmall
    have hp2 := hp.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hn4 : p ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      have hn6 : p ≠ 6 := fun h ↦ (by decide : ¬ Nat.Prime 6) (h ▸ hp)
      omega
    rcases hcases with rfl | rfl | rfl
    · exact hv (small2 _ hu')
    · exact hv (small3 _ hu')
    · exact hv (small5 _ hu')
  · intro hp7
    refine ⟨2, (unit_iff 2).2 ?_, (hconv 2).2 ?_⟩
    · intro he
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using he)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · intro he
      have h15 : (15 : ZMod p) = 0 := by
        convert sub_eq_zero.2 he using 1 <;> norm_num
      have hd : p ∣ 3 * 5 := (ZMod.natCast_eq_zero_iff 15 p).1 h15
      rcases hp.dvd_mul.1 hd with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 3) h
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) h
        omega

end OMA.X_mo_403921

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := OMA.X_mo_403921.result
