import OMAStatements.S_arxiv_2206_00958

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := by
  intro p k l hp hk hl
  refine ⟨Nat.pow_sub_one_gcd_pow_sub_one p k l, ?_⟩
  let g := Nat.gcd k l
  let a := k / g
  let b := l / g
  let D := Nat.gcd (p^k+1) (p^l-1)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have ek : k = g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)).symm
  have el : l = g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)).symm
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd gp
  have ex (d e : ℕ) : d ∣ p^e-1 ↔ (p : ZMod d)^e = 1 := by
    have he : 1 ≤ p^e := Nat.one_le_pow e p hp.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub he, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
  have ey (d e : ℕ) : d ∣ p^e+1 ↔ (p : ZMod d)^e = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ← eq_neg_iff_add_eq_zero]
  have hd : (p : ZMod D)^k = -1 := (ey _ _).mp (Nat.gcd_dvd_left _ _)
  have hD : D ∣ p^(Nat.gcd (2*k) l)-1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    refine Nat.dvd_gcd ((ex _ _).mpr ?_) (Nat.gcd_dvd_right _ _)
    rw [Nat.mul_comm, pow_mul, hd]
    norm_num
  have eg : Nat.gcd (2*k) l = g*Nat.gcd (2*a) b := calc
    _ = Nat.gcd (g*(2*a)) (g*b) := by rw [ek, el]; congr 1; ring
    _ = _ := Nat.gcd_mul_left _ _ _
  have hd2 (hb : Odd b) : D ∣ 2 := by
    have hh : (Nat.gcd (2*a) b) = 1 :=
      ((Nat.coprime_two_left.mpr hb).mul_left hc).gcd_eq_one
    rw [eg, hh, mul_one] at hD
    have h₁ := (ex _ _).mp hD
    have h₂ : (p : ZMod D)^k = 1 := calc
      _ = ((p : ZMod D)^g)^a := by rw [← pow_mul, ← ek]
      _ = _ := by simp [h₁]
    apply (ZMod.natCast_eq_zero_iff 2 D).mp
    have hsum := congrArg (fun x : ZMod D => x + 1) (h₂.symm.trans hd)
    simpa [one_add_one_eq_two] using hsum
  refine ⟨?_, ?_, ?_⟩
  · intro hb hp2
    rcases (Nat.dvd_prime Nat.prime_two).mp (hd2 hb) with h | h
    · exact h
    · have hz : (p : ZMod 2)^k = -1 := by
        have hdv : 2 ∣ p^k+1 := h ▸ Nat.gcd_dvd_left (p^k+1) (p^l-1)
        exact (ey _ _).mp hdv
      have hzero : (p : ZMod 2) = 0 := by rw [hp2]; decide
      rw [hzero, zero_pow (Nat.ne_of_gt hk)] at hz
      exact ((show (0 : ZMod 2) ≠ -1 by decide) hz).elim
  · intro hb hop
    refine Nat.dvd_antisymm (hd2 hb) (Nat.dvd_gcd ((ey _ _).mpr ?_) ((ex _ _).mpr ?_))
    · rw [hop.natCast_zmod_two, one_pow]
      decide
    · simp [hop.natCast_zmod_two]
  · intro hb
    change Even b at hb
    have htwo : 2 ∣ b := even_iff_two_dvd.mp hb
    have ha : Odd a := Nat.coprime_two_right.mp (hc.coprime_dvd_right htwo)
    obtain ⟨j, ej⟩ := htwo
    have cj : a.Coprime j := hc.coprime_dvd_right (by rw [ej]; exact Nat.dvd_mul_left _ _)
    have hg2 : Nat.gcd (2*k) l = g*2 := by
      rw [eg, ej, Nat.gcd_mul_left, cj.gcd_eq_one, mul_one]
    rw [hg2] at hD
    have hsq : ((p : ZMod D)^g)^2 = 1 := by rw [← pow_mul]; exact (ex _ _).mp hD
    apply Nat.dvd_antisymm
    · apply (ey D g).mpr
      have haa : ((p : ZMod D)^g)^a = (p : ZMod D)^g := by
        obtain ⟨q, hq⟩ := ha
        rw [hq, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
      calc
        _ = ((p : ZMod D)^g)^a := haa.symm
        _ = (p : ZMod D)^k := by rw [← pow_mul, ← ek]
        _ = -1 := hd
    · let t := p^g+1
      have ht : (p : ZMod t)^g = -1 := (ey t g).mp (dvd_refl t)
      refine Nat.dvd_gcd ((ey t k).mpr ?_) ((ex t l).mpr ?_)
      · calc
          _ = ((p : ZMod t)^g)^a := by rw [← pow_mul, ← ek]
          _ = _ := by rw [ht, ha.neg_one_pow]
      · calc
          _ = ((p : ZMod t)^g)^b := by rw [← pow_mul, ← el]
          _ = _ := by rw [ht, hb.neg_one_pow]
