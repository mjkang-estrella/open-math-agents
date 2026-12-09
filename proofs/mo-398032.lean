import OMAStatements.S_mo_398032

namespace OMA.S_mo_398032

private instance (i j : Fin 16) : Decidable (bitSubset i j) :=
  inferInstanceAs (Decidable (i.val ||| j.val = j.val))

private def invTimes (orders : ℕ → Equiv.Perm (Fin 16)) (T : ℕ) (i j : Fin 16) : Set ℕ :=
  {t | t ≤ T ∧ reversed orders t i j}

private theorem between_flip {orders : ℕ → Equiv.Perm (Fin 16)} {i j : Fin 16}
    {a b : ℕ} (hab : a ≤ b) (h : ¬ (reversed orders a i j ↔ reversed orders b i j)) :
    ∃ m, a ≤ m ∧ m < b ∧ flipped orders m i j := by
  classical
  by_contra hnone
  have hstep (n : ℕ) (ha : a ≤ n) (hb : n < b) :
      reversed orders n i j ↔ reversed orders (n + 1) i j := by
    by_contra hf
    exact hnone ⟨n, ha, hb, hf⟩
  have hall : ∀ n : ℕ, a ≤ n → n ≤ b → (reversed orders a i j ↔ reversed orders n i j) := by
    intro n
    induction n with
    | zero =>
      intro ha _
      have he : a = 0 := by omega
      subst a
      rfl
    | succ n ih =>
      intro ha hb
      rcases Nat.eq_or_lt_of_le ha with e | hl
      · rw [e]
      · exact (ih (by omega) (by omega)).trans (hstep n (by omega) (by omega))
  exact h (hall b hab le_rfl)

private theorem inv_convex {orders : ℕ → Equiv.Perm (Fin 16)} {T : ℕ}
    (hstart : orders 0 = 1) {i j : Fin 16} (hij : i < j)
    (hcount : swapCount orders T i j ≤ 2)
    {a b t : ℕ} (ha : a ∈ invTimes orders T i j) (hb : b ∈ invTimes orders T i j)
    (hat : a ≤ t) (htb : t ≤ b) :
    t ∈ invTimes orders T i j := by
  classical
  obtain ⟨haT, hia⟩ := ha
  obtain ⟨hbT, hib⟩ := hb
  refine ⟨htb.trans hbT, ?_⟩
  by_contra hnot
  have hzero : ¬ reversed orders 0 i j := by
    simpa [reversed, hstart] using not_lt_of_ge hij.le
  obtain ⟨u, _, hua, hu⟩ := between_flip (Nat.zero_le a) (fun h ↦ hzero (h.mpr hia))
  obtain ⟨v, hav, hvt, hv⟩ := between_flip hat (fun h ↦ hnot (h.mp hia))
  obtain ⟨w, htw, hwb, hw⟩ := between_flip htb (fun h ↦ hnot (h.mpr hib))
  let swaps := (Finset.range T).filter (fun t ↦ flipped orders t i j)
  have hsub : ({u, v, w} : Finset ℕ) ⊆ swaps := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩
  have hcard : ({u, v, w} : Finset ℕ).card = 3 := by
    have huv : u ≠ v := by omega
    have huw : u ≠ w := by omega
    have hvw : v ≠ w := by omega
    simp [huv, huw, hvw]
  have hthree := Finset.card_le_card hsub
  have htwo : swaps.card ≤ 2 := hcount
  omega

private theorem same_side {S : Set ℕ} {x a b : ℕ}
    (hconvex : ∀ {u v t : ℕ}, u ∈ S → v ∈ S → u ≤ t → t ≤ v → t ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∉ S) :
    x < a ↔ x < b := by
  constructor
  · intro hxa
    by_contra hxb
    exact hx (hconvex hb ha (by omega) (by omega))
  · intro hxb
    by_contra hxa
    exact hx (hconvex ha hb (by omega) (by omega))

end OMA.S_mo_398032

open OMA.S_mo_398032

set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_398032.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨T, orders, _, hstart, _, _, hcount, hrealizes⟩
  let I := invTimes orders T
  have nonempty {i j : Fin 16} (h : ¬ bitSubset i j) : (I i j).Nonempty := by
    classical
    by_contra hn
    apply h (hrealizes i j |>.mpr ?_)
    intro t ht
    exact le_of_not_gt (fun hlt ↦ hn ⟨t, ht, hlt⟩)
  have incl_right {i j k : Fin 16} (h : bitSubset i j) : I i k ⊆ I j k := by
    rintro t ⟨ht, hki⟩
    exact ⟨ht, hki.trans_le ((hrealizes i j).mp h t ht)⟩
  have incl_left {i j k : Fin 16} (h : bitSubset j k) : I i k ⊆ I i j := by
    rintro t ⟨ht, hki⟩
    exact ⟨ht, ((hrealizes j k).mp h t ht).trans_lt hki⟩
  have disj {i j k : Fin 16} (h : bitSubset i k) : Disjoint (I i j) (I j k) := by
    refine Set.disjoint_left.mpr ?_
    rintro t ⟨ht, hji⟩ ⟨_, hkj⟩
    exact (not_lt_of_ge ((hrealizes i k).mp h t ht)) (hkj.trans hji)
  have convex {i j : Fin 16} (hij : i < j) :
      ∀ {u v t}, u ∈ I i j → v ∈ I i j → u ≤ t → t ≤ v → t ∈ I i j :=
    inv_convex hstart hij (hcount i j hij)
  obtain ⟨x, hx⟩ := nonempty (i := 2) (j := 13) (by decide)
  obtain ⟨y, hy⟩ := nonempty (i := 4) (j := 11) (by decide)
  obtain ⟨z, hz⟩ := nonempty (i := 9) (j := 14) (by decide)
  obtain ⟨w, hw⟩ := nonempty (i := 5) (j := 14) (by decide)
  have hxA : x ∈ I 2 5 := incl_left (by decide : bitSubset 5 13) hx
  have hxC : x ∈ I 6 9 :=
    incl_right (by decide : bitSubset 2 6) (incl_left (by decide : bitSubset 9 13) hx)
  have hxD : x ∈ I 11 12 :=
    incl_right (by decide : bitSubset 2 11) (incl_left (by decide : bitSubset 12 13) hx)
  have hyB : y ∈ I 5 10 :=
    incl_right (by decide : bitSubset 4 5) (incl_left (by decide : bitSubset 10 11) hy)
  have hyC : y ∈ I 6 9 :=
    incl_right (by decide : bitSubset 4 6) (incl_left (by decide : bitSubset 9 11) hy)
  have hzD : z ∈ I 11 12 :=
    incl_right (by decide : bitSubset 9 11) (incl_left (by decide : bitSubset 12 14) hz)
  have hzE : z ∈ I 13 14 := incl_right (by decide : bitSubset 9 13) hz
  have hwB : w ∈ I 5 10 := incl_left (by decide : bitSubset 10 14) hw
  have hwE : w ∈ I 13 14 := incl_right (by decide : bitSubset 5 13) hw
  have hxB : x ∉ I 5 10 := Set.disjoint_left.mp (disj (by decide : bitSubset 2 10)) hxA
  have hxE : x ∉ I 13 14 := Set.disjoint_left.mp (disj (by decide : bitSubset 2 14)) hx
  have hzC : z ∉ I 6 9 := Set.disjoint_right.mp (disj (by decide : bitSubset 6 14)) hz
  have hyD : y ∉ I 11 12 := Set.disjoint_left.mp (disj (by decide : bitSubset 4 12)) hy
  have hc := same_side (convex (by decide : (6 : Fin 16) < 9)) hxC hyC hzC
  have hd := same_side (convex (by decide : (11 : Fin 16) < 12)) hxD hzD hyD
  have hb := same_side (convex (by decide : (5 : Fin 16) < 10)) hyB hwB hxB
  have he := same_side (convex (by decide : (13 : Fin 16) < 14)) hzE hwE hxE
  have hyz : y ≠ z := fun h ↦ hyD (h ▸ hzD)
  have hyx : y ≠ x := fun h ↦ hyD (h ▸ hxD)
  have hzx : z ≠ x := fun h ↦ hzC (h ▸ hxC)
  omega
