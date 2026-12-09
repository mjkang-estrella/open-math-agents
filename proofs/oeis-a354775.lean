import OMAStatements.S_oeis_a354775
import Mathlib

-- Credit: @mjkang-estrella
-- The local replacement argument follows The Binary Two-Up Sequence, Theorem 4.1.

namespace OMA.S_oeis_a354775

open Finset

noncomputable abbrev a := binaryTwoUp
abbrev power (e : ℕ) : ℕ := 2 ^ e
abbrev pair (b c : ℕ) : ℕ := power b + power c
abbrev bits (m : ℕ) : Finset ℕ := m.bitIndices.toFinset

def Used (n m : ℕ) : Prop := ∃ i < n, a i = m

def Clear (n l m : ℕ) : Prop :=
  ∀ i < n, l ≤ i → ∀ e ∈ bits m, e ∉ bits (a i)

lemma no_common_bits {m v : ℕ} :
    m &&& v = 0 ↔ ∀ e ∈ bits m, e ∉ bits v := by
  simp only [bits, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · intro h e hm hv
    have he := congrArg (fun n => Nat.testBit n e) h
    simp [hm, hv] at he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro e
    cases hm : m.testBit e <;> cases hv : v.testBit e <;>
      simp_all

@[simp] lemma bits_power (e : ℕ) : bits (power e) = {e} := by simp [bits]

lemma indices_pair {b c : ℕ} (h : b < c) :
    (pair b c).bitIndices = [b,c] := by
  have hs : List.SortedLT [b,c] := by simpa [List.sortedLT_iff_pairwise] using h
  simpa using Nat.bitIndices_sum_map_two_pow hs

lemma bits_pair {b c : ℕ} (h : b < c) : bits (pair b c) = {b,c} := by
  simp [bits, indices_pair h]

def value (S : Finset ℕ) : ℕ := ∑ e ∈ S, power e

@[simp] lemma value_bits (m : ℕ) : value (bits m) = m := by
  rw [value, List.sum_toFinset _ Nat.bitIndices_nodup]
  exact Nat.sum_map_two_pow_bitIndices m

lemma power_le_of_bit {m e : ℕ} (h : e ∈ bits m) : power e ≤ m :=
  Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h)

lemma bits_lt {r m e : ℕ} (h : m < power r) (he : e ∈ bits m) : e < r :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    ((power_le_of_bit he).trans_lt h)

lemma power_strict : StrictMono power := fun _ _ h =>
  (Nat.pow_lt_pow_iff_right (by decide)).2 h

lemma a_eq_inf (n : ℕ) :
    a n = sInf {m | ¬ Used n m ∧ Clear n ((n + 1) / 2) m} := by
  change binaryTwoUp n = _
  rw [binaryTwoUp]
  congr 1
  ext m
  change ((∀ i : Fin n, m ≠ a i.val) ∧
    (∀ i : Fin n, (n + 1) / 2 ≤ i.val → m &&& a i.val = 0)) ↔
    ¬ Used n m ∧ Clear n ((n + 1) / 2) m
  constructor
  · rintro ⟨h, g⟩
    exact ⟨fun ⟨i, hi, he⟩ => h ⟨i,hi⟩ he.symm,
      fun i hi hl => no_common_bits.mp (g ⟨i,hi⟩ hl)⟩
  · rintro ⟨h, g⟩
    exact ⟨fun i he => h ⟨i,i.isLt,he.symm⟩,
      fun i hl => no_common_bits.mpr (g i i.isLt hl)⟩

lemma greedy (n : ℕ) : IsLeast {m | ¬ Used n m ∧ Clear n ((n + 1) / 2) m} (a n) := by
  let r := 1 + ∑ i ∈ range n, a i
  have hbig (i : ℕ) (hi : i < n) : a i < power r := by
    have hh := single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    exact (by dsimp [r]; omega : a i < r).trans_le (Nat.le_of_lt (Nat.lt_two_pow_self))
  have he : power r ∈ {m | ¬ Used n m ∧ Clear n ((n + 1) / 2) m} := by
    constructor
    · rintro ⟨i, hi, hh⟩
      exact (hbig i hi).ne hh
    · intro i hi _ e he
      rw [bits_power, mem_singleton] at he
      subst e
      exact fun h => (bits_lt (hbig i hi) h).false
  rw [a_eq_inf]
  exact ⟨Nat.sInf_mem ⟨_,he⟩, fun _ hm => Nat.sInf_le hm⟩

lemma unused_a (n : ℕ) : ¬ Used n (a n) := (greedy n).1.1
lemma clear_a (n : ℕ) : Clear n ((n + 1) / 2) (a n) := (greedy n).1.2

lemma used_mono {n k m : ℕ} (h : n ≤ k) : Used n m → Used k m :=
  fun ⟨i, hi, he⟩ => ⟨i, hi.trans_le h, he⟩

lemma used_zero {n : ℕ} (hn : 0 < n) : Used n 0 := by
  refine ⟨0, hn, le_antisymm ((greedy 0).2 ?_) (Nat.zero_le _)⟩
  exact ⟨by simp [Used], by simp [Clear]⟩

lemma bit_from_later {i n e : ℕ} (hi : i < n) (hl : (n + 1) / 2 ≤ i)
    (he : e ∈ bits (a i)) : e ∉ bits (a n) :=
  fun h => clear_a n i hi hl e h he

/-- If a term is a singleton, this is its bit's first occurrence. -/
lemma singleton_first {k j : ℕ} (h : a k = power j) {i : ℕ} (hi : i < k) :
    j ∉ bits (a i) := by
  intro hm
  classical
  have hex : ∃ s, j ∈ bits (a s) := ⟨i,hm⟩
  obtain ⟨s, hs, hmin⟩ := Nat.findX hex
  have hsk : s < k := (le_of_not_gt (fun ht => hmin i ht hm)).trans_lt hi
  have hclear : Clear s ((s + 1) / 2) (power j) := by
    intro t ht _ e he
    rw [bits_power, mem_singleton] at he
    subst e
    exact hmin t ht
  have hnew : ¬ Used s (power j) := fun hu =>
    unused_a k (h ▸ used_mono hsk.le hu)
  have hle := (greedy s).2 (show power j ∈ _ from ⟨hnew,hclear⟩)
  have he : a s = power j := le_antisymm hle (power_le_of_bit hs)
  exact unused_a k (h ▸ ⟨s,hsk,he⟩)

lemma pair_comm (b c : ℕ) : pair b c = pair c b := Nat.add_comm _ _

lemma singleton_fresh {k j m : ℕ} (h : a k = power j) (hn : m ≤ 2*k+1)
    {e : ℕ} (hej : e ≠ j) : ¬ Used m (pair e j) := by
  rintro ⟨i, hi, hr⟩
  have hj : j ∈ bits (pair e j) := by
    rcases lt_or_gt_of_ne hej with he | he
    · simp [bits_pair he]
    · rw [pair_comm, bits_pair he]
      simp
  have hbit := hr ▸ hj
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · exact singleton_first h hlt hbit
  · rw [h] at hr
    have hp : 0 < power e := by positivity
    change power j = power e + power j at hr
    omega
  · exact bit_from_later hgt (by omega) (by simp [h]) hbit


end OMA.S_oeis_a354775

namespace OMA.S_oeis_a354775

open Finset

/-- The state just before index n, with the active window starting at l. -/
structure State (n l r : ℕ) (F : Finset ℕ) : Prop where
  bound : ∀ i < n, ∀ e ∈ bits (a i), e < r
  seen : ∀ e < r, Used n (power e)
  free : ∀ e, e ∈ F ↔ e < r ∧ ∀ i < n, l ≤ i → e ∉ bits (a i)

lemma State.fresh {n l r : ℕ} {F : Finset ℕ} (s : State n l r F) :
    ¬ Used n (power r) ∧ Clear n l (power r) := by
  constructor
  · rintro ⟨i,hi,he⟩
    have hbit : r ∈ bits (a i) := by simp [he]
    exact (s.bound i hi r hbit).false
  · intro i hi _ e he hm
    simp only [bits_power, mem_singleton] at he
    subst e
    exact (s.bound i hi r hm).false

lemma State.clear_iff {n l r m : ℕ} {F : Finset ℕ} (s : State n l r F)
    (h : ∀ e ∈ bits m, e < r) : Clear n l m ↔ bits m ⊆ F := by
  constructor
  · intro hl e he
    exact (s.free e).2 ⟨h e he, fun i hi hli => hl i hi hli e he⟩
  · intro hsub i hi hli e he
    exact (s.free e).1 (hsub he) |>.2 i hi hli

lemma State.select_power {n l r : ℕ} {F : Finset ℕ} (s : State n l r F)
    (hl : l = (n+1)/2) (hd : ∀ S ⊆ F, Used n (value S)) :
    a n = power r := by
  subst l
  have hle := (greedy n).2 s.fresh
  by_contra h
  have hbits := (s.clear_iff (fun _ => bits_lt (lt_of_le_of_ne hle h))).1 (clear_a n)
  exact unused_a n (by simpa using hd _ hbits)

lemma State.select_pair {n l r b c : ℕ} {F : Finset ℕ} (s : State n l r F)
    (hl : l = (n+1)/2) (hbc : b < c) (hb : b ∈ F) (hc : c ∈ F)
    (hn : ¬ Used n (pair b c))
    (hd : ∀ S ⊆ F, Used n (value S) ∨ pair b c ≤ value S) :
    a n = pair b c := by
  subst l
  have hs : bits (pair b c) ⊆ F := by
    rw [bits_pair hbc]
    simp [insert_subset_iff, hb, hc]
  have hclear : Clear n ((n+1)/2) (pair b c) :=
    (s.clear_iff (fun e hm => (s.free e).1 (hs hm) |>.1)).2 hs
  have hle := (greedy n).2 ⟨hn,hclear⟩
  by_contra h
  have hbits := (s.clear_iff (fun e he => by
    have hx := power_le_of_bit he
    have hc' := (s.free c).1 hc |>.1
    have hb' := (s.free b).1 hb |>.1
    have hpow : pair b c < power r := by
      have h₁ := power_strict hbc
      have h₂ := power_strict.monotone (show c + 1 ≤ r by omega)
      rw [show power (c+1) = power c * 2 from pow_succ _ _] at h₂
      dsimp [pair] at *
      omega
    exact bits_lt (hle.trans_lt hpow) he)).1 (clear_a n)
  rcases hd _ hbits with hu | huv
  · exact unused_a n (by simpa using hu)
  · exact h (le_antisymm hle (by simpa using huv))

lemma State.more_power {n l r : ℕ} {F : Finset ℕ} (s : State n l r F)
    (hl : l ≤ n) (ha : a n = power r) : State (n+1) l (r+1) F where
  bound := by
    intro i hi e he
    obtain hlt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact (s.bound i hlt e he).trans (Nat.lt_succ_self _)
    · rw [ha, bits_power, mem_singleton] at he
      omega
  seen := by
    intro e he
    obtain hlt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ he)
    · exact used_mono (Nat.le_succ _) (s.seen e hlt)
    · exact ⟨n, Nat.lt_succ_self _, ha⟩
  free := by
    intro e
    rw [s.free]
    constructor
    · rintro ⟨he,hf⟩
      refine ⟨by omega, fun i hi hli => ?_⟩
      obtain hlt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact hf i hlt hli
      · simpa [ha] using he.ne
    · rintro ⟨he,hf⟩
      have hne : e ≠ r := by
        simpa [ha] using hf n (Nat.lt_succ_self _) hl
      exact ⟨by omega, fun i hi => hf i (hi.trans (Nat.lt_succ_self _))⟩

lemma State.more_pair {n l r b c : ℕ} {F : Finset ℕ} (s : State n l r F)
    (hl : l ≤ n) (hab : b < c) (hb : b ∈ F) (hc : c ∈ F)
    (ha : a n = pair b c) : State (n+1) l r (F \ {b,c}) where
  bound := by
    intro i hi e he
    obtain hlt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact s.bound i hlt e he
    · simp only [ha, bits_pair hab, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (s.free e).1 hb |>.1
      · exact (s.free e).1 hc |>.1
  seen := fun e he => used_mono (Nat.le_succ _) (s.seen e he)
  free := by
    intro e
    rw [mem_sdiff, s.free]
    constructor
    · rintro ⟨⟨he,hf⟩,hp⟩
      refine ⟨he, fun i hi hli => ?_⟩
      obtain hlt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact hf i hlt hli
      · simpa only [ha, bits_pair hab] using hp
    · rintro ⟨he,hf⟩
      exact ⟨⟨he, fun i hi => hf i (hi.trans (Nat.lt_succ_self _))⟩,
        by simpa only [ha, bits_pair hab] using hf n (Nat.lt_succ_self _) hl⟩

lemma State.release {n l r : ℕ} {F : Finset ℕ} (s : State n l r F)
    (hn : n = 2*l+1) : State n (l+1) r (F ∪ bits (a l)) where
  bound := s.bound
  seen := s.seen
  free := by
    intro e
    rw [mem_union, s.free]
    constructor
    · rintro (⟨he,hf⟩ | hb)
      · exact ⟨he, fun i hi hli => hf i hi (by omega)⟩
      · exact ⟨s.bound l (by omega) e hb, fun i hi hli =>
          bit_from_later (by omega : l < i) (by omega) hb⟩
    · rintro ⟨he,hf⟩
      by_cases hb : e ∈ bits (a l)
      · exact Or.inr hb
      · refine Or.inl ⟨he, fun i hi hli => ?_⟩
        obtain rfl | hlt := eq_or_lt_of_le hli
        · exact hb
        · exact hf i hi hlt

end OMA.S_oeis_a354775

namespace OMA.S_oeis_a354775

open Finset

@[simp] lemma value_empty : value ∅ = 0 := by simp [value]
@[simp] lemma value_single (b : ℕ) : value {b} = power b := by simp [value]

lemma value_pair {b c : ℕ} (h : b ≠ c) : value {b,c} = pair b c := by
  simp [value, Finset.sum_insert, h]

lemma value_mono {S T : Finset ℕ} (h : S ⊆ T) : value S ≤ value T :=
  Finset.sum_le_sum_of_subset h

lemma powerset_single (b : ℕ) : ({b} : Finset ℕ).powerset = {∅} ∪ {{b}} := by
  simpa only [insert_empty_eq, powerset_empty, image_singleton] using
    powerset_insert (∅ : Finset ℕ) b

lemma subset_one {S : Finset ℕ} {b : ℕ} (h : S ⊆ {b}) :
    S = ∅ ∨ S = {b} := by
  simpa only [powerset_single, mem_union, mem_singleton] using (mem_powerset.mpr h)

lemma subset_two {S : Finset ℕ} {b c : ℕ} (h : S ⊆ {b,c}) :
    S = ∅ ∨ S = {b} ∨ S = {c} ∨ S = {b,c} := by
  have h' := mem_powerset.mpr h
  simp only [powerset_insert, powerset_single, image_union, image_singleton,
    insert_empty_eq, mem_union, mem_singleton] at h'
  tauto

lemma subset_three {S : Finset ℕ} {b c e : ℕ} (h : S ⊆ {b,c,e}) :
    S = ∅ ∨ S = {b} ∨ S = {c} ∨ S = {e} ∨
      S = {b,c} ∨ S = {b,e} ∨ S = {c,e} ∨ S = {b,c,e} := by
  have h' := mem_powerset.mpr h
  simp only [powerset_insert, powerset_single, image_union, image_singleton,
    insert_empty_eq, mem_union, mem_singleton] at h'
  tauto

lemma State.small_used {n l r : ℕ} {F : Finset ℕ} (s : State n l r F)
    (hn : 0 < n) {S : Finset ℕ} (hs : S ⊆ F) (hc : S.card ≤ 1) : Used n (value S) := by
  obtain ⟨e,he⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
  rcases subset_one he with rfl | rfl
  · simpa using used_zero hn
  · have he := (s.free e).1 (hs (mem_singleton_self _)) |>.1
    simpa using s.seen e he

lemma State.pair_only {n l r b c : ℕ} (s : State n l r {b,c}) (hn : 0 < n)
    (hl : l = (n+1)/2) (hbc : b < c) (hu : ¬ Used n (pair b c)) :
    a n = pair b c := by
  apply s.select_pair hl hbc (by simp) (by simp) hu
  intro S hs
  rcases subset_two hs with he | he | he | he
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inr (by simp [he, value_pair hbc.ne])

lemma State.pair_with_fresh {n l r b c e : ℕ} (s : State n l r {b,c,e}) (hn : 0 < n)
    (hl : l = (n+1)/2) (hbc : b < c) (hce : c < e)
    (hb : Used n (pair b c)) (hu : ¬ Used n (pair b e)) :
    a n = pair b e := by
  have hbe := hbc.trans hce
  apply s.select_pair hl hbe (by simp) (by simp) hu
  intro S hs
  rcases subset_three hs with he | he | he | he | he | he | he | he
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (by simpa [he, value_pair hbc.ne] using hb)
  · exact Or.inr (by simp [he, value_pair hbe.ne])
  · exact Or.inr (by simpa [he, value_pair hce.ne, pair] using power_strict.monotone hbc.le)
  · exact Or.inr (by
      rw [he, ← value_pair hbe.ne]
      exact value_mono (by simp [insert_subset_iff]))

lemma State.pair_ancestor {n l r g h i : ℕ} (s : State n l r {g,h,i}) (hn : 0 < n)
    (hl : l = (n+1)/2) (hgi : g < i) (hhi : h < i) (hgh : g ≠ h)
    (hb : Used n (pair g h)) (hc : Used n (pair h i)) (hu : ¬ Used n (pair g i)) :
    a n = pair g i := by
  apply s.select_pair hl hgi (by simp) (by simp) hu
  intro S hs
  rcases subset_three hs with he | he | he | he | he | he | he | he
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (s.small_used hn hs (by simp [he]))
  · exact Or.inl (by simpa [he, value_pair hgh] using hb)
  · exact Or.inr (by simp [he, value_pair hgi.ne])
  · exact Or.inl (by simpa [he, value_pair hhi.ne] using hc)
  · exact Or.inr (by
      rw [he, ← value_pair hgi.ne]
      exact value_mono (by simp [insert_subset_iff]))

lemma State.cycle_powers {k r : ℕ} {F : Finset ℕ} (s : State (2*k-1) k r F)
    (hk : 1 ≤ k) (hu : ∀ S ⊆ F, Used (2*k-1) (value S)) :
    a (2*k-1) = power r ∧ a (2*k) = power (r+1) ∧
      State (2*(k+1)-1) (k+1) (r+2) (F ∪ bits (a k)) := by
  have h₀ := s.select_power (by omega) hu
  have s₁ : State (2*k) k (r+1) F := by
    simpa only [show 2*k-1+1 = 2*k by omega] using s.more_power (by omega) h₀
  have h₁ := s₁.select_power (by omega) fun S hs => used_mono (by omega) (hu S hs)
  have s₂ := s₁.more_power (by omega) h₁
  refine ⟨h₀,h₁,?_⟩
  simpa only [show 2*(k+1)-1 = 2*k+1 by omega] using s₂.release rfl

lemma State.cycle_pair {k r b c : ℕ} {F : Finset ℕ} (s : State (2*k-1) k r F)
    (hk : 1 ≤ k) (hbc : b < c) (hb : b ∈ F) (hc : c ∈ F)
    (ha : a (2*k-1) = pair b c) (hs : (F \ {b,c}).card ≤ 1) :
    a (2*k) = power r ∧
      State (2*(k+1)-1) (k+1) (r+1) ((F \ {b,c}) ∪ bits (a k)) := by
  have s₁ : State (2*k) k r (F \ {b,c}) := by
    simpa only [show 2*k-1+1 = 2*k by omega] using s.more_pair (by omega) hbc hb hc ha
  have h₁ := s₁.select_power (by omega) fun S hS =>
    s₁.small_used (by omega) hS ((card_le_card hS).trans hs)
  refine ⟨h₁,?_⟩
  simpa only [show 2*(k+1)-1 = 2*k+1 by omega] using
    (s₁.more_power (by omega) h₁).release rfl

end OMA.S_oeis_a354775

namespace OMA.S_oeis_a354775

open Finset

def Adjacent (n : ℕ) : Prop := ∃ j : ℕ, a n = pair j (j+1)

lemma adjacent_pair {n b c : ℕ} (ha : a n = pair b c) (hbc : b < c) :
    Adjacent n ↔ b+1 = c := by
  constructor
  · rintro ⟨j,hj⟩
    rw [ha] at hj
    have hh := congrArg Nat.bitIndices hj
    rw [indices_pair hbc, indices_pair (Nat.lt_succ_self j)] at hh
    simp at hh
    omega
  · intro h
    exact ⟨b, by rwa [h]⟩

lemma not_adjacent_power {n j : ℕ} (ha : a n = power j) : ¬ Adjacent n := by
  rintro ⟨e,he⟩
  have hh := congrArg Nat.bitIndices (ha.symm.trans he)
  simp [indices_pair (Nat.lt_succ_self e)] at hh

def out (k : ℕ) : ℕ := 2*k-1

lemma out_add {k : ℕ} (hk : 0 < k) (d : ℕ) : out (k+d) = out k + 2*d := by
  unfold out
  omega

abbrev Window (k r : ℕ) (F : Finset ℕ) := State (out k) k r F

lemma Window.twoPowers {k r : ℕ} {F G : Finset ℕ} (w : Window k r F)
    (hk : 0 < k) (hu : ∀ S ⊆ F, Used (out k) (value S))
    (hG : F ∪ bits (a k) = G) :
    a (out k) = power r ∧ a (out k + 1) = power (r+1) ∧ Window (k+1) (r+2) G := by
  simpa only [Window, out, show 2*k-1+1 = 2*k by omega, hG] using w.cycle_powers hk hu

lemma Window.twoPowersSmall {k r : ℕ} {F G : Finset ℕ} (w : Window k r F)
    (hk : 0 < k) (hs : F.card ≤ 1) (hG : F ∪ bits (a k) = G) :
    a (out k) = power r ∧ a (out k+1) = power (r+1) ∧ Window (k+1) (r+2) G :=
  w.twoPowers hk (fun S hS => w.small_used (by unfold out; omega) hS
    ((card_le_card hS).trans hs)) hG

lemma Window.twoPowersUsed {k r b c : ℕ} {G : Finset ℕ} (w : Window k r {b,c})
    (hk : 0 < k) (hbc : b < c) (hu : Used (out k) (pair b c))
    (hG : {b,c} ∪ bits (a k) = G) :
    a (out k) = power r ∧ a (out k+1) = power (r+1) ∧ Window (k+1) (r+2) G := by
  apply w.twoPowers hk _ hG
  intro S hs
  rcases subset_two hs with he | he | he | he
  · exact w.small_used (by unfold out; omega) hs (by simp [he])
  · exact w.small_used (by unfold out; omega) hs (by simp [he])
  · exact w.small_used (by unfold out; omega) hs (by simp [he])
  · simpa [he, value_pair hbc.ne] using hu

lemma Window.consume {k r b c : ℕ} {F G H : Finset ℕ} (w : Window k r F)
    (hk : 0 < k) (hbc : b < c) (hb : b ∈ F) (hc : c ∈ F)
    (ha : a (out k) = pair b c) (hrest : F \ {b,c} = G)
    (hs : G.card ≤ 1) (hG : G ∪ bits (a k) = H) :
    a (out k + 1) = power r ∧ Window (k+1) (r+1) H := by
  have hh : (F \ {b,c}).card ≤ 1 := by rwa [hrest]
  simpa only [Window, out, show 2*k-1+1 = 2*k by omega, hrest, hG] using
    w.cycle_pair hk hbc hb hc ha hh

lemma Window.chooseTwo {k r b c : ℕ} (w : Window k r {b,c})
    (hk : 0 < k) (hbc : b < c) (hn : ¬ Used (out k) (pair b c)) :
    a (out k) = pair b c :=
  w.pair_only (by unfold out; omega) (by unfold out; omega) hbc hn

lemma Window.chooseFresh {k r b c e : ℕ} (w : Window k r {b,c,e})
    (hk : 0 < k) (hbc : b < c) (hce : c < e)
    (hu : Used (out k) (pair b c)) (hn : ¬ Used (out k) (pair b e)) :
    a (out k) = pair b e :=
  w.pair_with_fresh (by unfold out; omega) (by unfold out; omega) hbc hce hu hn

lemma Window.chooseAncestor {k r b c e : ℕ} (w : Window k r {b,c,e})
    (hk : 0 < k) (hbe : b < e) (hce : c < e) (hbc : b ≠ c)
    (hu : Used (out k) (pair b c)) (hv : Used (out k) (pair c e))
    (hn : ¬ Used (out k) (pair b e)) : a (out k) = pair b e :=
  w.pair_ancestor (by unfold out; omega) (by unfold out; omega) hbe hce hbc hu hv hn

/-- The six terms of a V or W atom. -/
structure AtomA (k j b c d e : ℕ) : Prop where
  b_lt_c : b < c
  c_lt_j : c < j
  d_lt_e : d < e
  e_lt_j : e < j+2
  v0 : a k = pair b c
  v1 : a (k+1) = power j
  v2 : a (k+2) = power (j+1)
  v3 : a (k+3) = power (j+2)
  v4 : a (k+4) = pair d e
  v5 : a (k+5) = power (j+3)

/-- The last six terms of XU and their ancestor condition. -/
structure AtomB (k j b c d e : ℕ) : Prop where
  b_lt_c : b < c
  c_lt_j : c < j
  d_lt_e : d < e
  e_lt_j : e < j
  c_gap_e : c+1 < e
  c_ne_d : c ≠ d
  v0 : a k = pair b c
  v1 : a (k+1) = power j
  v2 : a (k+2) = pair d e
  v3 : a (k+3) = power (j+1)
  v4 : a (k+4) = power (j+2)
  v5 : a (k+5) = power (j+3)
  ancestor : Used (k+6) (pair c d)
  missing : ¬ Used (k+6) (pair c e)

def HasA (k j : ℕ) : Prop := ∃ b c d e, AtomA k j b c d e
def HasB (k j : ℕ) : Prop := ∃ b c d e, AtomB k j b c d e

def Chunk (k j : ℕ) (p : Prop) : Prop :=
  HasA k j ∧ (p → HasB (k+6) (j+4)) ∧ (¬p → HasA (k+6) (j+4))

def Ready (k r : ℕ) (p : Prop) : Prop :=
  ∃ u v, u < v ∧ Window k r {u,v} ∧ ¬ Used (out k) (pair u v) ∧ (u+1 = v ↔ p)

def Marks (n count : ℕ) (p : Prop) : Prop :=
  ∀ s < count, Adjacent (n+s) ↔ s = 0 ∧ p

lemma AtomA.marks {n j b c d e : ℕ} (h : AtomA n j b c d e)
    (hgap : d+1 < e) {p : Prop} (hp : b+1 = c ↔ p) : Marks n 6 p := by
  have hw := adjacent_pair h.v0 h.b_lt_c
  have hm := adjacent_pair h.v4 h.d_lt_e
  have h1 := not_adjacent_power h.v1
  have h2 := not_adjacent_power h.v2
  have h3 := not_adjacent_power h.v3
  have h5 := not_adjacent_power h.v5
  intro s hs
  interval_cases s <;> simp_all
  all_goals omega

lemma AtomB.noMarks {n j b c d e : ℕ} (h : AtomB n j b c d e)
    (hbc : b+1 < c) (hde : d+1 < e) : Marks n 6 False := by
  have hw := adjacent_pair h.v0 h.b_lt_c
  have hm := adjacent_pair h.v2 h.d_lt_e
  have h1 := not_adjacent_power h.v1
  have h3 := not_adjacent_power h.v3
  have h4 := not_adjacent_power h.v4
  have h5 := not_adjacent_power h.v5
  intro s hs
  interval_cases s <;> simp_all
  all_goals omega

lemma marks_append {n : ℕ} {p : Prop} (h : Marks n 6 p) (h' : Marks (n+6) 6 False) :
    Marks n 12 p := by
  intro s hs
  by_cases hlt : s < 6
  · exact h s hlt
  · have he := h' (s-6) (by omega)
    rw [show n+6+(s-6) = n+s by omega] at he
    simpa [show s ≠ 0 by omega] using he

lemma used_at {n k m : ℕ} (hk : k < n) (ha : a k = m) : Used n m := ⟨k,hk,ha⟩

lemma Window.power_bound {k r d j : ℕ} {F : Finset ℕ} (s : Window k r F)
    (h : a d = power j) (hd : d < out k) : j < r :=
  s.bound d hd j (by simp [h])

lemma fresh_until_release {k n m v e : ℕ}
    (hkn : k < n) (hm : m ≤ 2*k+1)
    (he : e ∈ bits (a k)) (hv : e ∈ bits v)
    (hu : ¬ Used n v) : ¬ Used m v := by
  rintro ⟨i,hi,hval⟩
  by_cases hin : i < n
  · exact hu ⟨i,hin,hval⟩
  · exact bit_from_later (by omega : k < i) (by omega) he (hval ▸ hv)

/-- The first six output terms shared by the two local replacement rules. -/
lemma runThree {k j r b c : ℕ} {p : Prop}
    (hk : 5 ≤ k) (hw : Ready k r p) (hbc : b < c) (hcj : c < j)
    (h0 : a k = pair b c) (h1 : a (k+1) = power j) :
    HasA (out k) r ∧ Marks (out k) 6 p ∧
      Window (k+3) (r+4) ({c} ∪ bits (a (k+2))) := by
  obtain ⟨u,v,huv,w,hu,hp⟩ := hw
  have hv := (w.free v).1 (by simp) |>.1
  have hj := w.power_bound h1 (by unfold out; omega)
  have hbj : b < j := hbc.trans hcj
  have ha0 := w.chooseTwo (by omega) huv hu
  obtain ⟨ha1,w1⟩ := w.consume (G := ∅) (H := {b,c}) (by omega) huv (by simp) (by simp) ha0
    (by simp) (by simp) (by simp [h0, bits_pair hbc])
  obtain ⟨ha2,ha3,w2⟩ := w1.twoPowersUsed (G := {b,c,j}) (by omega) hbc
    (used_at (by unfold out; omega) h0)
    (by ext x; simp [h1])
  have w2' : Window (k+2) (r+3) {b,c,j} := by simpa [Nat.add_assoc] using w2
  have hf := singleton_fresh h1 (m := out (k+2)) (by unfold out; omega) hbj.ne
  have ha4 := w2'.chooseFresh (by omega) hbc hcj
    (used_at (by unfold out; omega) h0) hf
  obtain ⟨ha5,w3⟩ := w2'.consume (G := {c}) (by omega) hbj (by simp) (by simp) ha4
    (by ext x; simp; grind) (by simp) rfl
  have hist : AtomA (out k) r u v b j := by
    refine ⟨huv,hv,hbj,by omega,ha0,ha1,?_,?_,?_,?_⟩
    · simpa only [out_add (show 0 < k by omega), Nat.reduceMul] using ha2
    · simpa only [out_add (show 0 < k by omega), Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha3
    · simpa only [out_add (show 0 < k by omega), Nat.reduceMul] using ha4
    · simpa only [out_add (show 0 < k by omega), Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha5
  refine ⟨⟨u,v,b,j,hist⟩, hist.marks (by omega) hp, ?_⟩
  simpa [Nat.add_assoc] using w3

lemma not_used_succ {n v : ℕ} (hu : ¬ Used n v) (he : a n ≠ v) : ¬ Used (n+1) v := by
  rintro ⟨i,hi,ha⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
  · exact hu ⟨i,hlt,ha⟩
  · exact he ha

lemma power_ne_pair {j b c : ℕ} (hbc : b < c) : power j ≠ pair b c := by
  intro he
  have hh := congrArg Nat.bitIndices he
  simp [indices_pair hbc] at hh

lemma runA {k j r b c d e : ℕ} {p : Prop}
    (hk : 5 ≤ k) (w : Ready k r p) (h : AtomA k j b c d e) :
    Chunk (out k) r False ∧ Marks (out k) 12 p ∧ Ready (k+6) (r+8) False := by
  obtain ⟨first,hm,w3⟩ := runThree hk w h.b_lt_c h.c_lt_j h.v0 h.v1
  have hj : j < r := by
    obtain ⟨u,v,huv,w0,hu,hp⟩ := w
    exact w0.power_bound h.v1 (by unfold out; omega)
  have hce : c < j+1 := by have := h.c_lt_j; omega
  have hdj : d < j+2 := h.d_lt_e.trans h.e_lt_j
  have w3' : Window (k+3) (r+4) {c,j+1} := by
    rw [h.v2, bits_power] at w3
    simpa only [singleton_union] using w3
  have ha6 := w3'.chooseTwo (by omega) hce
    (singleton_fresh h.v2 (by unfold out; omega) hce.ne)
  obtain ⟨ha7,w4⟩ := w3'.consume (G := ∅) (H := {j+2}) (by omega) hce (by simp) (by simp)
    ha6 (by simp) (by simp) (by simp [h.v3])
  obtain ⟨ha8,ha9,w5⟩ := w4.twoPowersSmall (G := {d,e,j+2}) (by omega) (by simp)
    (by
      rw [show k+3+1 = k+4 by omega, h.v4, bits_pair h.d_lt_e]
      ext x
      simp only [mem_union, mem_singleton, mem_insert]
      tauto)
  have w5' : Window (k+5) (r+7) {d,e,j+2} := by simpa [Nat.add_assoc] using w5
  have hf₄ : ¬ Used (out (k+3+1)) (pair d (j+2)) :=
    singleton_fresh h.v3 (by unfold out; omega) hdj.ne
  have hf₅ : ¬ Used (out (k+5)) (pair d (j+2)) := by
    rw [show out (k+5) = out (k+3+1)+1+1 by unfold out; omega]
    exact not_used_succ (not_used_succ hf₄ (ha8 ▸ power_ne_pair hdj))
      (ha9 ▸ power_ne_pair hdj)
  have ha10 := w5'.chooseFresh (by omega) h.d_lt_e h.e_lt_j
    (used_at (by unfold out; omega) h.v4)
    hf₅
  obtain ⟨ha11,w6⟩ := w5'.consume (G := {e}) (H := {e,j+3}) (by omega) hdj
    (by simp) (by simp) ha10
    (by ext x; simp; have := h.d_lt_e; have := h.e_lt_j; grind)
    (by simp) (by rw [h.v5, bits_power]; ext x; simp)
  have ho := out_add (show 0 < k by omega)
  have hist : AtomA (out k+6) (r+4) c (j+1) d (j+2) := by
    refine ⟨hce,by omega,hdj,by omega,?_,?_,?_,?_,?_,?_⟩
    · simpa only [ho, Nat.reduceMul] using ha6
    · simpa only [ho, Nat.reduceMul] using ha7
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha8
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha9
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha10
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha11
  have hgap : e < j+3 := by have := h.e_lt_j; omega
  refine ⟨⟨first, False.elim, fun _ => ⟨c,j+1,d,j+2,hist⟩⟩,
    marks_append hm (hist.marks (by have := h.d_lt_e; have := h.e_lt_j; omega)
      (by simp [h.c_lt_j.ne])), e,j+3,hgap,?_,?_,?_⟩
  · simpa [Nat.add_assoc] using w6
  · exact singleton_fresh h.v5 (by unfold out; omega) hgap.ne
  · simp [h.e_lt_j.ne]

end OMA.S_oeis_a354775

namespace OMA.S_oeis_a354775

open Finset

lemma runB {k j r b c d e : ℕ} {p : Prop}
    (hk : 5 ≤ k) (w : Ready k r p) (h : AtomB k j b c d e) :
    Chunk (out k) r True ∧ Marks (out k) 12 p ∧ Ready (k+6) (r+8) True := by
  obtain ⟨first,hm,w3⟩ := runThree hk w h.b_lt_c h.c_lt_j h.v0 h.v1
  have hj : j < r := by
    obtain ⟨u,v,huv,w0,hu,hp⟩ := w
    exact w0.power_bound h.v1 (by unfold out; omega)
  have hce : c < e := by have := h.c_gap_e; omega
  have hdj : d < j+1 := by have := h.d_lt_e; have := h.e_lt_j; omega
  have hej : e < j+1 := by have := h.e_lt_j; omega
  have w3' : Window (k+3) (r+4) {c,d,e} := by
    rw [h.v2, bits_pair h.d_lt_e] at w3
    simpa only [singleton_union] using w3
  have hnew : ¬ Used (out (k+3)) (pair c e) :=
    fresh_until_release (k := k+2) (e := e) (by omega)
      (by unfold out; omega)
      (by simp [h.v2, bits_pair h.d_lt_e]) (by simp [bits_pair hce]) h.missing
  have ha6 := w3'.chooseAncestor (by omega) hce h.d_lt_e h.c_ne_d
    (used_mono (by unfold out; omega) h.ancestor)
    (used_at (by unfold out; omega) h.v2) hnew
  obtain ⟨ha7,w4⟩ := w3'.consume (G := {d}) (H := {d,j+1}) (by omega) hce
    (by simp) (by simp) ha6
    (by ext x; simp; have := h.c_ne_d; have := h.d_lt_e; grind)
    (by simp) (by rw [h.v3, bits_power]; ext x; simp)
  have w4' : Window (k+4) (r+5) {d,j+1} := by simpa [Nat.add_assoc] using w4
  have ha8 := w4'.chooseTwo (by omega) hdj
    (singleton_fresh h.v3 (by unfold out; omega) hdj.ne)
  obtain ⟨ha9,w5⟩ := w4'.consume (G := ∅) (H := {j+2}) (by omega) hdj (by simp) (by simp)
    ha8 (by simp) (by simp) (by simp [h.v4])
  obtain ⟨ha10,ha11,w6⟩ := w5.twoPowersSmall (G := {j+2,j+3}) (by omega) (by simp)
    (by rw [show k+4+1 = k+5 by omega, h.v5, bits_power]; ext x; simp)
  have hu₀ : ¬ Used (out (k+4)) (pair e (j+1)) :=
    singleton_fresh h.v3 (by unfold out; omega) hej.ne
  have hu₁ : ¬ Used (out (k+4)+1) (pair e (j+1)) := by
    apply not_used_succ hu₀
    rw [ha8]
    unfold pair
    have := power_strict h.d_lt_e
    omega
  have hu₂ : ¬ Used (out k+6+6) (pair e (j+1)) :=
    fresh_until_release (k := out (k+4)) (e := j+1) (by omega)
      (by unfold out; omega)
      (by simp [ha8, bits_pair hdj]) (by simp [bits_pair hej]) hu₁
  have ho := out_add (show 0 < k by omega)
  have hist : AtomB (out k+6) (r+4) c e d (j+1) := by
    refine ⟨hce,by have := h.e_lt_j; omega,hdj,by omega,by have := h.e_lt_j; omega,
      h.d_lt_e.ne.symm,?_,?_,?_,?_,?_,?_,?_,hu₂⟩
    · simpa only [ho, Nat.reduceMul] using ha6
    · simpa only [ho, Nat.reduceMul] using ha7
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha8
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha9
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha10
    · simpa only [ho, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] using ha11
    · rw [pair_comm e d]
      exact used_at (by unfold out; omega) h.v2
  refine ⟨⟨first,fun _ => ⟨c,e,d,j+1,hist⟩,fun hn => (hn trivial).elim⟩,
    marks_append hm (hist.noMarks h.c_gap_e (by have := h.d_lt_e; have := h.e_lt_j; omega)),
    j+2,j+3,by omega,?_,?_,by simp [Nat.add_assoc]⟩
  · simpa [Nat.add_assoc] using w6
  · exact singleton_fresh h.v5 (by unfold out; omega) (by omega)

lemma runChunk {k j r : ℕ} {p q : Prop}
    (hk : 5 ≤ k) (w : Ready k r p) (h : Chunk k j q) :
    Chunk (out k) r False ∧ Marks (out k) 12 p ∧
    Chunk (out k+12) (r+8) q ∧ Marks (out k+12) 12 False ∧ Ready (k+12) (r+16) q := by
  obtain ⟨b,c,d,e,first⟩ := h.1
  obtain ⟨h₁,m₁,w₆⟩ := runA hk w first
  refine ⟨h₁,m₁,?_⟩
  have ho : out (k+6) = out k+12 := out_add (by omega) 6
  by_cases hq : q
  · obtain ⟨b',c',d',e',next⟩ := h.2.1 hq
    obtain ⟨h₂,m₂,w₁₂⟩ := runB (by omega) w₆ next
    simpa only [ho, Nat.add_assoc, Nat.reduceAdd, hq] using
      (show Chunk (out (k+6)) (r+8) True ∧ Marks (out (k+6)) 12 False ∧
        Ready (k+6+6) (r+8+8) True from ⟨h₂,m₂,w₁₂⟩)
  · obtain ⟨b',c',d',e',next⟩ := h.2.2 hq
    obtain ⟨h₂,m₂,w₁₂⟩ := runA (by omega) w₆ next
    simpa only [ho, Nat.add_assoc, Nat.reduceAdd, hq] using
      (show Chunk (out (k+6)) (r+8) False ∧ Marks (out (k+6)) 12 False ∧
        Ready (k+6+6) (r+8+8) False from ⟨h₂,m₂,w₁₂⟩)

end OMA.S_oeis_a354775

namespace OMA.S_oeis_a354775

open Finset

/-- The 97 terms used to start the doubling argument. -/
def prefixValues : List ℕ := [
  0, 1, 2, 4, 8, 3, 16, 32,
  64, 12, 128, 256, 512, 17, 1024, 34,
  2048, 4096, 8192, 68, 16384, 136, 32768, 65536,
  131072, 768, 262144, 524288, 1048576, 1025, 2097152, 18,
  4194304, 2080, 8388608, 16777216, 33554432, 12288, 67108864, 134217728,
  268435456, 16388, 536870912, 72, 1073741824, 32896, 2147483648, 4294967296,
  8589934592, 196608, 17179869184, 34359738368, 68719476736, 262400, 137438953472, 524800,
  274877906944, 549755813888, 1099511627776, 1048577, 2199023255552, 2098176, 4398046511104, 8796093022208,
  17592186044416, 4194306, 35184372088832, 48, 70368744177664, 8390656, 140737488355328, 281474976710656,
  562949953421312, 50331648, 1125899906842624, 2251799813685248, 4503599627370496, 67112960, 9007199254740992, 134225920,
  18014398509481984, 36028797018963968, 72057594037927936, 268435460, 144115188075855872, 536887296, 288230376151711744, 576460752303423488,
  1152921504606846976, 1073741832, 2305843009213693952, 192, 4611686018427387904, 2147516416, 9223372036854775808, 18446744073709551616,
  36893488147419103232]

def ref (n : ℕ) : ℕ := prefixValues.getD n 0

def refClear (n l e : ℕ) : Prop :=
  ∀ i : Fin n, l ≤ i.val → (ref i.val).testBit e = false

/-- The OR of the reference terms in the active window. -/
def windowMask (l : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => if l ≤ i then ref i ||| windowMask l is else windowMask l is

lemma windowMask_clear (l e : ℕ) (indices : List ℕ) :
    (windowMask l indices).testBit e = false ↔
      ∀ i ∈ indices, l ≤ i → (ref i).testBit e = false := by
  induction indices with
  | nil => simp [windowMask]
  | cons i is ih =>
    by_cases h : l ≤ i
    · simp [windowMask, h, Bool.or_eq_false_iff, ih]
    · simp [windowMask, h, ih]

def refFree (n l r : ℕ) : Finset ℕ :=
  let mask := windowMask l (List.range n)
  (range r).filter (fun e => mask.testBit e = false)

lemma mem_refFree {n l r e : ℕ} :
    e ∈ refFree n l r ↔ e < r ∧ refClear n l e := by
  rw [refFree, mem_filter, mem_range, windowMask_clear]
  refine and_congr_right fun _ => ?_
  simp only [refClear, List.mem_range]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i,hi⟩⟩

def refUsed (n m : ℕ) : Prop := ∃ i : Fin n, ref i.val = m

instance (n m : ℕ) : Decidable (refUsed n m) := by
  unfold refUsed
  infer_instance

def validRow (n : ℕ) : Prop :=
  ¬ refUsed n (ref n) ∧
  (∀ i : Fin n, (n+1)/2 ≤ i.val → ref n &&& ref i.val = 0) ∧
  (∀ S ∈ (refFree n ((n+1)/2) ((ref n).log2 + 1)).powerset,
    ref n ≤ value S ∨ refUsed n (value S))

instance (n : ℕ) : Decidable (validRow n) := by
  unfold validRow
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_first_rows : ∀ j : Fin 8, validRow j.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_8 : ∀ j : Fin 8, validRow (8 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_16 : ∀ j : Fin 8, validRow (16 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_24 : ∀ j : Fin 8, validRow (24 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_32 : ∀ j : Fin 8, validRow (32 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_40 : ∀ j : Fin 8, validRow (40 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_48 : ∀ j : Fin 8, validRow (48 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_56 : ∀ j : Fin 8, validRow (56 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_64 : ∀ j : Fin 8, validRow (64 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_72 : ∀ j : Fin 8, validRow (72 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_80 : ∀ j : Fin 8, validRow (80 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_88 : ∀ j : Fin 8, validRow (88 + j.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma valid_rows_96 : ∀ j : Fin 1, validRow (96 + j.val) := by decide +kernel

lemma all_valid_rows {n : ℕ} (hn : n < 97) : validRow n := by

  by_cases h₀ : n < 8
  · exact valid_first_rows ⟨n,h₀⟩

  by_cases h8 : n < 16
  · simpa only [show 8 + (n - 8) = n by omega] using
      valid_rows_8 ⟨n-8,by omega⟩

  by_cases h16 : n < 24
  · simpa only [show 16 + (n - 16) = n by omega] using
      valid_rows_16 ⟨n-16,by omega⟩

  by_cases h24 : n < 32
  · simpa only [show 24 + (n - 24) = n by omega] using
      valid_rows_24 ⟨n-24,by omega⟩

  by_cases h32 : n < 40
  · simpa only [show 32 + (n - 32) = n by omega] using
      valid_rows_32 ⟨n-32,by omega⟩

  by_cases h40 : n < 48
  · simpa only [show 40 + (n - 40) = n by omega] using
      valid_rows_40 ⟨n-40,by omega⟩

  by_cases h48 : n < 56
  · simpa only [show 48 + (n - 48) = n by omega] using
      valid_rows_48 ⟨n-48,by omega⟩

  by_cases h56 : n < 64
  · simpa only [show 56 + (n - 56) = n by omega] using
      valid_rows_56 ⟨n-56,by omega⟩

  by_cases h64 : n < 72
  · simpa only [show 64 + (n - 64) = n by omega] using
      valid_rows_64 ⟨n-64,by omega⟩

  by_cases h72 : n < 80
  · simpa only [show 72 + (n - 72) = n by omega] using
      valid_rows_72 ⟨n-72,by omega⟩

  by_cases h80 : n < 88
  · simpa only [show 80 + (n - 80) = n by omega] using
      valid_rows_80 ⟨n-80,by omega⟩

  by_cases h88 : n < 96
  · simpa only [show 88 + (n - 88) = n by omega] using
      valid_rows_88 ⟨n-88,by omega⟩

  simpa only [show 96 + (n - 96) = n by omega] using
    valid_rows_96 ⟨n-96,by omega⟩

lemma a_eq_ref_of_row {n : ℕ} (hrow : validRow n)
    (hind : ∀ i < n, a i = ref i) : a n = ref n := by
  have hle : a n ≤ ref n := (greedy n).2 ⟨?_,?_⟩
  · by_contra hn
    have hlt := lt_of_le_of_ne hle hn
    have ht : a n < power ((ref n).log2 + 1) :=
      hlt.trans (Nat.lt_log2_self)
    have hs : bits (a n) ∈ (refFree n ((n+1)/2) ((ref n).log2 + 1)).powerset := by
      apply mem_powerset.mpr
      intro e he
      refine mem_refFree.mpr ⟨bits_lt ht he, fun i hli => ?_⟩
      have hc := clear_a n i.val i.isLt hli e he
      rwa [hind i.val i.isLt, bits, List.mem_toFinset, Nat.mem_bitIndices,
        Bool.not_eq_true] at hc
    rcases hrow.2.2 _ hs with hu | ⟨i,hi⟩
    · rw [value_bits] at hu
      exact (not_le_of_gt hlt) hu
    · exact unused_a n ⟨i.val, i.isLt, (hind i.val i.isLt).trans (hi.trans (value_bits _))⟩
  · rintro ⟨i,hi,he⟩
    exact hrow.1 ⟨⟨i,hi⟩,(hind i hi).symm.trans he⟩
  · intro i hi hl
    rw [hind i hi]
    exact no_common_bits.mp (hrow.2.1 ⟨i,hi⟩ hl)

lemma a_eq_ref {n : ℕ} (hn : n < 97) : a n = ref n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact a_eq_ref_of_row (all_valid_rows hn) (fun i hi => ih i hi (hi.trans hn))

end OMA.S_oeis_a354775

namespace OMA.S_oeis_a354775

open Finset

def Special (t : ℕ) : Prop := ∃ j, t+1 = 3*power j ∨ t+1 = 4*power j

lemma special_even {t : ℕ} (ht : 2 ≤ t) : ¬ Special (2*t) := by
  rintro ⟨j,hj⟩
  cases j with
  | zero => norm_num at hj; omega
  | succ j =>
    rw [show power (j+1) = power j * 2 from pow_succ _ _] at hj
    omega

lemma special_odd (t : ℕ) (ht : 2 ≤ t) : Special (2*t+1) ↔ Special t := by
  constructor
  · rintro ⟨j,hj | hj⟩
    · cases j with
      | zero => norm_num at hj; omega
      | succ j =>
        refine ⟨j,Or.inl ?_⟩
        rw [show power (j+1) = power j * 2 from pow_succ _ _] at hj
        omega
    · cases j with
      | zero => norm_num at hj; omega
      | succ j =>
        refine ⟨j,Or.inr ?_⟩
        rw [show power (j+1) = power j * 2 from pow_succ _ _] at hj
        omega
  · rintro ⟨j,hj | hj⟩
    · refine ⟨j+1,Or.inl ?_⟩
      rw [show power (j+1) = power j * 2 from pow_succ _ _]
      omega
    · refine ⟨j+1,Or.inr ?_⟩
      rw [show power (j+1) = power j * 2 from pow_succ _ _]
      omega

lemma special_three : Special 3 := ⟨0, Or.inr (by decide)⟩

lemma ref_value {n m : ℕ} (hn : n < 97) (h : ref n = m) : a n = m :=
  (a_eq_ref hn).trans h

lemma not_used_ref {n m : ℕ} (hn : n ≤ 97) (h : ¬ refUsed n m) : ¬ Used n m := by
  rintro ⟨i,hi,he⟩
  exact h ⟨⟨i,hi⟩,(a_eq_ref (hi.trans_le hn)).symm.trans he⟩

lemma initial_atom_49 : AtomA 49 34 16 17 8 18 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)

lemma initial_atom_55 : AtomA 55 38 9 19 0 20 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)

lemma initial_atom_61 : AtomA 61 42 10 21 1 22 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)

lemma initial_atom_67 : AtomB 67 46 4 5 11 23 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact used_at (k := 33) (by decide) (ref_value (by decide) (by decide))
  · exact not_used_ref (by decide) (by decide +kernel)

lemma initial_atom_73 : AtomA 73 50 24 25 12 26 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)

lemma initial_atom_79 : AtomA 79 54 13 27 2 28 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)

lemma initial_atom_85 : AtomA 85 58 14 29 3 30 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)

lemma initial_atom_91 : AtomB 91 62 6 7 15 31 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact ref_value (by decide) (by decide)
  · exact used_at (k := 45) (by decide) (ref_value (by decide) (by decide))
  · exact not_used_ref (by decide) (by decide +kernel)

lemma initial_chunk {t : ℕ} (ht : 4 ≤ t) (hlt : t < 8) :
    Chunk (12*t+1) (8*t+2) (Special t) := by
  interval_cases t
  · have hn : ¬ Special 4 := special_even (t := 2) (by decide)
    exact ⟨⟨16,17,8,18,initial_atom_49⟩, fun h => (hn h).elim, fun _ => ⟨9,19,0,20,initial_atom_55⟩⟩
  · have hp : Special 5 := ⟨1,Or.inl (by decide)⟩
    exact ⟨⟨10,21,1,22,initial_atom_61⟩, fun _ => ⟨4,5,11,23,initial_atom_67⟩, fun h => (h hp).elim⟩
  · have hn : ¬ Special 6 := special_even (t := 3) (by decide)
    exact ⟨⟨24,25,12,26,initial_atom_73⟩, fun h => (hn h).elim, fun _ => ⟨13,27,2,28,initial_atom_79⟩⟩
  · have hp : Special 7 := ⟨1,Or.inr (by decide)⟩
    exact ⟨⟨14,29,3,30,initial_atom_85⟩, fun _ => ⟨6,7,15,31,initial_atom_91⟩, fun h => (h hp).elim⟩

def singletonIndices : List ℕ := [
  1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 20, 22,
  23, 24, 26, 27, 28, 30, 32, 34, 35, 36, 38, 39, 40, 42, 44, 46,
  47, 48, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 66, 68, 70,
  71, 72, 74, 75, 76, 78, 80, 81, 82, 84, 86, 87, 88, 90, 92, 94,
  95, 96]

set_option maxRecDepth 10000 in
lemma initial_seen_cert : ∀ j : Fin 66,
    singletonIndices.getD j.val 0 < 97 ∧
      ref (singletonIndices.getD j.val 0) = power j.val := by decide +kernel

set_option maxRecDepth 10000 in
lemma initial_bound_cert : ∀ i : Fin 97, ref i.val < power 66 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma initial_free_cert : refFree 97 49 66 = {32,33} := by decide +kernel

lemma initial_state : State 97 49 66 {32,33} where
  bound := by
    intro i hi e he
    have hm : a i < power 66 := by
      rw [a_eq_ref hi]
      exact initial_bound_cert ⟨i,hi⟩
    exact bits_lt hm he
  seen := by
    intro e he
    obtain ⟨hi,hv⟩ := initial_seen_cert ⟨e,he⟩
    exact used_at hi (ref_value hi hv)
  free := by
    intro e
    rw [← initial_free_cert, mem_refFree, refClear]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h i hi hl
      have hb := h ⟨i,hi⟩ hl
      simp [a_eq_ref hi, bits, hb]
    · intro h i hl
      simpa [a_eq_ref i.isLt, bits, Bool.not_eq_true] using h i.val i.isLt hl

lemma initial_ready : Ready 49 66 (Special 3) := by
  refine ⟨32,33,by decide,initial_state,not_used_ref (by decide) (by decide +kernel),?_⟩
  exact iff_of_true (by decide) special_three

end OMA.S_oeis_a354775

namespace OMA.S_oeis_a354775

/-- Reading chunk t emits two more chunks and leaves the window for reading chunk t+1. -/
def Doubled (t : ℕ) : Prop :=
  Chunk (24*t+1) (16*t+2) False ∧ Marks (24*t+1) 12 (Special (t-1)) ∧
  Chunk (24*t+13) (16*t+10) (Special t) ∧ Marks (24*t+13) 12 False ∧
  Ready (12*(t+1)+1) (16*(t+1)+2) (Special t)

lemma doubled {t : ℕ} (ht : 4 ≤ t) : Doubled t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hc : Chunk (12*t+1) (8*t+2) (Special t) := by
      by_cases hsmall : t < 8
      · exact initial_chunk ht hsmall
      · let u := t/2
        have hu : 4 ≤ u := by dsimp [u]; omega
        have hlt : u < t := by dsimp [u]; omega
        have hist := ih u hlt hu
        by_cases hEven : t%2 = 0
        · have he : t = 2*u := by dsimp [u]; omega
          rw [he]
          simpa only [special_even (by omega : 2 ≤ u),
            show 12*(2*u)+1 = 24*u+1 by omega, show 8*(2*u)+2 = 16*u+2 by omega] using hist.1
        · have he : t = 2*u+1 := by dsimp [u]; omega
          rw [he, special_odd u (by omega)]
          simpa only [show 12*(2*u+1)+1 = 24*u+13 by omega,
            show 8*(2*u+1)+2 = 16*u+10 by omega] using hist.2.2.1
    have hw : Ready (12*t+1) (16*t+2) (Special (t-1)) := by
      by_cases he : t = 4
      · subst t
        exact initial_ready
      · have hist := (ih (t-1) (by omega) (by omega)).2.2.2.2
        simpa only [show t-1+1 = t by omega] using hist
    have localRule := runChunk (by omega) hw hc
    simpa only [Doubled, show out (12*t+1) = 24*t+1 by unfold out; omega,
      show 24*t+1+12 = 24*t+13 by omega, show 16*t+2+8 = 16*t+10 by omega,
      show 12*t+1+12 = 12*(t+1)+1 by omega, show 16*t+2+16 = 16*(t+1)+2 by omega]
      using localRule

def Tail (n : ℕ) : Prop :=
  ∃ j, n = 96*power j+1 ∨ n = 144*power j+1

lemma adjacent_large {n : ℕ} (hn : 97 ≤ n) : Adjacent n ↔ Tail n := by
  let t := (n-1)/24
  let s := (n-1)%24
  have ht : 4 ≤ t := by dsimp [t]; omega
  have hs : s < 24 := Nat.mod_lt _ (by decide)
  have he : n = 24*t+1+s := by dsimp [t,s]; omega
  have hmark : Adjacent n ↔ s = 0 ∧ Special (t-1) := by
    have hist := doubled ht
    by_cases h : s < 12
    · rw [he]
      exact hist.2.1 s h
    · have hh := hist.2.2.2.1 (s-12) (by omega)
      rw [show 24*t+13+(s-12) = n by omega] at hh
      simpa [show s ≠ 0 by omega] using hh
  rw [hmark]
  constructor
  · rintro ⟨hz,j,hj | hj⟩
    · cases j with
      | zero => norm_num at hj; omega
      | succ j =>
        refine ⟨j,Or.inr ?_⟩
        rw [show power (j+1) = power j * 2 from pow_succ _ _] at hj
        omega
    · exact ⟨j, Or.inl (by omega)⟩
  · rintro ⟨j,hj | hj⟩
    · exact ⟨by omega, j, Or.inr (by omega)⟩
    · refine ⟨by omega, j+1, Or.inl ?_⟩
      rw [show power (j+1) = power j * 2 from pow_succ _ _]
      omega

def consecutive (m : ℕ) : Bool :=
  match m.bitIndices with
  | [b,c] => c == b+1
  | _ => false

lemma adjacent_iff_consecutive (n : ℕ) : Adjacent n ↔ consecutive (a n) = true := by
  constructor
  · rintro ⟨j,hj⟩
    simp [consecutive, hj, indices_pair (Nat.lt_succ_self j)]
  · intro h
    unfold consecutive at h
    split at h
    next b c hh =>
      have he : c = b+1 := by simpa using h
      refine ⟨b,?_⟩
      have hv := Nat.sum_map_two_pow_bitIndices (a n)
      rw [hh,he] at hv
      simpa [pair] using hv.symm
    next => contradiction

def initialHits : List ℕ := [5,9,25,37,49,67,73,91]

set_option maxRecDepth 10000 in
lemma initial_hits_cert : ∀ i : Fin 97,
    consecutive (ref i.val) = true ↔ i.val ∈ initialHits := by decide +kernel

lemma adjacent_small {n : ℕ} (hn : n < 97) : Adjacent n ↔ n ∈ initialHits := by
  rw [adjacent_iff_consecutive, a_eq_ref hn]
  exact initial_hits_cert ⟨n,hn⟩

def enumeration (i : ℕ) : ℕ :=
  if i < 8 then initialHits.getD i 0
  else (if i%2 = 0 then 96 else 144)*power ((i-8)/2)+1

lemma enum_even (j : ℕ) : enumeration (8+2*j) = 96*power j+1 := by
  simp [enumeration, show ¬8+2*j < 8 by omega, show (8+2*j)%2 = 0 by omega]

lemma enum_odd (j : ℕ) : enumeration (9+2*j) = 144*power j+1 := by
  simp [enumeration, show ¬9+2*j < 8 by omega, show (9+2*j-8)/2 = j by omega]

lemma enum_strictMono : StrictMono enumeration := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hi : i < 8
  · interval_cases i <;> decide
  · let j := (i-8)/2
    have hp : 0 < power j := by positivity
    by_cases he : i%2 = 0
    · have he₀ : i = 8+2*j := by dsimp [j]; omega
      rw [he₀, show 8+2*j+1 = 9+2*j by omega, enum_even, enum_odd]
      omega
    · have he₀ : i = 9+2*j := by dsimp [j]; omega
      rw [he₀, show 9+2*j+1 = 8+2*(j+1) by omega, enum_odd, enum_even,
        show power (j+1) = power j*2 from pow_succ _ _]
      omega

lemma enumeration_adjacent (i : ℕ) : Adjacent (enumeration i) := by
  by_cases hi : i < 8
  · have hh : enumeration i < 97 ∧ enumeration i ∈ initialHits := by
      interval_cases i <;> decide
    exact (adjacent_small hh.1).2 hh.2
  · let j := (i-8)/2
    have hp : 1 ≤ power j := Nat.succ_le_of_lt (by positivity)
    by_cases he : i%2 = 0
    · have h := enum_even j
      rw [show i = 8+2*j by dsimp [j]; omega, h]
      exact (adjacent_large (by omega)).2 ⟨j, Or.inl rfl⟩
    · have h := enum_odd j
      rw [show i = 9+2*j by dsimp [j]; omega, h]
      exact (adjacent_large (by omega)).2 ⟨j, Or.inr rfl⟩

lemma range_enumeration {n : ℕ} : n ∈ Set.range enumeration ↔ Adjacent n := by
  constructor
  · rintro ⟨i,rfl⟩
    exact enumeration_adjacent i
  · intro hn
    by_cases hs : n < 97
    · have hh := (adjacent_small hs).mp hn
      simp [initialHits] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0,by decide⟩
      · exact ⟨1,by decide⟩
      · exact ⟨2,by decide⟩
      · exact ⟨3,by decide⟩
      · exact ⟨4,by decide⟩
      · exact ⟨5,by decide⟩
      · exact ⟨6,by decide⟩
      · exact ⟨7,by decide⟩
    · rcases (adjacent_large (by omega)).mp hn with ⟨j,hj | hj⟩
      · exact ⟨8+2*j, (enum_even j).trans hj.symm⟩
      · exact ⟨9+2*j, (enum_odd j).trans hj.symm⟩

lemma positions_eq_enumeration (j : ℕ) : positions j = enumeration j := by
  have hset : Set.range enumeration = Set.ofPred Adjacent := Set.ext fun _ => range_enumeration
  have hinf : (Set.ofPred Adjacent).Infinite := by
    rw [← hset]
    exact Set.infinite_range_of_injective enum_strictMono.injective
  have hh := Nat.nth_comp_of_strictMono (p := Adjacent) (n := j) enum_strictMono
    (fun _ h => range_enumeration.mpr h) (fun hf => (hinf hf).elim)
  have hall : (fun i => Adjacent (enumeration i)) = fun _ => True :=
    funext fun i => propext (iff_true_intro (enumeration_adjacent i))
  rw [hall, Nat.nth_true] at hh
  exact hh.symm

theorem differences_proof (j : ℕ) :
    difference (8 + 2 * j) = 48 * 2 ^ j ∧
    difference (9 + 2 * j) = 48 * 2 ^ j := by
  simp only [difference, positions_eq_enumeration, show 8+2*j+1 = 9+2*j by omega,
    show 9+2*j+1 = 8+2*(j+1) by omega, enum_even, enum_odd,
    show power (j+1) = power j*2 from pow_succ _ _]
  change (144*power j+1)-(96*power j+1) = 48*power j ∧
    (96*(power j*2)+1)-(144*power j+1) = 48*power j
  omega

end OMA.S_oeis_a354775

theorem OMA.solution : type_of% @OMA.S_oeis_a354775.main :=
  OMA.S_oeis_a354775.differences_proof
