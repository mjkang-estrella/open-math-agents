import OMAStatements.S_mo_53505

namespace OMA.X_mo_53505

open OMA.S_mo_53505

lemma iter {f : ℕ → ZMod 2} {m : ℕ} (hf : ∀ n, f (n + m) = f n) :
    ∀ j n, f (n + j * m) = f n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro n
    rw [Nat.succ_mul, ← add_assoc, hf, ih]

/-- The indicator of the powers of two. -/
noncomputable def h : ℕ → ZMod 2 := Set.indicator (Set.range (fun k : ℕ => 2 ^ k)) 1

lemma not_pow {k m : ℕ} (hm : 1 ≤ m) (hk : m < 2 ^ k) : 2 ^ k + m ∉ Set.range (fun j : ℕ => 2 ^ j) := by
  rintro ⟨j, hj⟩
  simp only at hj
  have h1 : 2 ^ k < 2 ^ j := by omega
  have h2 : 2 ^ j < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [Nat.pow_lt_pow_iff_right (by norm_num)] at h1 h2
  omega

lemma h_pow (k : ℕ) : h (2 ^ k) = 1 := by
  simp [h]

lemma h_not {k m : ℕ} (hm : 1 ≤ m) (hk : m < 2 ^ k) : h (2 ^ k + m) = 0 :=
  Set.indicator_of_notMem (not_pow hm hk) _

/-- If `h` agrees with an `m`-periodic sequence from `N` on, contradiction. -/
lemma h_not_eventually_periodic (y : ℕ → ZMod 2) (m N : ℕ) (hm : 1 ≤ m)
    (hy : ∀ n, y (n + m) = y n) (hh : ∀ n, N ≤ n → h n = y n) : False := by
  obtain ⟨k, hk⟩ : ∃ k, m + N < 2 ^ k := ⟨m + N, Nat.lt_two_pow_self⟩
  have e1 := hh (2 ^ k) (by omega)
  have e2 := hh (2 ^ k + m) (by omega)
  rw [h_pow] at e1
  rw [h_not hm (by omega), hy] at e2
  rw [← e2] at e1
  exact absurd e1 (by decide)

/-- The periodic sequences form a subgroup. -/
def P : AddSubgroup (ℕ → ZMod 2) where
  carrier := periodic
  add_mem' := by
    rintro f g ⟨m, hm, hf⟩ ⟨m', hm', hg⟩
    refine ⟨m * m', Nat.one_le_iff_ne_zero.mpr (by positivity), fun n => ?_⟩
    show f (n + m * m') + g (n + m * m') = f n + g n
    rw [iter hg m n, mul_comm, iter hf m' n]
  zero_mem' := ⟨1, le_rfl, fun n => rfl⟩
  neg_mem' := by
    rintro f ⟨m, hm, hf⟩
    exact ⟨m, hm, fun n => by simp [hf]⟩

end OMA.X_mo_53505

open OMA.X_mo_53505 in
theorem OMA.solution : type_of% @OMA.S_mo_53505.main := by
  have part1 : ∀ f ∈ OMA.S_mo_53505.periodic, f ∈ OMA.S_mo_53505.finSupp → f = 0 := by
    rintro f ⟨m, hm, hf⟩ ⟨N, hN⟩
    funext n
    rw [← iter hf N n]
    exact hN _ (by nlinarith)
  refine ⟨part1, P ⊔ AddSubgroup.zmultiples h, ?_, ?_, ?_⟩
  · intro f hf
    exact AddSubgroup.mem_sup_left (show f ∈ P from hf)
  · refine ⟨h, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples h), ?_⟩
    rintro ⟨m, hm, hf⟩
    exact h_not_eventually_periodic h m 0 hm hf (fun n _ => rfl)
  · intro f hf hfin
    rw [AddSubgroup.mem_sup] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := hf
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    obtain ⟨m, hm, hper⟩ := hy
    have hz' : ∀ n, (k • h) n = (k : ZMod 2) * h n := fun n => by simp [zsmul_eq_mul]
    have hc : (k : ZMod 2) = 0 ∨ (k : ZMod 2) = 1 := by
      generalize (k : ZMod 2) = c; fin_cases c
      · left; rfl
      · right; rfl
    rcases hc with hc | hc
    · have : k • h = 0 := funext fun n => by rw [hz', hc]; simp
      rw [this, add_zero] at hfin ⊢
      exact part1 y ⟨m, hm, hper⟩ hfin
    · exfalso
      obtain ⟨N, hN⟩ := hfin
      refine h_not_eventually_periodic y m N hm hper fun n hn => ?_
      have := hN n hn
      simp only [Pi.add_apply, hz', hc, one_mul] at this
      have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact h2 _ _ this
