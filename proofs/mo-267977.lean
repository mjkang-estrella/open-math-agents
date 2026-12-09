import OMAStatements.S_mo_267977
import Mathlib

namespace OMA.S_mo_267977

/-- If a prime ideal contains `x ^ k` with `k ≥ 1`, then it contains `x`. -/
lemma mem_of_prime_of_pow_mem {H : Type} [Monoid H] {P : Set H}
    (hP : IsPrimeIdeal H P) {x : H} {k : ℕ} (hk : 1 ≤ k) (hx : x ^ k ∈ P) : x ∈ P := by
  by_contra hxP
  have hclosed : ∀ x y : H, x ∉ P → y ∉ P → x * y ∉ P := hP.2.2
  have key : ∀ n : ℕ, x ^ (n + 1) ∉ P := by
    intro n
    induction n with
    | zero => simpa using hxP
    | succ n ih =>
        rw [pow_succ]
        exact hclosed _ _ ih hxP
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact key n hx

/-- A proper ideal is contained in the set of non-units. -/
lemma subset_nonunits {H : Type} [Monoid H] {I : Set H}
    (hI : IsIdeal H I) (hproper : I ≠ Set.univ) : I ⊆ nonunits H := by
  intro y hy
  change ¬ IsUnit y
  intro hyunit
  obtain ⟨u, hu⟩ := hyunit.exists_right_inv
  have huniv : I = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : z = y * (u * z) := by rw [← mul_assoc, hu, one_mul]
    rw [hz]
    exact hI y hy (u * z)
  exact hproper huniv

end OMA.S_mo_267977

open OMA.S_mo_267977

private theorem no_two_primes {H : Type} [Monoid H] {k : ℕ} (hk : 1 ≤ k)
    {P Q : Set H} (hP : IsPrimeIdeal H P) (hQ : IsPrimeIdeal H Q)
    (hsub : powSet H (nonunits H) k ⊆ P) (hPQ : P ⊂ Q) : False := by
  have hMP : nonunits H ⊆ P := by
    intro x hx
    apply mem_of_prime_of_pow_mem hP hk
    exact hsub ⟨fun _ => x, fun _ => hx, by simp [List.ofFn_const]⟩
  have hPM : P ⊆ nonunits H := subset_nonunits hP.1 hP.2.1
  have hP_eq : P = nonunits H := le_antisymm hPM hMP
  have hMQ : nonunits H ⊆ Q := fun x hx => hPQ.1 (hMP hx)
  have hQM : Q ⊆ nonunits H := subset_nonunits hQ.1 hQ.2.1
  have hQ_eq : Q = nonunits H := le_antisymm hQM hMQ
  exact hPQ.2 (by rw [hQ_eq, hP_eq])

private theorem coheight_le_one (H : Type) [Monoid H] (k : ℕ) (hk : 1 ≤ k) :
    coheight H k ≤ 1 := by
  apply sSup_le
  rintro l ⟨n, rfl, p, hzero, hmono, hprime⟩
  have hn : n ≤ 1 := by
    by_contra h
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have ha : (0 : Fin (n+1)) < a.succ := by
      change 0 < a.val + 1
      omega
    have hb : a.succ < b.succ := by
      change (1 : ℕ) < 2
      decide
    have hs := hmono ha
    rw [hzero] at hs
    exact no_two_primes hk (hprime a) (hprime b) (le_of_lt hs) (hmono hb)
  exact_mod_cast hn

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  refine ⟨coheight_le_one, fun H _ => Set.ordConnected_iff.mpr ?_⟩
  rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ _ z ⟨hx, hy⟩
  have htop := hy.trans (coheight_le_one H j j.property)
  rcases Order.le_one_iff.mp htop with rfl | rfl
  · have he : coheight H i = 0 := le_antisymm hx bot_le
    exact ⟨i, he⟩
  · have he : coheight H j = 1 := le_antisymm (coheight_le_one H j j.property) hy
    exact ⟨j, he⟩
