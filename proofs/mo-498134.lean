import OMAStatements.S_mo_498134

open OMA.S_mo_498134
open scoped BigOperators

namespace OMA.X_mo_498134

def parity {d n : ℕ} (a : Exponent d n) (i : Fin d) : Fin 2 :=
  ⟨(a.val i).val % 2, by omega⟩

noncomputable def restrictParity {d n : ℕ} (f : Exponent d n → ℝ)
    (p : Fin d → Fin 2) (a : Exponent d n) : ℝ :=
  if parity a = p then f a else 0

lemma twice_injective {d n : ℕ} : Function.Injective (twice (d := d) (n := n)) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi := congrArg (fun c : Exponent d (2 * n) => (c.val i).val) h
  change 2 * (a.val i).val = 2 * (b.val i).val at hi
  omega

lemma evenCoeff_twice {d n : ℕ} (t : Exponent d n → ℝ) (a : Exponent d n) :
    evenCoeff t (twice a) = t a := by
  classical
  simp [evenCoeff, twice_injective.eq_iff]

lemma parity_of_addsTo_twice {d n : ℕ} {a b c : Exponent d n}
    (h : addsTo a b (twice c)) : parity a = parity b := by
  funext i
  apply Fin.ext
  have hi := h i
  change (a.val i).val + (b.val i).val = 2 * (c.val i).val at hi
  change (a.val i).val % 2 = (b.val i).val % 2
  omega

lemma exists_twice_of_addsTo {d n : ℕ} {a b : Exponent d n} {c : Exponent d (2 * n)}
    (h : addsTo a b c) (hp : parity a = parity b) : ∃ u : Exponent d n, twice u = c := by
  have h2 (i : Fin d) : 2 * ((c.val i).val / 2) = (c.val i).val := by
    have hi := h i
    have hj := congrArg (fun q : Fin d → Fin 2 => (q i).val) hp
    change (a.val i).val % 2 = (b.val i).val % 2 at hj
    omega
  let half (i : Fin d) : Fin (n + 1) :=
    ⟨(c.val i).val / 2, by have hi := (c.val i).isLt; omega⟩
  have hsum : (∑ i, (half i).val) = n := by
    have hmul : (∑ i, 2 * (half i).val) = 2 * n := by
      simpa only [half, h2] using c.property
    rw [← Finset.mul_sum] at hmul
    omega
  refine ⟨⟨half, hsum⟩, Subtype.ext (funext fun i => Fin.ext (h2 i))⟩

open Classical in
lemma sum_parity_squares {d n : ℕ} (f : Exponent d n → ℝ) (c : Exponent d (2 * n)) :
    (∑ p : Fin d → Fin 2, squareCoeff (restrictParity f p) c) =
      ∑ a, ∑ b, if addsTo a b c ∧ parity a = parity b then f a * f b else 0 := by
  classical
  unfold squareCoeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : addsTo a b c
  · by_cases hp : parity a = parity b
    · simp only [hab, true_and, hp, if_true, restrictParity]
      rw [Finset.sum_eq_single (parity b)]
      · simp
      · intro p _ hpb
        simp only [if_neg (Ne.symm hpb), zero_mul]
      · simp
    · simp only [hab, true_and, hp, if_false, if_true]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hpa : parity a = p
      · have hpb : parity b ≠ p := fun h => hp (hpa.trans h.symm)
        simp [restrictParity, hpa, hpb]
      · simp [restrictParity, hpa]
  · simp [hab]

lemma even_part_isSOS {d n : ℕ} (f : Exponent d n → ℝ) :
    IsSOS (fun a => squareCoeff f (twice a)) := by
  classical
  let e := Fintype.equivFin (Fin d → Fin 2)
  refine ⟨_, fun i => restrictParity f (e.symm i), fun c => ?_⟩
  have he := e.symm.sum_comp (fun p => squareCoeff (restrictParity f p) c)
  rw [he, sum_parity_squares]
  by_cases hc : ∃ a : Exponent d n, twice a = c
  · obtain ⟨a, rfl⟩ := hc
    rw [evenCoeff_twice]
    unfold squareCoeff
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : addsTo u v (twice a)
    · simp [huv, parity_of_addsTo_twice huv]
    · simp [huv]
  · have hz (a) : twice a ≠ c := fun h => hc ⟨a, h⟩
    simp only [evenCoeff, hz, if_false, Finset.sum_const_zero]
    symm
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    have h : ¬(addsTo u v c ∧ parity u = parity v) :=
      fun h => hc (exists_twice_of_addsTo h.1 h.2)
    simp [h]

end OMA.X_mo_498134

open OMA.X_mo_498134 in
theorem OMA.solution : type_of% @OMA.S_mo_498134.main := by
  intro d n q
  constructor
  · intro h f
    exact h _ (even_part_isSOS f)
  · rintro h t ⟨k, f, hf⟩
    have he (a) : t a = ∑ i, squareCoeff (f i) (twice a) :=
      (evenCoeff_twice t a).symm.trans (hf (twice a))
    simp_rw [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun i _ => h (f i)
