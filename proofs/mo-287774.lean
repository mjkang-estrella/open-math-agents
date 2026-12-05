import OMAStatements.S_mo_287774

open Finset OMA.S_mo_287774

theorem OMA.solution : type_of% @OMA.S_mo_287774.main := by
  classical
  intro n hn
  let J : Fin (n - 1) → Fin n := Fin.castLE (by omega)
  let first : Fin (n - 1) := ⟨0, by omega⟩
  letI : Nonempty (Fin (n - 1)) := ⟨first⟩
  have cardAns (q : ℕ) : Fintype.card (Fin q → Bool) = 2 ^ q := by simp [Fintype.card_bool]
  have hfreq₁ (A : Fin n → ℕ) (i : Fin n) : 1 ≤ freq A i :=
    card_pos.mpr ⟨i, by simp⟩
  have hsplit (q : ℕ) : Solvable n q ↔ n - 1 ≤ 2 ^ q := by
    constructor
    · rintro ⟨Q, g, hg⟩
      let R : Finset (Fin n) := univ.image g
      have hpair (i j : Fin n) (hij : i ≠ j) : i ∈ R ∨ j ∈ R := by
        let A : Fin n → ℕ := fun m => if m = j then i.val else m.val
        have hi : freq A i = 2 := by
          have hf : (univ.filter fun m => A m = A i) = {i, j} := by
            ext m
            by_cases hm : m = j
            · simp [hm, A, hij]
            · simp [A, hm, hij, ← Fin.ext_iff]
          simp [freq, hf, hij]
        let o := g (fun t => Q t (eqPattern A))
        have ho : o ∈ R := mem_image.mpr ⟨_, mem_univ _, rfl⟩
        by_cases hoi : o = i
        · exact Or.inl (hoi ▸ ho)
        by_cases hoj : o = j
        · exact Or.inr (hoj ▸ ho)
        have hz : freq A o = 1 := by
          have hf : (univ.filter fun m => A m = A o) = {o} := by
            ext m
            by_cases hm : m = j
            · have hio : i.val ≠ o.val := fun he => hoi (Fin.ext he.symm)
              simp [A, hm, hoj, Ne.symm hoj, hio]
            · simp [A, hm, hoj, ← Fin.ext_iff]
          simp [freq, hf]
        have hmode : freq A i ≤ freq A o := hg A i
        omega
      have hm : Rᶜ.card ≤ 1 := by
        apply card_le_one_iff.mpr
        intro i j hi hj
        by_contra hij
        rcases hpair i j hij with h | h
        · exact (mem_compl.mp hi) h
        · exact (mem_compl.mp hj) h
      have hc := card_add_card_compl R
      rw [Fintype.card_fin] at hc
      have hcap : R.card ≤ 2 ^ q := by
        calc
          _ ≤ (univ : Finset (Fin q → Bool)).card := card_image_le
          _ = 2 ^ q := by rw [card_univ, cardAns]
      omega
    · intro hq
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin (n - 1)) ≤ Fintype.card (Fin q → Bool) by
          simpa only [Fintype.card_fin, cardAns] using hq)
      let score (P : Fin n → Fin n → Bool) (i : Fin (n - 1)) :=
        (univ.filter fun k => P k (J i) = true).card
      have hbest (P : Fin n → Fin n → Bool) :
          ∃ i : Fin (n - 1), ∀ j, score P j ≤ score P i := by
        obtain ⟨i, _, hi⟩ := univ.exists_max_image (score P) ⟨first, mem_univ _⟩
        exact ⟨i, fun j => hi j (mem_univ _)⟩
      choose best hbest using hbest
      have hscore (A : Fin n → ℕ) (i : Fin (n - 1)) : score (eqPattern A) i = freq A (J i) := by
        simp [score, eqPattern, freq]
      refine ⟨fun t P => e (best P) t, fun b => J (Function.invFun e b), fun A => ?_⟩
      change IsMode A (J (Function.invFun e (e (best (eqPattern A)))))
      rw [Function.leftInverse_invFun e.injective (best (eqPattern A))]
      let i := best (eqPattern A)
      have hi (j : Fin (n - 1)) : freq A (J j) ≤ freq A (J i) := by
        simpa only [hscore] using hbest (eqPattern A) j
      intro j
      by_cases hj : j.val < n - 1
      · exact hi ⟨j.val, hj⟩
      by_cases hm : ∃ k : Fin (n - 1), A (J k) = A j
      · obtain ⟨k, hk⟩ := hm
        simpa [freq, hk] using hi k
      have hsingle : (univ.filter fun k => A k = A j) = {j} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          by_contra hkj
          have hvalne : k.val ≠ j.val := fun e => hkj (Fin.ext e)
          have hkv : k.val < n - 1 := by have := k.isLt; have := j.isLt; omega
          exact hm ⟨⟨k.val, hkv⟩, h⟩
        · rintro rfl
          rfl
      have hf : freq A j = 1 := by simp [freq, hsingle]
      exact hf ▸ hfreq₁ A (J i)
  exact ⟨(hsplit _).mpr (Nat.le_pow_clog (by decide) _), fun q hq =>
    (Nat.clog_le_iff_le_pow (by decide)).mpr ((hsplit q).mp hq)⟩
