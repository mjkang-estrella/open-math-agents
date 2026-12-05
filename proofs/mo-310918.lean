import OMAStatements.S_mo_310918

namespace OMA.X_mo_310918

open OMA.S_mo_310918

private theorem add_fresh (p : Condition) (r : ℕ) (b : Bool)
    (hr : r ∉ p.val.image Prod.fst) :
    ∃ q : Condition, p.val ⊆ q.val ∧ (r, 0, b) ∈ q.val := by
  obtain ⟨x, hx⟩ := p.property
  let y : ArrayBits := fun i j => if i = r ∧ j = 0 then b else x i j
  let q : Condition := ⟨insert (r, 0, b) p.val, y, by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp [y]
    · have ht' : t.1 ≠ r := by
        intro e
        apply hr
        rw [← e]
        exact Finset.mem_image_of_mem _ ht
      simpa [y, ht'] using hx t ht⟩
  exact ⟨q, Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩

private theorem fresh_row (p : Condition) (N : ℕ) :
    ∃ r, N < r ∧ r ∉ p.val.image Prod.fst := by
  let rows := p.val.image Prod.fst
  let r := max N (rows.sup id) + 1
  refine ⟨r, by dsimp [r]; omega, ?_⟩
  intro hr
  have h : r ≤ rows.sup id := Finset.le_sup (f := id) (show r ∈ rows from hr)
  dsimp [r] at h
  omega

private theorem dense_fresh (b : Bool) (N : ℕ) : DenseTest (fresh b N) := by
  intro p
  obtain ⟨r, hrN, hr⟩ := fresh_row p N
  obtain ⟨q, hpq, hq⟩ := add_fresh p r b hr
  exact ⟨q, ⟨r, hrN, hq⟩, hpq⟩

private theorem dense_differs (σ : Equiv.Perm ℕ) : DenseTest (differs σ) := by
  intro p
  obtain ⟨r, _, hr⟩ := fresh_row p 0
  obtain ⟨q, hpq, hq⟩ := add_fresh p r (!(altBit (σ.symm r))) hr
  exact ⟨q, ⟨σ.symm r, by simpa using hq⟩, hpq⟩

end OMA.X_mo_310918

open OMA.S_mo_310918 OMA.X_mo_310918 in
theorem OMA.solution : type_of% @OMA.S_mo_310918.main := by
  refine ⟨dense_fresh, dense_differs, ?_⟩
  intro M P hId hf hd x hx
  have hInf (b : Bool) : (Set.ofPred fun i => x i 0 = b).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨N, hN⟩
    obtain ⟨p, ⟨r, hrN, hr⟩, hp⟩ := hx (fresh b N) (hf b N) (dense_fresh b N)
    exact (not_le_of_gt hrN) (hN (show r ∈ Set.ofPred (fun i => x i 0 = b) from hp _ hr))
  let f : ℕ → ℕ := fun j => Nat.nth (fun i => x i 0 = altBit j) (j / 2)
  have hbit (j : ℕ) : x (f j) 0 = altBit j :=
    Nat.nth_mem_of_infinite (hInf (altBit j)) _
  have hinj : Function.Injective f := by
    intro i j hij
    have hb : altBit i = altBit j := (hbit i).symm.trans ((congrArg (fun r => x r 0) hij).trans (hbit j))
    have hn : Nat.nth (fun r => x r 0 = altBit i) (i / 2) =
        Nat.nth (fun r => x r 0 = altBit i) (j / 2) := by
      simpa only [f, ← hb] using hij
    have hq := Nat.nth_injective (hInf (altBit i)) hn
    have hrem : i % 2 = j % 2 := by
      by_cases hi : i % 2 = 1 <;> by_cases hj : j % 2 = 1 <;>
        simp [altBit, hi, hj] at hb <;> omega
    omega
  have hsurj : Function.Surjective f := by
    intro r
    have hm : r ∈ Set.range (Nat.nth (fun i => x i 0 = x r 0)) := by
      rw [Nat.range_nth_of_infinite (hInf (x r 0))]
      rfl
    obtain ⟨n, hn⟩ := hm
    let ε := (x r 0).toNat
    have hε : ε < 2 := by cases h : x r 0 <;> simp [ε, h, Bool.toNat]
    let j := 2 * n + ε
    have hq : j / 2 = n := by dsimp [j]; omega
    have hm : j % 2 = ε := by dsimp [j]; omega
    have hb : altBit j = x r 0 := by cases h : x r 0 <;> simp [altBit, hm, ε, h, Bool.toNat]
    exact ⟨j, by simpa only [f, hq, hb] using hn⟩
  let π := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨π, fun _ => rfl, hbit, ?_, ?_⟩
  · intro hπ
    obtain ⟨p, ⟨j, hj⟩, hp⟩ := hx (differs π) (hd π hπ) (dense_differs π)
    have h := hp _ hj
    change x (f j) 0 = !(altBit j) at h
    rw [hbit] at h
    exact (Bool.not_ne_self _) h.symm
  · intro hy
    let e := Equiv.refl ℕ
    obtain ⟨p, ⟨j, hj⟩, hp⟩ := hy (differs e) (hd e hId) (dense_differs e)
    have h := hp _ hj
    change x (f j) 0 = !(altBit j) at h
    rw [hbit] at h
    exact (Bool.not_ne_self _) h.symm
