import OMAStatements.S_mo_387185

open OMA.S_mo_387185 Finset

theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  have hn (i : Fin m) : i.castSucc ≠ i.succ := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  have hsup (i : Fin m) (j : Fin (m+1)) (h : A m i j ≠ 0) :
      j = i.castSucc ∨ j = i.succ := by
    by_contra! hh
    exact h (by simp [A, hh.1, hh.2])
  have row (v : Fin (m+1) → ℤ) (i : Fin m) :
      (A m).mulVec v i = -2 * v i.castSucc + v i.succ := by
    change ∑ j : Fin (m+1), A m i j * v j = _
    let S : Finset (Fin (m+1)) := {i.castSucc, i.succ}
    rw [← sum_subset (show S ⊆ univ from subset_univ _) (fun j _ hj => ?_)]
    · simp [S, sum_pair (hn i), A, (hn i).symm]
    · by_cases hh : A m i j = 0
      · simp [hh]
      · exact False.elim (hj (by simpa [S] using hsup i j hh))
  have hker (v : Fin (m+1) → ℤ) (hv : (A m).mulVec v = 0) :
      v = v 0 • g m := by
    funext j
    change v j = v 0 * 2 ^ j.val
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have he : -2 * v i.castSucc + v i.succ = 0 := by
        rw [← row, hv]
        rfl
      rw [show i.succ.val = i.val + 1 from rfl, pow_succ]
      calc
        v i.succ = 2 * v i.castSucc := by linarith only [he]
        _ = _ := by rw [ih]; change 2 * (v 0 * 2 ^ i.val) = _; ring
  refine ⟨?_, ?_, fun v hv => ⟨v 0, hker v hv⟩, ?_, ?_⟩
  · intro i
    have h := card_le_card (t := {i.castSucc, i.succ}) (s := univ.filter (fun j => A m i j ≠ 0))
      (fun j hj => by simpa using hsup i j (mem_filter.mp hj).2)
    simpa [hn i] using h
  · intro j
    let f (i : Fin m) : Fin 2 := if j = i.castSucc then 0 else 1
    have hle := card_le_card_of_injOn f
      (s := univ.filter (fun i => A m i j ≠ 0)) (t := univ) (by simp) ?_
    · simpa using hle
    · intro a ha b hb hab
      have pa := hsup a j (mem_filter.mp ha).2
      have pb := hsup b j (mem_filter.mp hb).2
      by_cases ha' : j = a.castSucc <;> by_cases hb' : j = b.castSucc
      · apply Fin.ext
        simpa using congrArg Fin.val (ha'.symm.trans hb')
      · simp [f, ha', hb'] at hab <;> first | exact hab | exact hab.symm
      · simp [f, ha', hb'] at hab <;> first | exact hab | exact hab.symm
      · apply Fin.ext
        have he := congrArg Fin.val ((pa.resolve_left ha').symm.trans (pb.resolve_left hb'))
        simpa using he
  · intro v hv hv'
    have hg := hker v hv
    have hv₀ : v 0 ≠ 0 := by
      intro hz
      exact hv' (by simpa [hz] using hg)
    have hi : v (Fin.last m) = v 0 * 2 ^ m := by
      have hi := congrFun hg (Fin.last m)
      exact hi
    have hs : (1 : ℤ) ≤ (v 0)^2 := by
      have hp := sq_pos_of_ne_zero hv₀
      omega
    calc
      (4 : ℤ)^m = ((2 : ℤ)^m)^2 := by rw [pow_two, ← mul_pow]; norm_num
      _ ≤ (v (Fin.last m))^2 := by rw [hi, mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) hs
      _ ≤ _ := single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ _)
  · funext i
    rw [row]
    change -2 * (2 : ℤ) ^ i.val + 2 ^ (i.val + 1) = 0
    rw [pow_succ]
    ring
