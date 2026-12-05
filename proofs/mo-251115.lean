import OMAStatements.S_mo_251115

namespace OMA.X_mo_251115

open OMA.S_mo_251115

theorem single_feasible {n : ℕ} (i : Fin n) : Feasible (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  · rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
    simp

theorem single_dot {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    ∑ k, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * x k = x i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  simp

theorem w_le_one {n : ℕ} {w : Fin n → ℝ} (hw : Feasible w) (i : Fin n) : w i ≤ 1 := by
  have h1 : w i ^ 2 ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [hw.1 i]

/-- The basic estimate: with `0 < μ ≤ x k` for all `k`, `Σ w x - μ = Σ w_k (x_k - μ w_k) ≥ 0`. -/
theorem decomp {n : ℕ} (x w : Fin n → ℝ) (hw : Feasible w) (μ : ℝ) :
    ∑ k, w k * x k - μ = ∑ k, w k * (x k - μ * w k) := by
  have : μ = μ * ∑ k, w k ^ 2 := by rw [hw.2, mul_one]
  conv_lhs => rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem term_nonneg {n : ℕ} (x w : Fin n → ℝ) (hw : Feasible w) (μ : ℝ) (hμ : 0 < μ)
    (hx : ∀ k, μ ≤ x k) (k : Fin n) : 0 ≤ w k * (x k - μ * w k) := by
  have h1 := w_le_one hw k
  have h0 := hw.1 k
  apply mul_nonneg h0
  nlinarith [hx k]

theorem bound {n : ℕ} (x w : Fin n → ℝ) (hw : Feasible w) (μ : ℝ) (hμ : 0 < μ)
    (hx : ∀ k, μ ≤ x k) : μ ≤ ∑ k, w k * x k := by
  have := decomp x w hw μ
  have : 0 ≤ ∑ k, w k * (x k - μ * w k) :=
    Finset.sum_nonneg fun k _ => term_nonneg x w hw μ hμ hx k
  linarith

theorem pos_case {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (w : Fin n → ℝ) (hw : Feasible w) :
    ((∀ v, Feasible v → obj x w ≤ obj x v) ↔ ∃ i, w = Pi.single i 1 ∧ ∀ j, |x i| ≤ |x j|) := by
  have hobj : ∀ v, Feasible v → obj x v = ∑ k, v k * x k := fun v hv => by
    unfold obj
    exact abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hv.1 k) (hx k).le)
  constructor
  · intro hmin
    have hne : Nonempty (Fin n) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hw.2
      simp at this
    obtain ⟨i0, hi0⟩ := Finite.exists_min x
    set μ := x i0
    have hμ : 0 < μ := hx i0
    have hle := hmin _ (single_feasible i0)
    rw [hobj w hw, hobj _ (single_feasible i0), single_dot] at hle
    have hd := decomp x w hw μ
    have hsum0 : ∑ k, w k * (x k - μ * w k) = 0 := by
      have := bound x w hw μ hμ hi0
      linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => term_nonneg x w hw μ hμ hi0 k)).mp hsum0
    have hval : ∀ k, w k ≠ 0 → w k = 1 ∧ x k = μ := by
      intro k hk
      have h := hz k (Finset.mem_univ _)
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hk
      · have h1 := w_le_one hw k
        have h2 := hi0 k
        have hwk : w k = 1 := by nlinarith
        refine ⟨hwk, ?_⟩
        rw [hwk] at h
        linarith
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push_neg at h
      have := hw.2
      simp [h] at this
    obtain ⟨hwi, hxi⟩ := hval i hi
    refine ⟨i, funext fun k => ?_, fun j => ?_⟩
    · by_cases hk : k = i
      · subst hk; simp [hwi]
      · rw [Pi.single_apply, if_neg hk]
        by_contra hwk
        have hwk1 := (hval k hwk).1
        have hsub : ∑ l ∈ ({i, k} : Finset (Fin n)), w l ^ 2 ≤ ∑ l, w l ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun l _ _ => sq_nonneg _)
        rw [Finset.sum_pair (Ne.symm hk), hwi, hwk1, hw.2] at hsub
        norm_num at hsub
    · rw [abs_of_pos (hx i), abs_of_pos (hx j), hxi]
      exact hi0 j
  · rintro ⟨i, rfl, hi⟩ v hv
    rw [hobj _ hv, hobj _ (single_feasible i), single_dot]
    refine bound x v hv (x i) (hx i) fun k => ?_
    have := hi k
    rwa [abs_of_pos (hx i), abs_of_pos (hx k)] at this

end OMA.X_mo_251115

open OMA.S_mo_251115 OMA.X_mo_251115 in
theorem OMA.solution : type_of% @OMA.S_mo_251115.main := by
  intro n x
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨?_, fun y ⟨w, _, hw⟩ => hw ▸ abs_nonneg _⟩
    by_cases hi0 : x i = 0
    · refine ⟨Pi.single i 1, single_feasible i, ?_⟩
      unfold obj
      rw [single_dot, hi0, abs_zero]
    · have hneg : x i < 0 := lt_of_le_of_ne hi hi0
      have hij : i ≠ j := fun h => by rw [h] at hneg; linarith
      set a := x j
      set b := -x i
      have hb : 0 < b := by simp [b]; linarith
      set r := Real.sqrt (a ^ 2 + b ^ 2)
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      let w : Fin n → ℝ := fun k => if k = i then a / r else if k = j then b / r else 0
      have hsupp : ∀ (f : ℝ → ℝ → ℝ), (∀ y, f 0 y = 0) →
          ∑ k, f (w k) (x k) = f (a / r) (x i) + f (b / r) (x j) := by
        intro f hf
        rw [Finset.sum_eq_add i j hij (fun c _ hc => by simp [w, hc.1, hc.2, hf])
          (by simp) (by simp)]
        simp [w, Ne.symm hij]
      refine ⟨w, ⟨fun k => ?_, ?_⟩, ?_⟩
      · simp only [w]
        split_ifs
        · exact div_nonneg hj hr.le
        · exact div_nonneg hb.le hr.le
        · exact le_refl 0
      · have := hsupp (fun u _ => u ^ 2) (fun y => by simp)
        rw [this, div_pow, div_pow, ← add_div, hr2]
        exact div_self (by positivity)
      · unfold obj
        have := hsupp (fun u y => u * y) (fun y => by simp)
        rw [this]
        have : a / r * x i + b / r * x j = 0 := by
          simp only [a, b]
          field_simp
          ring
        rw [this, abs_zero]
  · rintro (hpos | hneg) w hw
    · exact pos_case x hpos w hw
    · have h := pos_case (fun k => -x k) (fun k => by linarith [hneg k]) w hw
      have e1 : ∀ v, obj (fun k => -x k) v = obj x v := fun v => by
        unfold obj
        rw [← abs_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      simp only [e1, abs_neg] at h
      exact h
