import OMAStatements.S_mo_271214

open Metric Set Cardinal
open scoped BigOperators

namespace OMA.S_mo_271214

private theorem refine_balls {X : Type*} [MetricSpace X] (K : ℕ)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T)
    (l : ℕ) (x : X) (r : ℝ) (hr : 0 < r) :
    ∃ T : Finset X, T.card ≤ K ^ l ∧ Covers (r * (1 / 2 : ℝ) ^ l) (ball x r) T := by
  classical
  induction l generalizing x r with
  | zero =>
      refine ⟨{x}, by simp, ?_⟩
      intro y hy
      exact ⟨x, Finset.mem_singleton_self x, by simpa using hy⟩
  | succ l ih =>
      obtain ⟨S, hS, hcover⟩ := hd x r hr
      choose T hT hTc using fun z : X => ih z (r / 2) (by positivity)
      refine ⟨S.biUnion T, ?_, ?_⟩
      · calc
          (S.biUnion T).card ≤ ∑ z ∈ S, (T z).card := Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ S, K ^ l := Finset.sum_le_sum fun z _ => hT z
          _ = S.card * K ^ l := by simp
          _ ≤ K ^ (l + 1) := by
            rw [pow_succ, Nat.mul_comm (K ^ l) K]
            exact Nat.mul_le_mul_right _ hS
      · intro y hy
        obtain ⟨z, hz, hyz⟩ := hcover y hy
        obtain ⟨w, hw, hyw⟩ := hTc z y hyz
        refine ⟨w, Finset.mem_biUnion.mpr ⟨z, hz, hw⟩, ?_⟩
        convert hyw using 2
        rw [pow_succ]
        ring

private theorem cardinal_of_uncountable {X : Type*} [MetricSpace X] [CompactSpace X]
    (h : ¬ Countable X) : Cardinal.mk X = Cardinal.continuum := by
  have huniv : ¬ (univ : Set X).Countable := fun hu => h (Set.countable_univ_iff.mp hu)
  obtain ⟨D, hD, hne, _⟩ :=
    exists_perfect_nonempty_of_isClosed_of_not_countable isClosed_univ huniv
  obtain ⟨f, _, _, hfinj⟩ := hD.exists_nat_bool_injection hne
  have hlo : Cardinal.continuum ≤ Cardinal.mk X := by
    have hCantor : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
      simp only [Cardinal.lift_id', Cardinal.two_power_aleph0]
    simpa only [hCantor, Cardinal.lift_continuum, Cardinal.lift_id'] using
      Cardinal.lift_mk_le_lift_mk_of_injective hfinj
  obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let G (x : X) (i : ℕ) : ℝ := F x i
  have hGin : Function.Injective G := by
    intro x y hxy
    apply hF.injective
    funext i
    apply Subtype.ext
    exact congrFun hxy i
  have hhi : Cardinal.mk X ≤ Cardinal.continuum := by
    have hSeq : Cardinal.mk (ℕ → ℝ) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.mk_nat]
      simp [Cardinal.continuum_power_aleph0]
    simpa only [hSeq, Cardinal.lift_continuum, Cardinal.lift_id'] using
      Cardinal.lift_mk_le_lift_mk_of_injective hGin
  exact le_antisymm hhi hlo

end OMA.S_mo_271214

open OMA.S_mo_271214 in
theorem OMA.solution : type_of% @OMA.S_mo_271214.main := by
  classical
  intro X _ _ K hK hd hgrow
  obtain ⟨c, δ, hc, hδ, hgrow⟩ := hgrow
  have hne : Nonempty X := by
    by_contra he
    have hcover : Covers (δ / 2) (univ : Set X) ∅ := fun x _ => (he ⟨x⟩).elim
    have h := hgrow (δ / 2) (by positivity) (by linarith) ∅ hcover
    simp only [Finset.card_empty, Nat.cast_zero] at h
    exact h.not_gt (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _))
  have : Nonempty X := hne
  by_cases hKone : K = 1
  · subst K
    rw [if_pos rfl]
    have : Subsingleton X := ⟨by
      intro x y
      by_contra hxy
      have hpos := dist_pos.mpr hxy
      obtain ⟨T, hT, hcov⟩ := refine_balls 1 hd 2 x (2 * dist x y) (by positivity)
      obtain ⟨a, ha, hxa⟩ := hcov x (mem_ball_self (by positivity))
      obtain ⟨b, hb, hyb⟩ := hcov y (by rw [mem_ball, dist_comm]; linarith)
      have hab := Finset.card_le_one.mp (by simpa using hT) a ha b hb
      subst b
      rw [mem_ball] at hxa hyb
      norm_num at hxa hyb
      have htri := dist_triangle_right x y a
      linarith⟩
    exact Cardinal.mk_eq_one X
  rw [if_neg hKone]
  apply cardinal_of_uncountable
  intro hcount
  have : Countable X := hcount
  obtain ⟨p, hp⟩ := exists_surjective_nat X
  let q (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hq (n : ℕ) : 0 < q n := by unfold q; positivity
  have hqanti : Antitone q :=
    fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 ≤ K)
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hbase : (1 / 2 : ℝ) ^ (-Real.logb 2 (K : ℝ)) = (K : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num,
      Real.rpow_logb (by norm_num) (by norm_num) hKpos]
  have hpow (n : ℕ) : (q n) ^ (-Real.logb 2 (K : ℝ)) = (K : ℝ) ^ n := by
    simp only [q, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [mul_comm, Real.rpow_mul_natCast (by norm_num), hbase]
  have hrecip : 1 / (K : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hK2
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < c / 2 by positivity)
    (hrecip.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨d, hdδ⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hwhole : (univ : Set X) ⊆ ⋃ i, ball (p i) (q (m + i)) := by
    intro x _
    obtain ⟨i, rfl⟩ := hp x
    exact mem_iUnion.mpr ⟨i, mem_ball_self (hq _)⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun i => ball (p i) (q (m + i))) (fun _ => isOpen_ball) hwhole
  let N := max d (S.sup (fun i => m + i))
  have hN {i : ℕ} (hi : i ∈ S) : m + i ≤ N :=
    (Finset.le_sup (f := fun i => m + i) hi).trans (le_max_right _ _)
  choose T hT hTc using fun i : ℕ => refine_balls K hd (N - (m + i)) (p i) (q (m + i)) (hq _)
  let U := S.biUnion T
  have hU : Covers (q N) (univ : Set X) U := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hS hx)
    obtain ⟨w, hw, hxw⟩ := hTc i x hxi
    have hrad : q (m + i) * (1 / 2 : ℝ) ^ (N - (m + i)) = q N := by
      change (1 / 2 : ℝ) ^ (m + i) * (1 / 2 : ℝ) ^ (N - (m + i)) = (1 / 2 : ℝ) ^ N
      rw [← pow_add, Nat.add_sub_of_le (hN hi)]
    exact ⟨w, Finset.mem_biUnion.mpr ⟨i, hi, hw⟩, hrad ▸ hxw⟩
  have hfactor {i : ℕ} (hi : i ∈ S) :
      (K : ℝ) ^ (N - (m + i)) = (K : ℝ) ^ N * ((1 / (K : ℝ)) ^ m * (1 / (K : ℝ)) ^ i) := by
    rw [← pow_add (1 / (K : ℝ)) m i, one_div, inv_pow, ← div_eq_mul_inv,
      eq_div_iff (pow_ne_zero _ hKpos.ne'), ← pow_add, Nat.sub_add_cancel (hN hi)]
  have hsum : (∑ i ∈ S, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    have h := summable_geometric_two.sum_le_tsum S (fun i _ => by positivity)
    simpa only [tsum_geometric_two] using h
  have hbound : (U.card : ℝ) < c * (K : ℝ) ^ N := by
    calc
      (U.card : ℝ) ≤ ∑ i ∈ S, ((T i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := S) (t := T))
      _ ≤ ∑ i ∈ S, (K : ℝ) ^ (N - (m + i)) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast hT i
      _ = ∑ i ∈ S, (K : ℝ) ^ N * ((1 / (K : ℝ)) ^ m * (1 / (K : ℝ)) ^ i) :=
        Finset.sum_congr rfl fun i hi => hfactor hi
      _ ≤ ∑ i ∈ S, (K : ℝ) ^ N * ((1 / (K : ℝ)) ^ m * (1 / 2 : ℝ) ^ i) := by gcongr
      _ = (K : ℝ) ^ N * ((1 / (K : ℝ)) ^ m * ∑ i ∈ S, (1 / 2 : ℝ) ^ i) := by
        simp only [Finset.mul_sum]
      _ ≤ (K : ℝ) ^ N * ((1 / (K : ℝ)) ^ m * 2) := by gcongr
      _ < c * (K : ℝ) ^ N := by
        rw [mul_comm c]
        exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hKpos N)
  have hlarge := hgrow (q N) (hq N) ((hqanti (le_max_left _ _)).trans_lt hdδ) U hU
  rw [hpow] at hlarge
  exact hbound.not_ge hlarge
