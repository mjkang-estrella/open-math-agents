import OMAStatements.S_mo_307388

namespace OMA.S_mo_307388

open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

private theorem events_size (ρ : ZMod N → Score) (δ : Fin N → Score) :
    (eventOrder ρ δ).size = 2*N := by
  simp [eventOrder, ZMod.card, two_mul]

private theorem events_nodup (ρ : ZMod N → Score) (δ : Fin N → Score) :
    (eventOrder ρ δ).toList.Nodup := by
  simpa [eventOrder] using (Finset.univ : Finset (Event N)).nodup_toList

private theorem event_mem (ρ : ZMod N → Score) (δ : Fin N → Score) (a : Event N) :
    a ∈ (eventOrder ρ δ).toList := by
  simp [eventOrder]

private theorem event_desc (ρ : ZMod N → Score) (δ : Fin N → Score) :
    (eventOrder ρ δ).toList.Pairwise (fun a b => eventKey ρ δ b ≤ eventKey ρ δ a) := by
  let r (a b : Event N) := eventKey ρ δ b ≤ eventKey ρ δ a
  letI : Std.Total r := ⟨fun a b => le_total (eventKey ρ δ b) (eventKey ρ δ a)⟩
  letI : IsTrans (Event N) r := ⟨fun _ _ _ hab hbc => le_trans hbc hab⟩
  exact List.pairwise_mergeSort' r _

private theorem event_key_order (ρ : ZMod N → Score) (δ : Fin N → Score)
    {j k : ℕ} (hj : j < (eventOrder ρ δ).size) (hk : k < (eventOrder ρ δ).size)
    (hjk : j < k) : eventKey ρ δ (eventOrder ρ δ)[k] ≤ eventKey ρ δ (eventOrder ρ δ)[j] := by
  have hj' : j < (eventOrder ρ δ).toList.length := by simpa using hj
  have hk' : k < (eventOrder ρ δ).toList.length := by simpa using hk
  simpa only [Array.getElem_toList] using
    (List.pairwise_iff_getElem.mp (event_desc ρ δ) j k hj' hk' hjk)

private theorem prefix_data_iff (ρ : ZMod N → Score) (δ : Fin N → Score)
    {k : ℕ} (hk : k < (eventOrder ρ δ).size) {i : Fin N}
    (hquery : (eventOrder ρ δ)[k] = Sum.inr i) (n : ZMod N) :
    Sum.inl n ∈ ((eventOrder ρ δ).extract 0 k).toList ↔ (δ i).val ≤ (ρ n).val := by
  rw [Array.toList_extract]
  simp only [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  constructor
  · intro h
    obtain ⟨j, hj, hentry⟩ := List.mem_iff_getElem.mp h
    have hjk : j < k := by
      rw [List.length_take] at hj
      omega
    have hj' : j < (eventOrder ρ δ).size := hjk.trans hk
    have hdata : (eventOrder ρ δ)[j] = Sum.inl n := by
      simpa only [List.getElem_take, Array.getElem_toList] using hentry
    have hle := event_key_order ρ δ hj' hk hjk
    rw [hquery, hdata] at hle
    simp only [eventKey, Prod.Lex.toLex_le_toLex] at hle
    exact hle.elim le_of_lt (fun h' => h'.1.le)
  · intro h
    obtain ⟨j, hj, hjentry⟩ := List.mem_iff_getElem.mp (event_mem ρ δ (Sum.inl n))
    have hj' : j < (eventOrder ρ δ).size := by simpa using hj
    have hdata : (eventOrder ρ δ)[j] = Sum.inl n := by
      simpa only [Array.getElem_toList] using hjentry
    have hjk : j < k := by
      rcases lt_trichotomy j k with hjk | he | hkj
      · exact hjk
      · subst j
        simp [hquery] at hdata
      · have hle := event_key_order ρ δ hk hj' hkj
        rw [hquery, hdata] at hle
        simp only [eventKey, Prod.Lex.toLex_le_toLex] at hle
        exact False.elim (hle.elim (not_lt_of_ge h) (fun h' => by omega))
    refine List.mem_iff_getElem.mpr ⟨j, ?_, ?_⟩
    · rw [List.length_take]
      omega
    · simpa only [List.getElem_take, Array.getElem_toList] using hdata

private def put (a : Array ℝ) (event : Event N) : Array ℝ :=
  match event with
  | .inl n => a.setIfInBounds n.val 1
  | .inr _ => a

private theorem fold_put_get (xs : List (Event N)) (a : Array ℝ) (n : ZMod N)
    (ha : n.val < a.size) :
    (xs.foldl put a)[n.val]! = if Sum.inl n ∈ xs then 1 else a[n.val]! := by
  induction xs generalizing a with
  | nil => simp
  | cons e xs ih =>
    cases e with
    | inr i => simpa [put] using ih a ha
    | inl r =>
      have hs : n.val < (a.setIfInBounds r.val 1).size := by simpa using ha
      simp only [List.foldl_cons, put, ih _ hs]
      rw [getElem!_pos (a.setIfInBounds r.val 1) n.val hs, Array.getElem_setIfInBounds ha,
        getElem!_pos a n.val ha]
      simp only [List.mem_cons, Sum.inl.injEq, (ZMod.val_injective N).eq_iff]
      by_cases h : r = n
      · subst r
        simp
      · simp [h, Ne.symm h]

private theorem mask_get (events : Array (Event N)) (r : ℕ) (n : ZMod N) :
    (maskPrefix events r)[n.val]! = if Sum.inl n ∈ (events.extract 0 r).toList then 1 else 0 := by
  unfold maskPrefix
  change ((events.extract 0 r).foldl put (Array.replicate N 0))[n.val]! = _
  rw [← Array.foldl_toList, fold_put_get _ _ _ (by simp [ZMod.val_lt])]
  rw [getElem!_pos _ _ (by simp [ZMod.val_lt]), Array.getElem_replicate]

private def weight (f : ZMod N → ℝ) (m : ZMod N) (e : Event N) : ℝ :=
  match e with
  | .inl n => f (n + m)
  | .inr _ => 0

private theorem fold_weight (f : ZMod N → ℝ) (m : ZMod N) (xs : List (Event N)) (a : ℝ) :
    xs.foldl (fun t e => t + weight f m e) a = a + (xs.map (weight f m)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons e xs ih => simp [ih, add_assoc]

private theorem weight_sum (f : ZMod N → ℝ) (m : ZMod N) (xs : List (Event N))
    (hn : xs.Nodup) :
    (xs.map (weight f m)).sum =
      ∑ n : ZMod N, if Sum.inl n ∈ xs then f (n+m) else 0 := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have ⟨he, hxs⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons, ih hxs]
    cases e with
    | inr i => simp [weight]
    | inl r =>
      have heq : (∑ n : ZMod N, if n = r then f (n+m) else 0) = f (r+m) := by simp
      change f (r+m) + (∑ n : ZMod N, if Sum.inl n ∈ xs then f (n+m) else 0) = _
      rw [← heq, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : n = r
      · subst n
        simp [he]
      · simp [h]

private theorem width_pos : 0 < blockWidth N := by unfold blockWidth; omega

private theorem index_block {k : ℕ} (hk : k < 2*N) :
    k / blockWidth N < blockWidth N :=
  (Nat.div_lt_iff_lt_mul width_pos).mpr (hk.trans (Nat.lt_succ_sqrt (2*N)))

private theorem residual_size (events : Array (Event N)) {k : ℕ} (hk : k ≤ events.size) :
    (residualEvents events k).size < blockWidth N := by
  rw [residualEvents, Array.size_extract, Nat.min_eq_left hk]
  have hr := Nat.mod_add_div k (blockWidth N)
  rw [Nat.mul_comm (blockWidth N)] at hr
  have hb : k - k / blockWidth N * blockWidth N = k % blockWidth N := by omega
  rw [hb]
  exact Nat.mod_lt k width_pos

private theorem split_extract {α : Type} (xs : Array α) {lo hi : ℕ} (hle : lo ≤ hi) :
    (xs.extract 0 lo).toList ++ (xs.extract lo hi).toList = (xs.extract 0 hi).toList := by
  simp only [Array.toList_extract, List.extract_eq_drop_take', List.drop_zero]
  nth_rw 1 [← Nat.min_eq_left hle, ← List.take_take]
  exact List.take_append_drop _ _

private theorem prefix_nodup (ρ : ZMod N → Score) (δ : Fin N → Score) (k : ℕ) :
    ((eventOrder ρ δ).extract 0 k).toList.Nodup := by
  simp only [Array.toList_extract, List.extract_eq_drop_take', List.drop_zero]
  exact (events_nodup ρ δ).sublist (List.take_sublist _ _)

private theorem table_read (f : ZMod N → ℝ) (events : Array (Event N))
    {b : ℕ} (hb : b < blockWidth N) (m : ZMod N) :
    ((prefixTables f events)[b]!)[m.val]! =
      ∑ n : ZMod N, if Sum.inl n ∈ (events.extract 0 (b*blockWidth N)).toList
        then f (n+m) else 0 := by
  have hread : (prefixTables f events)[b]! = cyclicTable f (maskPrefix events (b*blockWidth N)) := by
    rw [getElem!_pos _ _ (by simpa [prefixTables] using hb)]
    simp only [prefixTables, Array.getElem_ofFn]
  rw [hread, getElem!_pos _ _ (by simp [cyclicTable, ZMod.val_lt])]
  simp only [cyclicTable, Array.getElem_ofFn, ZMod.natCast_zmod_val, mask_get, ite_mul,
    one_mul, zero_mul]

private theorem extra_read (events : Array (Event N)) (f : ZMod N → ℝ)
    (m : ZMod N) (k : ℕ) :
    (residualEvents events k).foldl (fun t e => match e with
      | .inl n => t + f (n+m)
      | .inr _ => t) 0 = ((residualEvents events k).toList.map (weight f m)).sum := by
  have hf : (fun (t : ℝ) (e : Event N) => match e with
      | .inl n => t + f (n+m)
      | .inr _ => t) = (fun t e => t + weight f m e) := by
    funext t e
    cases e <;> simp [weight]
  rw [hf, ← Array.foldl_toList, fold_weight, zero_add]

private theorem query_correct (f : ZMod N → ℝ) (ρ : ZMod N → Score)
    (δ : Fin N → Score) (m : Fin N → ZMod N) (k : Fin (eventOrder ρ δ).size)
    (i : Fin N) (hi : (eventOrder ρ δ)[k] = Sum.inr i) :
    (queryOp f (eventOrder ρ δ) (prefixTables f (eventOrder ρ δ)) m k).value =
      some (i, levelSum f ρ (δ i) (m i)) := by
  have hk : k.val < 2*N := by simpa [events_size] using k.isLt
  have hstart : k.val / blockWidth N * blockWidth N ≤ k.val := Nat.div_mul_le_self _ _
  simp only [queryOp, hi]
  rw [table_read f _ (index_block hk)]
  erw [extra_read (eventOrder ρ δ) f (m i) k.val]
  rw [← weight_sum f _ _ (prefix_nodup ρ δ _), ← List.sum_append, ← List.map_append]
  change some (i, (((eventOrder ρ δ).extract 0 (k.val / blockWidth N * blockWidth N)).toList ++
    ((eventOrder ρ δ).extract (k.val / blockWidth N * blockWidth N) k.val).toList).map
      (weight f (m i)) |>.sum) = _
  rw [split_extract _ hstart, weight_sum f _ _ (prefix_nodup ρ δ _)]
  simp only [levelSum, prefix_data_iff ρ δ k.isLt hi]

private theorem result_size (f : ZMod N → ℝ) (ρ : ZMod N → Score)
    (δ : Fin N → Score) (m : Fin N → ZMod N) :
    (runQueries f ρ δ m).value.size = (eventOrder ρ δ).size := by
  simp [runQueries, Counted.thenDo, Counted.batch, sortOp]

private theorem run_get (f : ZMod N → ℝ) (ρ : ZMod N → Score)
    (δ : Fin N → Score) (m : Fin N → ZMod N) {k : ℕ}
    (hk : k < (runQueries f ρ δ m).value.size) :
    (runQueries f ρ δ m).value[k] =
      (queryOp f (eventOrder ρ δ) (prefixTables f (eventOrder ρ δ)) m
        ⟨k, by simpa [result_size] using hk⟩).value := by
  simp [runQueries, Counted.thenDo, Counted.batch, sortOp, tablesOp, maskOp, fftOp, prefixTables]

private theorem work_bound (f : ZMod N → ℝ) (ρ : ZMod N → Score)
    (δ : Fin N → Score) (m : Fin N → ZMod N) :
    (runQueries f ρ δ m).cost ≤ 200 * blockWidth N * (N+1) * logBudget N := by
  let e := eventOrder ρ δ
  let b := blockWidth N
  let L := logBudget N
  let q := (N+1)*L
  have hb : 1 ≤ b := width_pos
  have hL : 1 ≤ L := by simp [L, logBudget]
  have hQ : N+1 ≤ q := by simpa [q] using Nat.mul_le_mul_left (N+1) hL
  have hq : 1 ≤ q := by omega
  have hbq : q ≤ b*q := by simpa using Nat.mul_le_mul_right q hb
  have hSort : (sortOp ρ δ).cost ≤ 16*b*q := by
    change 8*(2*N+1)*L ≤ _
    have hx : 8*(2*N+1)*L ≤ (16*(N+1))*L := Nat.mul_le_mul_right L (by omega)
    have hy : (16*(N+1))*L = 16*q := by dsimp [q]; ring
    rw [hy] at hx
    exact hx.trans (by nlinarith)
  have hMask (j : ℕ) : (maskOp e j).cost ≤ 13*q := by
    change N+1+6*(e.extract 0 j).size ≤ _
    rw [Array.size_extract, Nat.sub_zero]
    have hmin := Nat.min_le_right j e.size
    have he : e.size = 2*N := events_size ρ δ
    omega
  have hTableEach (i : Fin b) :
      ((maskOp e (i.val*b)).thenDo (fftOp f)).cost ≤ 113*q := by
    change (maskOp e (i.val*b)).cost + 100*(N+1)*L ≤ _
    have he : 100*(N+1)*L = 100*q := by dsimp [q]; ring
    rw [he]
    have := hMask (i.val*b)
    omega
  have hTables : (tablesOp f e).cost ≤ 114*b*q := by
    change b + ∑ i : Fin b, ((maskOp e (i.val*b)).thenDo (fftOp f)).cost ≤ _
    have hsum : (∑ i : Fin b, ((maskOp e (i.val*b)).thenDo (fftOp f)).cost) ≤ b * (113*q) := by
      simpa using (Finset.sum_le_sum (fun i _ => hTableEach i) :
        (∑ i : Fin b, ((maskOp e (i.val*b)).thenDo (fftOp f)).cost) ≤ ∑ _ : Fin b, 113*q)
    have h1 := Nat.mul_le_mul_left b hq
    nlinarith
  have hQueryEach (i : Fin e.size) :
      (queryOp f e (tablesOp f e).value m i).cost ≤ 20*b := by
    have hi := residual_size e i.isLt.le
    simp only [queryOp]
    split <;> dsimp only <;> omega
  have hQuery : (Counted.batch (queryOp f e (tablesOp f e).value m)).cost ≤ 42*b*q := by
    change e.size + ∑ i : Fin e.size, (queryOp f e (tablesOp f e).value m i).cost ≤ _
    have hsum : (∑ i : Fin e.size, (queryOp f e (tablesOp f e).value m i).cost)
        ≤ e.size * (20*b) := by
      simpa using (Finset.sum_le_sum (fun i _ => hQueryEach i) :
        (∑ i : Fin e.size, (queryOp f e (tablesOp f e).value m i).cost) ≤ ∑ _ : Fin e.size, 20*b)
    have he : e.size ≤ 2*q := by
      have he' : e.size = 2*N := events_size ρ δ
      omega
    have hb' := Nat.mul_le_mul_left q hb
    have hbound := Nat.mul_le_mul_right (20*b) he
    nlinarith
  change (sortOp ρ δ).cost + ((tablesOp f e).cost +
    (Counted.batch (queryOp f e (tablesOp f e).value m)).cost) ≤ 200*b*(N+1)*L
  have heq : 200*b*(N+1)*L = 200*b*q := by dsimp [q]; ring
  rw [heq]
  nlinarith

end OMA.S_mo_307388

open OMA.S_mo_307388 in
theorem OMA.solution : type_of% @OMA.S_mo_307388.main := by
  intro N inst f ρ δ m
  dsimp only
  refine ⟨events_size ρ δ, by simp [prefixTables], ?_, work_bound f ρ δ m,
    result_size f ρ δ m, ?_, ?_⟩
  · intro k
    have hk : k.val < 2*N := by simpa [events_size] using k.isLt
    exact ⟨by simpa [prefixTables] using index_block hk, residual_size _ k.isLt.le⟩
  · intro i
    obtain ⟨k, hk, hi⟩ := List.mem_iff_getElem.mp (event_mem ρ δ (Sum.inr i))
    have hk' : k < (eventOrder ρ δ).size := by simpa using hk
    have hi' : (eventOrder ρ δ)[k] = Sum.inr i := by simpa only [Array.getElem_toList] using hi
    have hr : k < (runQueries f ρ δ m).value.size := by simpa [result_size] using hk'
    exact ⟨⟨k, hr⟩, (run_get f ρ δ m hr).trans (query_correct f ρ δ m ⟨k,hk'⟩ i hi')⟩
  · intro k i y hy
    change (runQueries f ρ δ m).value[k.val] = some (i, y) at hy
    rw [run_get f ρ δ m k.isLt] at hy
    let j : Fin (eventOrder ρ δ).size := ⟨k.val, by simpa [result_size] using k.isLt⟩
    change (queryOp f (eventOrder ρ δ) (prefixTables f (eventOrder ρ δ)) m j).value =
      some (i, y) at hy
    cases he : (eventOrder ρ δ)[j] with
    | inl n => simp [queryOp, he] at hy
    | inr i' =>
      rw [query_correct f ρ δ m j i' he] at hy
      cases hy
      rfl
