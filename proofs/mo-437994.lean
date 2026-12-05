import OMAStatements.S_mo_437994

open OMA.S_mo_437994

namespace OMA.X_mo_437994

private lemma readBack (f : List ℤ) (hf : f.length = N) :
    (List.range N).map (fun i => f.getD i 0) = f := by
  apply List.ext_getElem (by simp [hf])
  intro i _ hi
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem f 0 hi

private lemma mulHigh (s : ℕ) (hs : N ≤ s) (f : List ℤ) (hf : f.length = N) :
    mulOneSub s f = f := by
  unfold mulOneSub
  trans (List.range N).map (fun i => f.getD i 0)
  · apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    simp [if_neg (show ¬ s ≤ i by omega)]
  · exact readBack f hf

private lemma divHigh (s : ℕ) (hs : N ≤ s) (f : List ℤ) (hf : f.length = N) :
    divOneSub s f = f := by
  unfold divOneSub
  trans (List.range N).map (fun i => f.getD i 0)
  · apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [Nat.div_eq_of_lt (show i < s by omega)]
    simp
  · exact readBack f hf

private lemma foldSucc (op : List ℤ → ℕ → List ℤ) (f : List ℤ) (n : ℕ) :
    (List.range (n + 1)).foldl op f = op ((List.range n).foldl op f) n := by
  rw [List.range_succ, List.foldl_append]
  rfl

private lemma foldFinish (op : List ℤ → ℕ → List ℤ) (f g : List ℤ) (k : ℕ)
    (hk : k ≤ N) (h : (List.range k).foldl op f = g)
    (fixed : ∀ n, k ≤ n → op g n = g) :
    (List.range N).foldl op f = g := by
  have hs : List.range N = List.range k ++ List.range' k (N - k) := by
    simp only [List.range_eq_range']
    simpa only [zero_add, Nat.add_sub_of_le hk] using
      (List.range'_append_1 (s := 0) (m := k) (n := N - k)).symm
  rw [hs, List.foldl_append, h]
  have ht (l : List ℕ) (hl : ∀ n ∈ l, k ≤ n) : l.foldl op g = g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons, fixed a (hl a (by simp))]
      exact ih (fun n hn => hl n (by simp [hn]))
  exact ht _ (fun _ hn => (List.mem_range'_1.mp hn).1)

private def wStep (i : ℕ) (f : List ℤ) (n : ℕ) : List ℤ :=
  mulOneSub (7 * n + 7 - i) (mulOneSub (7 * n + i) f)

private def topStep (f : List ℤ) (n : ℕ) : List ℤ := mulOneSub (7 * (n + 1)) f

private def bottomStep (f : List ℤ) (n : ℕ) : List ℤ := divOneSub (2 * (n + 1)) f

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma w1 : W 1 = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -7, 5, -2, -1, 3, -7, 11, -11, 7, -3, 0, 5, -11, 15, -15, 11, -5, -1, 7, -15, 22, -22, 15, -7] := by
  change (List.range N).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -7, 5, -2, -1, 3, -7, 11, -11, 7, -3, 0, 5, -11, 15, -15, 11, -5, -1, 7, -15, 22, -22, 15, -7]
  have h0 : (List.range 0).foldl (wStep 1) (one) = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide
  have h1 : (List.range 1).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (wStep 1) (one) 0).trans ?_
    refine (congrArg (fun g => (wStep 1) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -1, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (wStep 1) (one) 1).trans ?_
    refine (congrArg (fun g => (wStep 1) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -2, 1, -1, 0, 1, -2, 3, -3, 1, 0, 0, 1, -3, 3, -2, 1, 0, -1, 1, -2, 3, -2, 1, 0, 0, 1, -2, 2, -1, 0, 0, 0, 1, -1, 1, -1, 0, 0] := by
    refine (foldSucc (wStep 1) (one) 2).trans ?_
    refine (congrArg (fun g => (wStep 1) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -4, 2, -1, 0, 2, -4, 5, -5, 3, -1, -1, 2, -5, 7, -6, 3, -1, 0, 3, -6, 7, -6, 4, -1, -1, 3, -6, 8, -6, 3, -1] := by
    refine (foldSucc (wStep 1) (one) 3).trans ?_
    refine (congrArg (fun g => (wStep 1) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -6, 4, -2, -1, 3, -6, 9, -9, 5, -2, 0, 4, -9, 11, -10, 7, -3, -1, 5, -10, 14, -13, 8, -3] := by
    refine (foldSucc (wStep 1) (one) 4).trans ?_
    refine (congrArg (fun g => (wStep 1) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -7, 5, -2, -1, 3, -7, 11, -10, 6, -3, 0, 5, -10, 13, -13, 9, -4, -1, 6, -13, 18, -17, 11, -5] := by
    refine (foldSucc (wStep 1) (one) 5).trans ?_
    refine (congrArg (fun g => (wStep 1) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -7, 5, -2, -1, 3, -7, 11, -11, 7, -3, 0, 5, -11, 15, -14, 10, -5, -1, 7, -14, 20, -20, 13, -6] := by
    refine (foldSucc (wStep 1) (one) 6).trans ?_
    refine (congrArg (fun g => (wStep 1) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -7, 5, -2, -1, 3, -7, 11, -11, 7, -3, 0, 5, -11, 15, -15, 11, -5, -1, 7, -15, 22, -21, 14, -7] := by
    refine (foldSucc (wStep 1) (one) 7).trans ?_
    refine (congrArg (fun g => (wStep 1) g 7) h7).trans ?_
    decide
  have h9 : (List.range 9).foldl (wStep 1) (one) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -7, 5, -2, -1, 3, -7, 11, -11, 7, -3, 0, 5, -11, 15, -15, 11, -5, -1, 7, -15, 22, -22, 15, -7] := by
    refine (foldSucc (wStep 1) (one) 8).trans ?_
    refine (congrArg (fun g => (wStep 1) g 8) h8).trans ?_
    decide
  refine foldFinish _ _ _ 9 (by decide) h9 ?_
  intro j hj
  unfold wStep
  have ha : N ≤ 7 * j + 1 := by change 60 ≤ _; omega
  have hb : N ≤ 7 * j + 7 - 1 := by change 60 ≤ _; omega
  rw [mulHigh _ ha _ (by decide), mulHigh _ hb _ (by decide)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma w1_top : (List.range N).foldl topStep (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  change (List.range N).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h0 : (List.range 0).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 3, -3, 2, -1, 0, 1, -3, 5, -5, 3, -1, 0, 2, -5, 7, -7, 5, -2, -1, 3, -7, 11, -11, 7, -3, 0, 5, -11, 15, -15, 11, -5, -1, 7, -15, 22, -22, 15, -7] := by
    simpa only [List.range_zero, List.foldl_nil] using w1
  have h1 : (List.range 1).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, 0, -1, 2, -2, 1, 0, 0, 1, -2, 2, -2, 2, -1, -1, 1, -2, 4, -4, 2, -1, 1, 2, -4, 4, -4, 4, -2, -1, 2, -4, 7, -7, 4, -2] := by
    refine (foldSucc (topStep) (W 1) 0).trans ?_
    refine (congrArg (fun g => (topStep) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1, -1, 2, -2, 1, -1, 1, 1, -2, 2, -2, 2, -1, 0, 1, -2, 3, -3, 2, -1] := by
    refine (foldSucc (topStep) (W 1) 1).trans ?_
    refine (congrArg (fun g => (topStep) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, -1, 0, -1, 1, -1, 1, 0, 1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 2, -2, 1, -1] := by
    refine (foldSucc (topStep) (W 1) 2).trans ?_
    refine (congrArg (fun g => (topStep) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 0, -1, 1, -1, 1, 0, 1, 0, -1, 1, -1, 1, 0, 0, 1, -1, 1, -1, 1, -1] := by
    refine (foldSucc (topStep) (W 1) 3).trans ?_
    refine (congrArg (fun g => (topStep) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1, -1, 1, 0] := by
    refine (foldSucc (topStep) (W 1) 4).trans ?_
    refine (congrArg (fun g => (topStep) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0] := by
    refine (foldSucc (topStep) (W 1) 5).trans ?_
    refine (congrArg (fun g => (topStep) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0] := by
    refine (foldSucc (topStep) (W 1) 6).trans ?_
    refine (congrArg (fun g => (topStep) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (topStep) (W 1) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (topStep) (W 1) 7).trans ?_
    refine (congrArg (fun g => (topStep) g 7) h7).trans ?_
    decide
  refine foldFinish _ _ _ 8 (by decide) h8 ?_
  intro j hj
  exact mulHigh _ (by change 60 ≤ _; omega) _ (by decide)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma u1_bottom : U 1 = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 857, -946, 1049, -1152, 1264, -1392, 1536, -1683, 1843, -2022] := by
  change (List.range N).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 857, -946, 1049, -1152, 1264, -1392, 1536, -1683, 1843, -2022]
  have h0 : (List.range 0).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    simpa only [List.range_zero, List.foldl_nil] using w1_top
  have h1 : (List.range 1).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 0).trans ?_
    refine (congrArg (fun g => (bottomStep) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 1, -2, 2, -2, 1, -2, 2, -2, 1, -2, 2, -2, 1, -1, 2, -1, 1, 0, 1, 0, 0, 1, 0, 1, -1, 2, -1, 2, -2, 3, -2, 3, -3, 3, -3, 3, -4, 3, -4, 3, -4, 3, -4, 3, -4, 3, -4, 3, -4, 3, -4, 3, -4, 3] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 1).trans ?_
    refine (congrArg (fun g => (bottomStep) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 3, -3, 3, -4, 4, -5, 4, -5, 5, -6, 5, -6, 6, -6, 6, -6, 6, -6, 6, -5, 6, -5, 5, -4, 5, -3, 4, -2, 3, -1, 2, 0, 1, 1, -1, 2, -2, 3, -3, 4, -5, 5, -6, 6, -7, 7, -9, 8, -10, 9, -11, 10] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 2).trans ?_
    refine (congrArg (fun g => (bottomStep) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 4, -5, 6, -7, 6, -8, 9, -10, 9, -11, 12, -13, 12, -14, 15, -16, 15, -16, 18, -18, 17, -18, 20, -19, 19, -18, 21, -19, 19, -18, 21, -18, 18, -16, 19, -16, 16, -14, 16, -13, 12, -10, 12, -9, 7, -6, 6, -4, 1, 0] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 3).trans ?_
    refine (congrArg (fun g => (bottomStep) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 7, -8, 8, -10, 11, -13, 13, -15, 17, -19, 19, -22, 23, -26, 26, -29, 31, -33, 34, -37, 39, -41, 42, -44, 47, -48, 50, -51, 55, -55, 57, -57, 61, -60, 63, -62, 66, -64, 67, -65, 69, -66, 68, -66, 69, -66, 67, -64] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 4).trans ?_
    refine (congrArg (fun g => (bottomStep) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 9, -11, 13, -15, 15, -18, 21, -23, 24, -28, 31, -35, 35, -40, 44, -48, 49, -55, 60, -64, 66, -72, 78, -83, 85, -91, 99, -103, 106, -112, 121, -124, 129, -134, 144, -147, 152, -156, 168, -169, 174, -178, 190, -190, 196, -198] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 5).trans ?_
    refine (congrArg (fun g => (bottomStep) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 14, -16, 17, -20, 23, -26, 28, -32, 36, -41, 43, -49, 54, -60, 63, -71, 77, -84, 89, -98, 106, -115, 121, -132, 142, -152, 160, -172, 184, -195, 206, -218, 233, -245, 258, -271, 289, -301, 316, -330, 350, -362, 380, -393] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 6).trans ?_
    refine (congrArg (fun g => (bottomStep) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 18, -21, 25, -28, 30, -35, 40, -45, 48, -55, 62, -69, 73, -83, 92, -101, 107, -119, 131, -143, 151, -167, 182, -197, 208, -227, 246, -264, 279, -301, 325, -346, 365, -390, 420, -444, 467, -497, 532, -559, 588, -620] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 7).trans ?_
    refine (congrArg (fun g => (bottomStep) g 7) h7).trans ?_
    decide
  have h9 : (List.range 9).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 26, -29, 32, -37, 42, -48, 52, -59, 67, -75, 81, -92, 102, -113, 122, -136, 150, -165, 177, -196, 214, -234, 250, -275, 298, -323, 346, -376, 406, -438, 467, -503, 542, -580, 617, -662, 709, -755, 802, -854] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 8).trans ?_
    refine (congrArg (fun g => (bottomStep) g 8) h8).trans ?_
    decide
  have h10 : (List.range 10).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 33, -38, 44, -50, 54, -62, 71, -79, 86, -98, 110, -122, 132, -148, 165, -182, 196, -218, 241, -264, 283, -313, 342, -373, 400, -438, 477, -517, 553, -601, 652, -702, 749, -810, 874, -937, 998, -1072] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 9).trans ?_
    refine (congrArg (fun g => (bottomStep) g 9) h9).trans ?_
    decide
  have h11 : (List.range 11).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 45, -51, 56, -64, 73, -82, 90, -102, 115, -128, 140, -157, 175, -194, 211, -235, 260, -286, 310, -343, 376, -412, 445, -489, 533, -581, 626, -683, 742, -804, 864, -938, 1014, -1094, 1173, -1266] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 10).trans ?_
    refine (congrArg (fun g => (bottomStep) g 10) h10).trans ?_
    decide
  have h12 : (List.range 12).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 57, -65, 75, -84, 92, -105, 119, -132, 145, -163, 183, -203, 221, -247, 275, -303, 329, -365, 403, -442, 479, -528, 579, -633, 683, -748, 817, -888, 956, -1043, 1133, -1226, 1318, -1429] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 11).trans ?_
    refine (congrArg (fun g => (bottomStep) g 11) h11).trans ?_
    decide
  have h13 : (List.range 13).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 76, -85, 94, -107, 121, -135, 149, -167, 188, -209, 229, -256, 285, -315, 344, -382, 422, -464, 506, -558, 613, -672, 729, -800, 875, -954, 1032, -1128, 1227, -1333, 1439, -1564] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 12).trans ?_
    refine (congrArg (fun g => (bottomStep) g 12) h12).trans ?_
    decide
  have h14 : (List.range 14).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 95, -108, 123, -137, 151, -170, 192, -213, 234, -262, 293, -324, 354, -394, 437, -481, 525, -580, 640, -702, 763, -839, 921, -1006, 1090, -1194, 1304, -1419, 1534, -1672] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 13).trans ?_
    refine (congrArg (fun g => (bottomStep) g 13) h13).trans ?_
    decide
  have h15 : (List.range 15).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 124, -138, 153, -172, 194, -216, 238, -266, 298, -330, 362, -403, 447, -493, 540, -597, 659, -724, 790, -869, 955, -1045, 1136, -1246, 1362, -1485, 1611, -1758] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 14).trans ?_
    refine (congrArg (fun g => (bottomStep) g 14) h14).trans ?_
    decide
  have h16 : (List.range 16).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 154, -173, 196, -218, 240, -269, 302, -334, 367, -409, 455, -502, 550, -609, 674, -741, 809, -891, 982, -1075, 1170, -1285, 1408, -1537, 1669, -1824] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 15).trans ?_
    refine (congrArg (fun g => (bottomStep) g 15) h15).trans ?_
    decide
  have h17 : (List.range 17).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 197, -219, 242, -271, 304, -337, 371, -413, 460, -508, 558, -618, 684, -753, 824, -908, 1001, -1097, 1197, -1315, 1442, -1576, 1715, -1876] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 16).trans ?_
    refine (congrArg (fun g => (bottomStep) g 16) h16).trans ?_
    decide
  have h18 : (List.range 18).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 243, -272, 306, -339, 373, -416, 464, -512, 563, -624, 692, -762, 834, -920, 1016, -1114, 1216, -1337, 1469, -1606, 1749, -1915] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 17).trans ?_
    refine (congrArg (fun g => (bottomStep) g 17) h17).trans ?_
    decide
  have h19 : (List.range 19).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 307, -340, 375, -418, 466, -515, 567, -628, 697, -768, 842, -929, 1026, -1126, 1231, -1354, 1488, -1628, 1776, -1945] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 18).trans ?_
    refine (congrArg (fun g => (bottomStep) g 18) h18).trans ?_
    decide
  have h20 : (List.range 20).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 376, -419, 468, -517, 569, -631, 701, -772, 847, -935, 1034, -1135, 1241, -1366, 1503, -1645, 1795, -1967] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 19).trans ?_
    refine (congrArg (fun g => (bottomStep) g 19) h19).trans ?_
    decide
  have h21 : (List.range 21).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 469, -518, 571, -633, 703, -775, 851, -939, 1039, -1141, 1249, -1375, 1513, -1657, 1810, -1984] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 20).trans ?_
    refine (congrArg (fun g => (bottomStep) g 20) h20).trans ?_
    decide
  have h22 : (List.range 22).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 572, -634, 705, -777, 853, -942, 1043, -1145, 1254, -1381, 1521, -1666, 1820, -1996] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 21).trans ?_
    refine (congrArg (fun g => (bottomStep) g 21) h21).trans ?_
    decide
  have h23 : (List.range 23).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 706, -778, 855, -944, 1045, -1148, 1258, -1385, 1526, -1672, 1828, -2005] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 22).trans ?_
    refine (congrArg (fun g => (bottomStep) g 22) h22).trans ?_
    decide
  have h24 : (List.range 24).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 856, -945, 1047, -1150, 1260, -1388, 1530, -1676, 1833, -2011] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 23).trans ?_
    refine (congrArg (fun g => (bottomStep) g 23) h23).trans ?_
    decide
  have h25 : (List.range 25).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 857, -946, 1048, -1151, 1262, -1390, 1532, -1679, 1837, -2015] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 24).trans ?_
    refine (congrArg (fun g => (bottomStep) g 24) h24).trans ?_
    decide
  have h26 : (List.range 26).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 857, -946, 1049, -1152, 1263, -1391, 1534, -1681, 1839, -2018] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 25).trans ?_
    refine (congrArg (fun g => (bottomStep) g 25) h25).trans ?_
    decide
  have h27 : (List.range 27).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 857, -946, 1049, -1152, 1264, -1392, 1535, -1682, 1841, -2020] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 26).trans ?_
    refine (congrArg (fun g => (bottomStep) g 26) h26).trans ?_
    decide
  have h28 : (List.range 28).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 857, -946, 1049, -1152, 1264, -1392, 1536, -1683, 1842, -2021] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 27).trans ?_
    refine (congrArg (fun g => (bottomStep) g 27) h27).trans ?_
    decide
  have h29 : (List.range 29).foldl (bottomStep) ((List.range N).foldl topStep (W 1)) = [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10, -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86, 96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470, -519, 573, -635, 707, -779, 857, -946, 1049, -1152, 1264, -1392, 1536, -1683, 1843, -2022] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 1)) 28).trans ?_
    refine (congrArg (fun g => (bottomStep) g 28) h28).trans ?_
    decide
  refine foldFinish _ _ _ 29 (by decide) h29 ?_
  intro j hj
  exact divHigh _ (by change 60 ≤ _; omega) _ (by decide)

set_option maxRecDepth 5000 in
private lemma u1_sq : mul (U 1) (U 1) = [1, -2, 3, -4, 7, -10, 13, -18, 26, -34, 44, -58, 78, -100, 127, -162, 208, -262, 326, -406, 509, -628, 770, -944, 1160, -1412, 1709, -2068, 2504, -3012, 3608, -4318, 5169, -6156, 7307, -8666, 10273, -12132, 14290, -16814, 19771, -23180, 27116, -31688, 37002, -43104, 50119, -58218, 67568, -78266, 90514, -104576, 120720, -139128, 160118, -184104, 211509, -242648, 278028, -318290] := by
  rw [u1_bottom]
  decide

set_option maxRecDepth 5000 in
private lemma u1_cube : mul (mul (U 1) (U 1)) (U 1) = [1, -3, 6, -10, 18, -30, 46, -69, 105, -154, 219, -309, 437, -606, 828, -1124, 1521, -2037, 2702, -3564, 4686, -6117, 7932, -10239, 13177, -16869, 21486, -27268, 34506, -43488, 54593, -68322, 85284, -106107, 131592, -162768, 200864, -247200, 303414, -371559, 454065, -553602, 673429, -817542, 990645, -1197987, 1445874, -1741935, 2095095, -2515401, 3014802, -3607571, 4310328, -5141895, 6124453, -7284237, 8651679, -10261345, 12153669, -14376105] := by
  rw [u1_sq, u1_bottom]
  decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma w2 : W 2 = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -7, 3, 5, -7, -2, 11, -1, -11, 5, 7, -11, -3, 15, -1, -15, 7, 11, -15, -5, 22, -2, -22, 11] := by
  change (List.range N).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -7, 3, 5, -7, -2, 11, -1, -11, 5, 7, -11, -3, 15, -1, -15, 7, 11, -15, -5, 22, -2, -22, 11]
  have h0 : (List.range 0).foldl (wStep 2) (one) = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide
  have h1 : (List.range 1).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (wStep 2) (one) 0).trans ?_
    refine (congrArg (fun g => (wStep 2) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (wStep 2) (one) 1).trans ?_
    refine (congrArg (fun g => (wStep 2) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -2, 1, 1, -2, -1, 3, 0, -3, 1, 1, -3, 0, 3, -1, -2, 1, 1, -2, 0, 3, 0, -2, 1, 1, -2, 0, 2, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0] := by
    refine (foldSucc (wStep 2) (one) 2).trans ?_
    refine (congrArg (fun g => (wStep 2) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -4, 2, 2, -4, -1, 5, -1, -5, 2, 3, -5, -1, 7, -1, -6, 3, 3, -6, -1, 7, 0, -6, 3, 4, -6, -1, 8, -1, -6, 4] := by
    refine (foldSucc (wStep 2) (one) 3).trans ?_
    refine (congrArg (fun g => (wStep 2) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -6, 3, 4, -6, -2, 9, -1, -9, 4, 5, -9, -2, 11, -1, -10, 5, 7, -10, -3, 14, -1, -13, 7] := by
    refine (foldSucc (wStep 2) (one) 4).trans ?_
    refine (congrArg (fun g => (wStep 2) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -7, 3, 5, -7, -2, 11, -1, -10, 5, 6, -10, -3, 13, -1, -13, 6, 9, -13, -4, 18, -2, -17, 9] := by
    refine (foldSucc (wStep 2) (one) 5).trans ?_
    refine (congrArg (fun g => (wStep 2) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -7, 3, 5, -7, -2, 11, -1, -11, 5, 7, -11, -3, 15, -1, -14, 7, 10, -14, -5, 20, -2, -20, 10] := by
    refine (foldSucc (wStep 2) (one) 6).trans ?_
    refine (congrArg (fun g => (wStep 2) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -7, 3, 5, -7, -2, 11, -1, -11, 5, 7, -11, -3, 15, -1, -15, 7, 11, -15, -5, 22, -2, -21, 11] := by
    refine (foldSucc (wStep 2) (one) 7).trans ?_
    refine (congrArg (fun g => (wStep 2) g 7) h7).trans ?_
    decide
  have h9 : (List.range 9).foldl (wStep 2) (one) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -7, 3, 5, -7, -2, 11, -1, -11, 5, 7, -11, -3, 15, -1, -15, 7, 11, -15, -5, 22, -2, -22, 11] := by
    refine (foldSucc (wStep 2) (one) 8).trans ?_
    refine (congrArg (fun g => (wStep 2) g 8) h8).trans ?_
    decide
  refine foldFinish _ _ _ 9 (by decide) h9 ?_
  intro j hj
  unfold wStep
  have ha : N ≤ 7 * j + 2 := by change 60 ≤ _; omega
  have hb : N ≤ 7 * j + 7 - 2 := by change 60 ≤ _; omega
  rw [mulHigh _ ha _ (by decide), mulHigh _ hb _ (by decide)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma w2_top : (List.range N).foldl topStep (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  change (List.range N).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h0 : (List.range 0).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 2, 0, -2, 1, 1, -2, 0, 3, 0, -3, 1, 2, -3, -1, 5, 0, -5, 2, 3, -5, -1, 7, -1, -7, 3, 5, -7, -2, 11, -1, -11, 5, 7, -11, -3, 15, -1, -15, 7, 11, -15, -5, 22, -2, -22, 11] := by
    simpa only [List.range_zero, List.foldl_nil] using w2
  have h1 : (List.range 1).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 1, -1, -1, 2, 0, -2, 1, 1, -2, 0, 2, -1, -2, 1, 2, -2, -1, 4, 0, -4, 2, 2, -4, -1, 4, 0, -4, 2, 4, -4, -2, 7, -1, -7, 4] := by
    refine (foldSucc (topStep) (W 2) 0).trans ?_
    refine (congrArg (fun g => (topStep) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, -1, -1, 1, 0, -1, 0, 1, -1, 0, 1, -1, -1, 1, 1, -1, 0, 2, 0, -2, 1, 1, -2, -1, 2, 1, -2, 1, 2, -2, -1, 3, -1, -3, 2] := by
    refine (foldSucc (topStep) (W 2) 1).trans ?_
    refine (congrArg (fun g => (topStep) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 1, -1, 0, 1, 1, -1, 1, 1, -1, -1, 2, 0, -2, 1] := by
    refine (foldSucc (topStep) (W 2) 2).trans ?_
    refine (congrArg (fun g => (topStep) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 1, -1, 1, 1, -1, 0, 1, 0, -1, 1] := by
    refine (foldSucc (topStep) (W 2) 3).trans ?_
    refine (congrArg (fun g => (topStep) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 1, -1, 0, 1, -1, 0, 1, 0, -1, 1] := by
    refine (foldSucc (topStep) (W 2) 4).trans ?_
    refine (congrArg (fun g => (topStep) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 0, -1, 0, 1, 0, -1, 0] := by
    refine (foldSucc (topStep) (W 2) 5).trans ?_
    refine (congrArg (fun g => (topStep) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0] := by
    refine (foldSucc (topStep) (W 2) 6).trans ?_
    refine (congrArg (fun g => (topStep) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (topStep) (W 2) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (topStep) (W 2) 7).trans ?_
    refine (congrArg (fun g => (topStep) g 7) h7).trans ?_
    decide
  refine foldFinish _ _ _ 8 (by decide) h8 ?_
  intro j hj
  exact mulHigh _ (by change 60 ≤ _; omega) _ (by decide)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma u2_bottom : U 2 = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 369, -408, 457, -499, 546, -601, 669, -730, 796, -874] := by
  change (List.range N).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 369, -408, 457, -499, 546, -601, 669, -730, 796, -874]
  have h0 : (List.range 0).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    simpa only [List.range_zero, List.foldl_nil] using w2_top
  have h1 : (List.range 1).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 0).trans ?_
    refine (congrArg (fun g => (bottomStep) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 0, -1, 1, -2, 0, -1, 1, -2, 0, -1, 1, -1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, -1, 1, -1, 1, -2, 1, -2, 1, -3, 1, -3, 1, -3, 1, -3, 1, -3, 1, -3, 1, -3, 1] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 1).trans ?_
    refine (congrArg (fun g => (bottomStep) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 1, -2, 1, -2, 2, -3, 1, -3, 2, -3, 2, -3, 2, -3, 2, -2, 3, -2, 2, -2, 3, -1, 3, -1, 3, -1, 3, 0, 3, 0, 2, 0, 2, 1, 1, 1, 0, 1, -1, 2, -2, 2, -3, 2, -4, 3, -5, 3, -6, 3, -7, 4] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 2).trans ?_
    refine (congrArg (fun g => (bottomStep) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 1, -2, 3, -4, 2, -4, 4, -5, 3, -5, 5, -7, 4, -6, 7, -7, 5, -7, 8, -8, 7, -7, 10, -8, 8, -7, 11, -8, 9, -7, 12, -7, 9, -6, 11, -7, 8, -5, 10, -5, 6, -4, 7, -4, 3, -2, 4, -2, -1, 0] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 3).trans ?_
    refine (congrArg (fun g => (bottomStep) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 3, -4, 3, -5, 5, -6, 5, -7, 7, -9, 7, -10, 10, -12, 10, -13, 13, -15, 14, -16, 17, -18, 18, -19, 21, -21, 22, -22, 26, -23, 26, -24, 29, -26, 29, -26, 32, -27, 32, -27, 33, -28, 32, -28, 33, -28, 31, -27] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 4).trans ?_
    refine (congrArg (fun g => (bottomStep) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 3, -5, 6, -7, 6, -8, 9, -11, 9, -12, 14, -16, 13, -18, 19, -22, 20, -24, 26, -29, 27, -31, 35, -37, 35, -40, 45, -45, 46, -48, 55, -55, 56, -57, 67, -64, 67, -67, 78, -73, 78, -76, 88, -83, 87, -84] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 5).trans ?_
    refine (congrArg (fun g => (bottomStep) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 6, -7, 7, -9, 10, -12, 11, -14, 16, -18, 17, -22, 23, -27, 26, -31, 33, -38, 37, -43, 46, -51, 51, -58, 62, -67, 69, -75, 81, -86, 89, -95, 104, -107, 113, -118, 129, -131, 140, -143, 157, -158, 168, -170] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 6).trans ?_
    refine (congrArg (fun g => (bottomStep) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 7, -9, 11, -13, 12, -15, 18, -20, 19, -24, 27, -31, 30, -36, 40, -45, 44, -52, 57, -64, 63, -73, 80, -87, 88, -99, 108, -117, 119, -131, 144, -152, 157, -170, 186, -195, 203, -216, 237, -245, 256, -269] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 7).trans ?_
    refine (congrArg (fun g => (bottomStep) g 7) h7).trans ?_
    decide
  have h9 : (List.range 9).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 11, -13, 13, -16, 19, -21, 21, -26, 29, -33, 34, -40, 44, -50, 51, -59, 65, -73, 74, -86, 93, -103, 107, -120, 129, -143, 148, -164, 178, -192, 201, -220, 237, -254, 268, -289, 311, -331, 349, -372] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 8).trans ?_
    refine (congrArg (fun g => (bottomStep) g 8) h8).trans ?_
    decide
  have h10 : (List.range 10).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 13, -16, 20, -22, 22, -27, 31, -35, 36, -42, 48, -54, 55, -64, 72, -80, 82, -95, 105, -116, 120, -136, 149, -165, 170, -191, 209, -227, 237, -262, 285, -308, 323, -353, 383, -411, 431, -467] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 9).trans ?_
    refine (congrArg (fun g => (bottomStep) g 9) h9).trans ?_
    decide
  have h11 : (List.range 11).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 20, -22, 23, -28, 32, -36, 38, -44, 50, -56, 59, -68, 76, -85, 89, -102, 113, -125, 132, -149, 163, -181, 190, -213, 232, -255, 269, -298, 323, -352, 373, -409, 442, -479, 507, -552] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 10).trans ?_
    refine (congrArg (fun g => (bottomStep) g 10) h10).trans ?_
    decide
  have h12 : (List.range 12).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 23, -28, 33, -37, 39, -45, 52, -58, 61, -70, 80, -89, 93, -107, 120, -132, 140, -158, 175, -194, 204, -229, 253, -277, 292, -326, 356, -389, 412, -454, 494, -537, 568, -622] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 11).trans ?_
    refine (congrArg (fun g => (bottomStep) g 11) h11).trans ?_
    decide
  have h13 : (List.range 13).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 33, -37, 40, -46, 53, -59, 63, -72, 82, -91, 97, -111, 124, -137, 147, -165, 183, -203, 216, -242, 267, -293, 313, -348, 380, -417, 445, -491, 534, -583, 621, -681] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 12).trans ?_
    refine (congrArg (fun g => (bottomStep) g 12) h12).trans ?_
    decide
  have h14 : (List.range 14).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 40, -46, 54, -60, 64, -73, 84, -93, 99, -113, 128, -141, 151, -170, 190, -210, 224, -251, 279, -306, 327, -364, 401, -439, 469, -519, 568, -620, 661, -727] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 13).trans ?_
    refine (congrArg (fun g => (bottomStep) g 13) h13).trans ?_
    decide
  have h15 : (List.range 15).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 54, -60, 65, -74, 85, -94, 101, -115, 130, -143, 155, -174, 194, -215, 231, -258, 287, -315, 339, -377, 415, -455, 490, -541, 592, -648, 695, -764] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 14).trans ?_
    refine (congrArg (fun g => (bottomStep) g 14) h14).trans ?_
    decide
  have h16 : (List.range 16).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 65, -74, 86, -95, 102, -116, 132, -145, 157, -176, 198, -219, 235, -263, 294, -322, 347, -386, 427, -468, 504, -557, 613, -670, 719, -792] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 15).trans ?_
    refine (congrArg (fun g => (bottomStep) g 15) h15).trans ?_
    decide
  have h17 : (List.range 17).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 86, -95, 103, -117, 133, -146, 159, -178, 200, -221, 239, -267, 298, -327, 354, -393, 435, -477, 516, -570, 627, -686, 740, -814] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 16).trans ?_
    refine (congrArg (fun g => (bottomStep) g 16) h16).trans ?_
    decide
  have h18 : (List.range 18).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 103, -117, 134, -147, 160, -179, 202, -223, 241, -269, 302, -331, 358, -398, 442, -484, 524, -579, 639, -699, 754, -830] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 17).trans ?_
    refine (congrArg (fun g => (bottomStep) g 17) h17).trans ?_
    decide
  have h19 : (List.range 19).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 134, -147, 161, -180, 203, -224, 243, -271, 304, -333, 362, -402, 446, -489, 531, -586, 647, -708, 766, -843] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 18).trans ?_
    refine (congrArg (fun g => (bottomStep) g 18) h18).trans ?_
    decide
  have h20 : (List.range 20).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 161, -180, 204, -225, 244, -272, 306, -335, 364, -404, 450, -493, 535, -591, 654, -715, 774, -852] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 19).trans ?_
    refine (congrArg (fun g => (bottomStep) g 19) h19).trans ?_
    decide
  have h21 : (List.range 21).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 204, -225, 245, -273, 307, -336, 366, -406, 452, -495, 539, -595, 658, -720, 781, -859] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 20).trans ?_
    refine (congrArg (fun g => (bottomStep) g 20) h20).trans ?_
    decide
  have h22 : (List.range 22).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 245, -273, 308, -337, 367, -407, 454, -497, 541, -597, 662, -724, 785, -864] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 21).trans ?_
    refine (congrArg (fun g => (bottomStep) g 21) h21).trans ?_
    decide
  have h23 : (List.range 23).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 308, -337, 368, -408, 455, -498, 543, -599, 664, -726, 789, -868] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 22).trans ?_
    refine (congrArg (fun g => (bottomStep) g 22) h22).trans ?_
    decide
  have h24 : (List.range 24).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 368, -408, 456, -499, 544, -600, 666, -728, 791, -870] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 23).trans ?_
    refine (congrArg (fun g => (bottomStep) g 23) h23).trans ?_
    decide
  have h25 : (List.range 25).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 369, -408, 456, -499, 545, -601, 667, -729, 793, -872] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 24).trans ?_
    refine (congrArg (fun g => (bottomStep) g 24) h24).trans ?_
    decide
  have h26 : (List.range 26).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 369, -408, 457, -499, 545, -601, 668, -730, 794, -873] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 25).trans ?_
    refine (congrArg (fun g => (bottomStep) g 25) h25).trans ?_
    decide
  have h27 : (List.range 27).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 369, -408, 457, -499, 546, -601, 668, -730, 795, -874] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 26).trans ?_
    refine (congrArg (fun g => (bottomStep) g 26) h26).trans ?_
    decide
  have h28 : (List.range 28).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 369, -408, 457, -499, 546, -601, 669, -730, 795, -874] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 27).trans ?_
    refine (congrArg (fun g => (bottomStep) g 27) h27).trans ?_
    decide
  have h29 : (List.range 29).foldl (bottomStep) ((List.range N).foldl topStep (W 2)) = [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4, -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37, 41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205, -225, 246, -273, 309, -337, 369, -408, 457, -499, 546, -601, 669, -730, 796, -874] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 2)) 28).trans ?_
    refine (congrArg (fun g => (bottomStep) g 28) h28).trans ?_
    decide
  refine foldFinish _ _ _ 29 (by decide) h29 ?_
  intro j hj
  exact divHigh _ (by change 60 ≤ _; omega) _ (by decide)

set_option maxRecDepth 5000 in
private lemma u2_sq : mul (U 2) (U 2) = [1, 0, 0, 0, 2, -2, 2, -2, 5, -6, 7, -8, 15, -18, 21, -26, 38, -46, 56, -68, 92, -112, 134, -162, 210, -252, 300, -362, 452, -540, 641, -764, 933, -1108, 1307, -1546, 1860, -2192, 2569, -3022, 3588, -4200, 4901, -5724, 6730, -7838, 9094, -10562, 12323, -14270, 16480, -19044, 22068, -25432, 29246, -33634, 38750, -44464, 50919, -58308] := by
  rw [u2_bottom]
  decide

set_option maxRecDepth 5000 in
private lemma u2_cube : mul (mul (U 2) (U 2)) (U 2) = [1, 0, 0, 0, 3, -3, 3, -3, 9, -12, 15, -18, 34, -45, 57, -73, 111, -147, 190, -243, 339, -442, 564, -717, 956, -1224, 1545, -1949, 2517, -3177, 3971, -4953, 6261, -7808, 9663, -11934, 14854, -18318, 22461, -27502, 33804, -41289, 50224, -60990, 74211, -89900, 108534, -130836, 157858, -189816, 227622, -272590, 326484, -390000, 464843, -553329, 658476, -781959, 926844, -1097250] := by
  rw [u2_sq, u2_bottom]
  decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma w3 : W 3 = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -7, -7, -1, 5, 11, 5, -2, -11, -11, -2, 7, 15, 7, -3, -15, -15, -2, 11, 22, 11, -4, -22] := by
  change (List.range N).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -7, -7, -1, 5, 11, 5, -2, -11, -11, -2, 7, 15, 7, -3, -15, -15, -2, 11, 22, 11, -4, -22]
  have h0 : (List.range 0).foldl (wStep 3) (one) = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide
  have h1 : (List.range 1).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (wStep 3) (one) 0).trans ?_
    refine (congrArg (fun g => (wStep 3) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (foldSucc (wStep 3) (one) 1).trans ?_
    refine (congrArg (fun g => (wStep 3) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -2, -2, 0, 1, 3, 1, -1, -3, -3, -1, 1, 3, 1, 0, -2, -2, 0, 1, 3, 1, 0, -2, -2, 0, 1, 2, 1, 0, -1, -1, 0, 0, 1, 0, 0, -1] := by
    refine (foldSucc (wStep 3) (one) 2).trans ?_
    refine (congrArg (fun g => (wStep 3) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -4, -4, -1, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -6, -6, -1, 3, 7, 3, -1, -6, -6, 0, 4, 8, 4, 0, -6] := by
    refine (foldSucc (wStep 3) (one) 3).trans ?_
    refine (congrArg (fun g => (wStep 3) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -6, -6, -1, 4, 9, 4, -2, -9, -9, -2, 5, 11, 5, -2, -10, -10, -1, 7, 14, 7, -2, -13] := by
    refine (foldSucc (wStep 3) (one) 4).trans ?_
    refine (congrArg (fun g => (wStep 3) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -7, -7, -1, 5, 11, 5, -2, -10, -10, -2, 6, 13, 6, -3, -13, -13, -2, 9, 18, 9, -3, -17] := by
    refine (foldSucc (wStep 3) (one) 5).trans ?_
    refine (congrArg (fun g => (wStep 3) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -7, -7, -1, 5, 11, 5, -2, -11, -11, -2, 7, 15, 7, -3, -14, -14, -2, 10, 20, 10, -4, -20] := by
    refine (foldSucc (wStep 3) (one) 6).trans ?_
    refine (congrArg (fun g => (wStep 3) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -7, -7, -1, 5, 11, 5, -2, -11, -11, -2, 7, 15, 7, -3, -15, -15, -2, 11, 22, 11, -4, -21] := by
    refine (foldSucc (wStep 3) (one) 7).trans ?_
    refine (congrArg (fun g => (wStep 3) g 7) h7).trans ?_
    decide
  have h9 : (List.range 9).foldl (wStep 3) (one) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -7, -7, -1, 5, 11, 5, -2, -11, -11, -2, 7, 15, 7, -3, -15, -15, -2, 11, 22, 11, -4, -22] := by
    refine (foldSucc (wStep 3) (one) 8).trans ?_
    refine (congrArg (fun g => (wStep 3) g 8) h8).trans ?_
    decide
  refine foldFinish _ _ _ 9 (by decide) h9 ?_
  intro j hj
  unfold wStep
  have ha : N ≤ 7 * j + 3 := by change 60 ≤ _; omega
  have hb : N ≤ 7 * j + 7 - 3 := by change 60 ≤ _; omega
  rw [mulHigh _ ha _ (by decide), mulHigh _ hb _ (by decide)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma w3_top : (List.range N).foldl topStep (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] := by
  change (List.range N).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]
  have h0 : (List.range 0).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 3, 1, 0, -3, -3, 0, 2, 5, 2, -1, -5, -5, -1, 3, 7, 3, -1, -7, -7, -1, 5, 11, 5, -2, -11, -11, -2, 7, 15, 7, -3, -15, -15, -2, 11, 22, 11, -4, -22] := by
    simpa only [List.range_zero, List.foldl_nil] using w3
  have h1 : (List.range 1).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 2, 1, -1, -2, -2, -1, 1, 2, 1, 0, -2, -2, 0, 2, 4, 2, -1, -4, -4, -1, 2, 4, 2, -1, -4, -4, 0, 4, 7, 4, -1, -7] := by
    refine (foldSucc (topStep) (W 3) 0).trans ?_
    refine (congrArg (fun g => (topStep) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1, 1, 1, 1, 0, -1, -1, 0, 1, 2, 1, 0, -2, -2, 0, 1, 2, 1, -1, -2, -2, 0, 2, 3, 2, 0, -3] := by
    refine (foldSucc (topStep) (W 3) 1).trans ?_
    refine (congrArg (fun g => (topStep) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1, 0, 1, 0, 0, -1, -1, 0, 1, 1, 1, 0, -1, -1, 0, 1, 1, 1, 0, -1, -1, 1, 1, 2, 1, 0, -2] := by
    refine (foldSucc (topStep) (W 3) 2).trans ?_
    refine (congrArg (fun g => (topStep) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 0, 1, 1, 1, 0, -1, -1, 1, 1, 1, 1, 1, -1] := by
    refine (foldSucc (topStep) (W 3) 3).trans ?_
    refine (congrArg (fun g => (topStep) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, -1, -1, 1, 1, 1, 1, 1, -1] := by
    refine (foldSucc (topStep) (W 3) 4).trans ?_
    refine (congrArg (fun g => (topStep) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 1, 0, 1, 0, 1, -1] := by
    refine (foldSucc (topStep) (W 3) 5).trans ?_
    refine (congrArg (fun g => (topStep) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, -1] := by
    refine (foldSucc (topStep) (W 3) 6).trans ?_
    refine (congrArg (fun g => (topStep) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (topStep) (W 3) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] := by
    refine (foldSucc (topStep) (W 3) 7).trans ?_
    refine (congrArg (fun g => (topStep) g 7) h7).trans ?_
    decide
  refine foldFinish _ _ _ 8 (by decide) h8 ?_
  intro j hj
  exact mulHigh _ (by change 60 ≤ _; omega) _ (by decide)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma u3_bottom : U 3 = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 661, -730, 805, -883, 976, -1073, 1182, -1293, 1423, -1562] := by
  change (List.range N).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 661, -730, 805, -883, 976, -1073, 1182, -1293, 1423, -1562]
  have h0 : (List.range 0).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] := by
    simpa only [List.range_zero, List.foldl_nil] using w3_top
  have h1 : (List.range 1).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -1, 1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 0).trans ?_
    refine (congrArg (fun g => (bottomStep) g 0) h0).trans ?_
    decide
  have h2 : (List.range 2).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 1, -2, 1, -2, 1, -3, 1, -2, 1, -2, 1, -1, 1, -1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 0, 2, 0, 2, -1, 2, -1, 2, -2, 2, -2, 2, -3, 2, -3, 2, -4, 2, -4, 2, -5, 2, -5, 2, -5, 2, -5, 2, -4, 2] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 1).trans ?_
    refine (congrArg (fun g => (bottomStep) g 1) h1).trans ?_
    decide
  have h3 : (List.range 3).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 2, -3, 2, -4, 3, -4, 3, -5, 3, -5, 4, -5, 4, -5, 4, -5, 5, -4, 5, -4, 5, -3, 5, -2, 5, -2, 4, -1, 4, 0, 3, 0, 2, 1, 1, 2, 0, 2, -2, 3, -3, 4, -5, 4, -7, 5, -8, 6, -10, 6, -11, 7] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 2).trans ?_
    refine (congrArg (fun g => (bottomStep) g 2) h2).trans ?_
    decide
  have h4 : (List.range 4).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 3, -5, 4, -5, 5, -7, 6, -8, 7, -10, 8, -10, 9, -12, 11, -12, 12, -14, 13, -13, 14, -14, 16, -14, 16, -15, 17, -13, 17, -14, 18, -13, 17, -13, 17, -11, 15, -11, 15, -9, 12, -9, 10, -6, 7, -5, 5, -3, 1, -2] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 3).trans ?_
    refine (congrArg (fun g => (bottomStep) g 3) h3).trans ?_
    decide
  have h5 : (List.range 5).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 5, -6, 6, -8, 8, -10, 10, -13, 12, -15, 14, -18, 17, -20, 20, -24, 23, -26, 26, -29, 30, -32, 33, -35, 37, -37, 40, -40, 44, -42, 47, -45, 50, -46, 52, -48, 55, -49, 56, -51, 57, -51, 57, -51, 57, -51, 56, -51] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 4).trans ?_
    refine (congrArg (fun g => (bottomStep) g 4) h4).trans ?_
    decide
  have h6 : (List.range 6).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 7, -9, 9, -11, 12, -15, 15, -18, 18, -23, 23, -26, 27, -33, 32, -37, 38, -44, 45, -50, 51, -58, 60, -63, 67, -73, 76, -79, 85, -89, 95, -96, 103, -106, 115, -112, 123, -124, 133, -130, 142, -140, 152, -147, 159, -157] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 5).trans ?_
    refine (congrArg (fun g => (bottomStep) g 5) h5).trans ?_
    decide
  have h7 : (List.range 7).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 10, -12, 13, -16, 17, -20, 21, -26, 27, -31, 33, -39, 40, -46, 48, -56, 58, -66, 68, -78, 81, -89, 94, -104, 109, -118, 125, -135, 143, -152, 161, -172, 183, -190, 204, -213, 227, -234, 251, -258, 277, -282, 302, -309] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 6).trans ?_
    refine (congrArg (fun g => (bottomStep) g 6) h6).trans ?_
    decide
  have h8 : (List.range 8).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 14, -17, 18, -21, 23, -28, 30, -34, 37, -44, 46, -52, 56, -65, 69, -78, 82, -95, 99, -110, 117, -132, 139, -152, 162, -179, 189, -204, 217, -237, 252, -268, 286, -308, 326, -344, 368, -390, 416, -434, 464, -488] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 7).trans ?_
    refine (congrArg (fun g => (bottomStep) g 7) h7).trans ?_
    decide
  have h9 : (List.range 9).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 19, -22, 24, -29, 32, -36, 40, -47, 50, -57, 62, -71, 77, -87, 93, -107, 114, -127, 136, -154, 163, -181, 194, -215, 229, -251, 267, -294, 314, -339, 363, -395, 419, -451, 482, -517, 552, -588, 627, -669] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 8).trans ?_
    refine (congrArg (fun g => (bottomStep) g 8) h8).trans ?_
    decide
  have h10 : (List.range 10).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 25, -30, 33, -37, 42, -49, 53, -60, 66, -76, 83, -93, 101, -116, 125, -139, 151, -171, 183, -203, 219, -245, 262, -288, 309, -343, 367, -399, 429, -471, 502, -544, 583, -633, 677, -727, 778, -840] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 9).trans ?_
    refine (congrArg (fun g => (bottomStep) g 9) h9).trans ?_
    decide
  have h11 : (List.range 11).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 34, -38, 43, -50, 55, -62, 69, -79, 87, -98, 107, -122, 133, -148, 162, -183, 198, -220, 239, -267, 288, -318, 343, -381, 410, -449, 484, -533, 571, -623, 670, -731, 784, -849, 911, -988] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 10).trans ?_
    refine (congrArg (fun g => (bottomStep) g 10) h10).trans ?_
    decide
  have h12 : (List.range 12).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 44, -51, 56, -63, 71, -81, 90, -101, 111, -127, 139, -154, 170, -192, 209, -232, 254, -284, 308, -340, 369, -411, 445, -487, 528, -584, 627, -686, 741, -812, 874, -950, 1022, -1115] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 11).trans ?_
    refine (congrArg (fun g => (bottomStep) g 11) h11).trans ?_
    decide
  have h13 : (List.range 13).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 57, -64, 72, -82, 92, -103, 114, -130, 143, -159, 176, -198, 217, -241, 265, -296, 323, -357, 389, -433, 471, -517, 563, -622, 672, -737, 798, -876, 946, -1032, 1114, -1218] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 12).trans ?_
    refine (congrArg (fun g => (bottomStep) g 12) h12).trans ?_
    decide
  have h14 : (List.range 14).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 73, -83, 93, -104, 116, -132, 146, -162, 180, -203, 223, -247, 273, -305, 334, -369, 404, -450, 491, -539, 589, -652, 707, -775, 843, -927, 1004, -1096, 1187, -1301] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 13).trans ?_
    refine (congrArg (fun g => (bottomStep) g 13) h13).trans ?_
    decide
  have h15 : (List.range 15).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 94, -105, 117, -133, 148, -164, 183, -206, 227, -252, 279, -311, 342, -378, 415, -462, 506, -556, 609, -674, 733, -805, 878, -965, 1049, -1147, 1245, -1365] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 14).trans ?_
    refine (congrArg (fun g => (bottomStep) g 14) h14).trans ?_
    decide
  have h16 : (List.range 16).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 118, -134, 149, -165, 185, -208, 230, -255, 283, -316, 348, -384, 423, -471, 517, -568, 624, -691, 753, -827, 904, -995, 1084, -1185, 1290, -1416] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 15).trans ?_
    refine (congrArg (fun g => (bottomStep) g 15) h15).trans ?_
    decide
  have h17 : (List.range 17).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 150, -166, 186, -209, 232, -257, 286, -319, 352, -389, 429, -477, 525, -577, 635, -703, 768, -844, 924, -1017, 1110, -1215, 1325, -1454] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 16).trans ?_
    refine (congrArg (fun g => (bottomStep) g 16) h16).trans ?_
    decide
  have h18 : (List.range 18).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 187, -210, 233, -258, 288, -321, 355, -392, 433, -482, 531, -583, 643, -712, 779, -856, 939, -1034, 1130, -1237, 1351, -1484] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 17).trans ?_
    refine (congrArg (fun g => (bottomStep) g 17) h17).trans ?_
    decide
  have h19 : (List.range 19).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 234, -259, 289, -322, 357, -394, 436, -485, 535, -588, 649, -718, 787, -865, 950, -1046, 1145, -1254, 1371, -1506] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 18).trans ?_
    refine (congrArg (fun g => (bottomStep) g 18) h18).trans ?_
    decide
  have h20 : (List.range 20).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 290, -323, 358, -395, 438, -487, 538, -591, 653, -723, 793, -871, 958, -1055, 1156, -1266, 1386, -1523] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 19).trans ?_
    refine (congrArg (fun g => (bottomStep) g 19) h19).trans ?_
    decide
  have h21 : (List.range 21).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 359, -396, 439, -488, 540, -593, 656, -726, 797, -876, 964, -1061, 1164, -1275, 1397, -1535] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 20).trans ?_
    refine (congrArg (fun g => (bottomStep) g 20) h20).trans ?_
    decide
  have h22 : (List.range 22).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 440, -489, 541, -594, 658, -728, 800, -879, 968, -1066, 1170, -1281, 1405, -1544] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 21).trans ?_
    refine (congrArg (fun g => (bottomStep) g 21) h21).trans ?_
    decide
  have h23 : (List.range 23).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 542, -595, 659, -729, 802, -881, 971, -1069, 1174, -1286, 1411, -1550] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 22).trans ?_
    refine (congrArg (fun g => (bottomStep) g 22) h22).trans ?_
    decide
  have h24 : (List.range 24).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 660, -730, 803, -882, 973, -1071, 1177, -1289, 1415, -1555] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 23).trans ?_
    refine (congrArg (fun g => (bottomStep) g 23) h23).trans ?_
    decide
  have h25 : (List.range 25).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 661, -730, 804, -883, 974, -1072, 1179, -1291, 1418, -1558] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 24).trans ?_
    refine (congrArg (fun g => (bottomStep) g 24) h24).trans ?_
    decide
  have h26 : (List.range 26).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 661, -730, 805, -883, 975, -1073, 1180, -1292, 1420, -1560] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 25).trans ?_
    refine (congrArg (fun g => (bottomStep) g 25) h25).trans ?_
    decide
  have h27 : (List.range 27).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 661, -730, 805, -883, 976, -1073, 1181, -1293, 1421, -1561] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 26).trans ?_
    refine (congrArg (fun g => (bottomStep) g 26) h26).trans ?_
    decide
  have h28 : (List.range 28).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 661, -730, 805, -883, 976, -1073, 1182, -1293, 1422, -1562] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 27).trans ?_
    refine (congrArg (fun g => (bottomStep) g 27) h27).trans ?_
    decide
  have h29 : (List.range 29).foldl (bottomStep) ((List.range N).foldl topStep (W 3)) = [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8, -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64, 74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360, -396, 441, -489, 543, -595, 661, -730, 805, -883, 976, -1073, 1182, -1293, 1423, -1562] := by
    refine (foldSucc (bottomStep) ((List.range N).foldl topStep (W 3)) 28).trans ?_
    refine (congrArg (fun g => (bottomStep) g 28) h28).trans ?_
    decide
  refine foldFinish _ _ _ 29 (by decide) h29 ?_
  intro j hj
  exact divHigh _ (by change 60 ≤ _; omega) _ (by decide)

set_option maxRecDepth 5000 in
private lemma u3_sq : mul (U 3) (U 3) = [1, 0, 2, -2, 3, -4, 7, -8, 13, -16, 23, -30, 40, -50, 68, -84, 109, -136, 175, -216, 272, -334, 417, -510, 628, -762, 936, -1130, 1370, -1648, 1991, -2380, 2855, -3400, 4060, -4818, 5717, -6754, 7993, -9408, 11074, -12994, 15252, -17834, 20848, -24304, 28332, -32936, 38261, -44352, 51404, -59434, 68665, -79202, 91305, -105058, 120798, -138686, 159132, -182314] := by
  rw [u3_bottom]
  decide

set_option maxRecDepth 5000 in
private lemma u3_cube : mul (mul (U 3) (U 3)) (U 3) = [1, 0, 3, -3, 6, -9, 16, -21, 36, -49, 75, -105, 151, -207, 294, -394, 543, -726, 980, -1293, 1719, -2246, 2946, -3813, 4941, -6342, 8145, -10365, 13188, -16674, 21052, -26424, 33132, -41339, 51501, -63891, 79122, -97644, 120294, -147696, 181041, -221292, 270011, -328587, 399213, -483876, 585531, -706983, 852272, -1025394, 1231788, -1476921, 1768245, -2113419, 2522334, -3005448, 3576240, -4248974, 5041611, -5973468] := by
  rw [u3_sq, u3_bottom]
  decide

end OMA.X_mo_437994

open OMA.X_mo_437994

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem OMA.solution : type_of% @OMA.S_mo_437994.main := by
  change mul (mul (mul (U 2) (U 2)) (U 2)) (U 3) =
    add (mul (U 1) (mul (mul (U 3) (U 3)) (U 3)))
      (shift 1 (mul (mul (mul (U 1) (U 1)) (U 1)) (U 2)))
  rw [u2_cube, u3_cube, u1_cube, u1_bottom, u2_bottom, u3_bottom]
  decide
