import OMAStatements.S_mo_511701

namespace OMA.Book511701

open Set
open OMA.S_mo_511701

noncomputable section

private abbrev P := WithLp 2 (ℝ × ℝ)

private def xy (r h : ℝ) : P := WithLp.toLp 2 (r, h)

private lemma xy_fst (r h : ℝ) : (xy r h).fst = r := rfl
private lemma xy_snd (r h : ℝ) : (xy r h).snd = h := rfl

private lemma dist_sq (p q : P) :
    dist p q ^ 2 = (p.fst - q.fst) ^ 2 + (p.snd - q.snd) ^ 2 := by
  rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), Real.dist_eq, Real.dist_eq]
  simp [sq_abs]

private def raw (i : Fin 3) (r h : ℝ) : Fin 3 → P :=
  fun k => xy (if i = k then r else -r) h

private lemma dist_raw (i j : Fin 3) (r s h k : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (raw i r h) (raw j s k) = Real.sqrt ((if i = j then r - s else r + s)^2 + (h-k)^2) := by
  let D := Real.sqrt ((if i = j then r - s else r + s)^2 + (h-k)^2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D^2 = (if i = j then r - s else r + s)^2 + (h-k)^2 :=
    Real.sq_sqrt (by positivity)
  change dist (raw i r h) (raw j s k) = D
  have at_i : dist (raw i r h i) (raw j s k i) = D := by
    apply (sq_eq_sq₀ dist_nonneg hD).mp
    rw [dist_sq, hD2]
    by_cases hij : i = j
    · subst j
      simp [raw, xy_fst, xy_snd]
    · simp only [raw, xy_fst, xy_snd, if_neg hij, if_neg (Ne.symm hij), if_true]
      ring
  refine le_antisymm ((dist_pi_le_iff hD).2 ?_) (at_i ▸ dist_le_pi_dist _ _ i)
  intro a
  apply (sq_le_sq₀ dist_nonneg hD).mp
  rw [dist_sq, hD2]
  rcases eq_or_ne i j with rfl | hij
  · by_cases ha : i = a <;> simp [raw, xy_fst, xy_snd, ha] <;> nlinarith
  · rw [if_neg hij]
    by_cases ha : i = a <;> by_cases hb : j = a
    · exact (hij (ha.trans hb.symm)).elim
    all_goals
      simp only [raw, xy_fst, xy_snd, hij, ha, hb, if_true, if_false]
      nlinarith [mul_nonneg hr hs]

private lemma isometry_raw (i : Fin 3) :
    Isometry (fun p : P => raw i p.fst p.snd) := by
  apply Isometry.of_dist_eq
  intro p q
  have same_sq (j : Fin 3) :
      dist (raw i p.fst p.snd j) (raw i q.fst q.snd j)^2 = dist p q ^ 2 := by
    rw [dist_sq, dist_sq]
    simp only [raw, xy_fst, xy_snd]
    split_ifs <;> ring
  have same (j : Fin 3) :
      dist (raw i p.fst p.snd j) (raw i q.fst q.snd j) = dist p q :=
    sq_eq_sq₀ dist_nonneg dist_nonneg |>.mp (same_sq j)
  exact le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun j => (same j).le)
    ((same i) ▸ dist_le_pi_dist _ _ i)

private def page (i : Fin 3) : Set (Fin 3 → P) :=
  (fun p : P => raw i p.fst p.snd) '' {p | 0 ≤ p.fst}

private def BookSet : Set (Fin 3 → P) := ⋃ i : Fin 3, page i

private abbrev Book := ↥BookSet

private lemma closed_book : IsClosed BookSet := by
  apply isClosed_iUnion_of_finite
  intro i
  apply (isometry_raw i).isClosedEmbedding.isClosedMap
  exact isClosed_le continuous_const (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ))

private instance : LocallyCompactSpace Book :=
  closed_book.locallyCompactSpace

private def pt (i : Fin 3) (r h : ℝ) (hr : 0 ≤ r) : Book :=
  ⟨raw i r h, mem_iUnion.mpr ⟨i, xy r h, hr, rfl⟩⟩

private lemma rep (p : Book) : ∃ (i : Fin 3) (r h : ℝ) (hr : 0 ≤ r), p = pt i r h hr := by
  obtain ⟨i, u, hu, e⟩ := mem_iUnion.mp p.property
  exact ⟨i, u.fst, u.snd, hu, Subtype.ext e.symm⟩

private lemma seam (i j : Fin 3) (h : ℝ) : pt i 0 h (by rfl) = pt j 0 h (by rfl) := by
  apply Subtype.ext
  funext k
  simp [pt, raw]

private lemma book_sq (i j : Fin 3) (r s h k : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (pt i r h hr) (pt j s k hs)^2 =
      (if i = j then r - s else r + s)^2 + (h-k)^2 := by
  change dist (raw i r h) (raw j s k)^2 = _
  rw [dist_raw i j r s h k hr hs, Real.sq_sqrt (by positivity)]

private def flat (i j : Fin 3) (p : P) : Book :=
  if hp : 0 ≤ p.fst then pt i p.fst p.snd hp else pt j (-p.fst) p.snd (by linarith)

private lemma flat_pos (i j : Fin 3) (r h : ℝ) (hr : 0 ≤ r) :
    flat i j (xy r h) = pt i r h hr := dif_pos hr

private lemma flat_neg (i j : Fin 3) (r h : ℝ) (hr : 0 ≤ r) :
    flat i j (xy (-r) h) = pt j r h hr := by
  rcases eq_or_lt_of_le hr with rfl | hp
  · rw [neg_zero, flat_pos i j 0 h le_rfl, seam i j]
  · have hn : ¬ 0 ≤ (xy (-r) h).fst := by rw [xy_fst]; linarith
    rw [flat, dif_neg hn]
    simp only [xy_fst, xy_snd, neg_neg]

private lemma isometry_flat {i j : Fin 3} (hij : i ≠ j) : Isometry (flat i j) := by
  apply Isometry.of_dist_eq
  intro p q
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq]
  by_cases hp : 0 ≤ p.fst <;> by_cases hq : 0 ≤ q.fst
  · rw [flat, dif_pos hp, flat, dif_pos hq, book_sq, if_pos rfl]
  · rw [flat, dif_pos hp, flat, dif_neg hq, book_sq, if_neg hij]
    ring
  · rw [flat, dif_neg hp, flat, dif_pos hq, book_sq, if_neg (Ne.symm hij)]
    ring
  · rw [flat, dif_neg hp, flat, dif_neg hq, book_sq, if_pos rfl]
    ring

private lemma in_flat {i j : Fin 3} (p : Book) (k : Fin 3) (r h : ℝ)
    (hr : 0 ≤ r) (e : p = pt k r h hr) (hk : k = i ∨ k = j) :
    p ∈ range (flat i j) := by
  rcases hk with rfl | rfl
  · exact ⟨xy r h, (flat_pos _ _ _ _ _).trans e.symm⟩
  · exact ⟨xy (-r) h, (flat_neg _ _ _ _ _).trans e.symm⟩

private lemma exists_other (i : Fin 3) : ∃ j : Fin 3, i ≠ j := by
  by_cases h : i = 0
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, h⟩

private lemma pair_flat (p q : Book) :
    ∃ (i j : Fin 3), i ≠ j ∧ p ∈ range (flat i j) ∧ q ∈ range (flat i j) := by
  obtain ⟨i, r, h, hr, ei⟩ := rep p
  obtain ⟨j, s, k, hs, ej⟩ := rep q
  rcases eq_or_ne i j with rfl | hne
  · obtain ⟨j, hne⟩ := exists_other i
    exact ⟨i, j, hne, in_flat _ _ _ _ hr ei (Or.inl rfl), in_flat _ _ _ _ hs ej (Or.inl rfl)⟩
  · exact ⟨i, j, hne, in_flat _ _ _ _ hr ei (Or.inl rfl), in_flat _ _ _ _ hs ej (Or.inr rfl)⟩

private lemma length_book : LengthSpace Book := by
  intro p q ε hε
  obtain ⟨i, j, hij, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := pair_flat p q
  let γ : ℝ → Book := fun t => flat i j (u + t • (v - u))
  have hl : LipschitzWith ‖v - u‖₊ γ := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    dsimp only [γ]
    rw [(isometry_flat hij).dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
      norm_smul, Real.norm_eq_abs, Real.dist_eq]
    simp [mul_comm]
  refine ⟨γ, hl.continuous.continuousOn, by simp [γ], ?_, ?_⟩
  · change flat i j (u + 1 • (v - u)) = flat i j v
    congr 1
    module
  · have hv := hl.lipschitzOnWith (s := (univ : Set ℝ))
    have hbound := hv.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1)
      (mapsTo_univ _ _)
    rw [Function.comp_id, eVariationOn_id_Icc] at hbound
    simpa [(isometry_flat hij).dist_eq, dist_comm u v, dist_eq_norm] using
      hbound.trans (show (‖v - u‖₊ : ENNReal) * ENNReal.ofReal (1 - 0) ≤
        ENNReal.ofReal (‖v - u‖ + ε) by
        simp only [sub_zero, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le))

private lemma edge_dist {p : Book} (a : Edge Book p) {t : ℝ} (ht : t ∈ Icc 0 a.len) :
    dist p (a.path t) = t := by
  have he := a.arc 0 ⟨le_rfl, a.len_pos.le⟩ t ht
  simpa only [a.start, zero_sub, abs_neg, abs_of_nonneg ht.1] using he

private lemma page_at_side (i : Fin 3) (r h : ℝ) (hr : 0 ≤ r) (q : Book)
    (hd : dist (pt i r h hr) q < r) :
    ∃ (s k : ℝ) (hs : 0 ≤ s), q = pt i s k hs := by
  obtain ⟨j, s, k, hs, rfl⟩ := rep q
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨s, k, hs, rfl⟩
  · have he := book_sq i j r s h k hr hs
    have hle : r ≤ dist (pt i r h hr) (pt j s k hs) := by
      apply (sq_le_sq₀ hr dist_nonneg).mp
      rw [he, if_neg hij]
      nlinarith [sq_nonneg s, sq_nonneg (h - k), mul_nonneg hr hs]
    linarith

private lemma page_from_seam (j : Fin 3) (h : ℝ) {p : Book}
    (hp0 : p = pt j 0 h le_rfl)
    (a : Edge Book p) {T : ℝ} (hT : T ∈ Icc 0 a.len)
    {s k : ℝ} (hs : 0 ≤ s) (he : a.path T = pt j s k hs)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ (r y : ℝ) (hr : 0 ≤ r), a.path t = pt j r y hr := by
  obtain ⟨i, r, y, hr, hf⟩ := rep (a.path t)
  by_cases hij : i = j
  · subst i
    exact ⟨r, y, hr, hf⟩
  obtain rfl | hp := eq_or_lt_of_le hr
  · exact ⟨0, y, le_rfl, hf.trans (seam i j y)⟩
  have hd₁ : dist (pt j 0 h le_rfl) (pt j 0 y le_rfl) <
      dist (pt j 0 h le_rfl) (pt i r y hr) := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [book_sq, book_sq, if_pos rfl, if_neg (Ne.symm hij)]
    nlinarith [sq_pos_of_pos hp]
  have hd₂ : dist (pt j 0 y le_rfl) (pt j s k hs) ≤
      dist (pt i r y hr) (pt j s k hs) := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [book_sq, book_sq, if_pos rfl, if_neg hij]
    nlinarith [sq_nonneg r, mul_nonneg hr hs]
  have hs' : t ∈ Icc 0 a.len := ⟨ht.1, ht.2.trans hT.2⟩
  have hot := edge_dist a hs'
  have hoT := edge_dist a hT
  have htT := a.arc t hs' T hT
  rw [hf] at hot
  rw [he] at hoT
  have Hot := (congrArg (fun z => dist z (pt i r y hr)) hp0).symm.trans hot
  have HoT := (congrArg (fun z => dist z (pt j s k hs)) hp0).symm.trans hoT
  rw [hf, he, abs_of_nonpos (sub_nonpos.mpr ht.2)] at htT
  have htri := dist_triangle (pt j 0 h le_rfl) (pt j 0 y le_rfl) (pt j s k hs)
  linarith

private lemma pair_initial_flat {p : Book} (a b : Edge Book p) :
    ∃ (i j : Fin 3) (T : ℝ), i ≠ j ∧ 0 < T ∧ T ≤ a.len ∧ T ≤ b.len ∧
      MapsTo a.path (Icc 0 T) (range (flat i j)) ∧
      MapsTo b.path (Icc 0 T) (range (flat i j)) := by
  obtain ⟨i, r, h, hr, rfl⟩ := rep p
  rcases eq_or_lt_of_le hr with rfl | hp
  · let T := min a.len b.len / 2
    have hT : 0 < T := div_pos (lt_min a.len_pos b.len_pos) (by norm_num)
    have ha : T ≤ a.len := (by dsimp [T]; linarith [min_le_left a.len b.len, a.len_pos])
    have hb : T ≤ b.len := (by dsimp [T]; linarith [min_le_right a.len b.len, b.len_pos])
    obtain ⟨j, s, k, hs, he⟩ := rep (a.path T)
    obtain ⟨l, t, y, ht, hf⟩ := rep (b.path T)
    have h₁ {x : ℝ} (hx : x ∈ Icc 0 T) := page_from_seam j h (seam i j h) a ⟨hT.le, ha⟩ hs he hx
    have h₂ {x : ℝ} (hx : x ∈ Icc 0 T) := page_from_seam l h (seam i l h) b ⟨hT.le, hb⟩ ht hf hx
    rcases eq_or_ne j l with rfl | hne
    · obtain ⟨l, hne⟩ := exists_other j
      refine ⟨j, l, T, hne, hT, ha, hb, ?_, ?_⟩
      · intro x hx
        obtain ⟨u, v, hu, eq⟩ := h₁ hx
        exact in_flat _ _ _ _ hu eq (Or.inl rfl)
      · intro x hx
        obtain ⟨u, v, hu, eq⟩ := h₂ hx
        exact in_flat _ _ _ _ hu eq (Or.inl rfl)
    · refine ⟨j, l, T, hne, hT, ha, hb, ?_, ?_⟩
      · intro x hx
        obtain ⟨u, v, hu, eq⟩ := h₁ hx
        exact in_flat _ _ _ _ hu eq (Or.inl rfl)
      · intro x hx
        obtain ⟨u, v, hu, eq⟩ := h₂ hx
        exact in_flat _ _ _ _ hu eq (Or.inr rfl)
  · let T := min (min a.len b.len) r / 2
    have hT : 0 < T := div_pos (lt_min (lt_min a.len_pos b.len_pos) hp) (by norm_num)
    have ha : T ≤ a.len := by dsimp [T]; linarith [min_le_left (min a.len b.len) r, min_le_left a.len b.len, a.len_pos]
    have hb : T ≤ b.len := by dsimp [T]; linarith [min_le_left (min a.len b.len) r, min_le_right a.len b.len, b.len_pos]
    have hTr : T < r := by dsimp [T]; linarith [min_le_right (min a.len b.len) r]
    obtain ⟨j, hne⟩ := exists_other i
    have hnear (c : Edge Book (pt i r h hr)) (hc : T ≤ c.len) :
        MapsTo c.path (Icc 0 T) (range (flat i j)) := by
      intro x hx
      have hd : dist (pt i r h hr) (c.path x) < r :=
        (edge_dist c ⟨hx.1, hx.2.trans hc⟩).trans_lt (hx.2.trans_lt hTr)
      obtain ⟨s, k, hs, eq⟩ := page_at_side i r h hr _ hd
      exact in_flat _ _ _ _ hs eq (Or.inl rfl)
    exact ⟨i, j, T, hne, hT, ha, hb, hnear a ha, hnear b hb⟩

private lemma flat_edge {p : Book} (a : Edge Book p) {i j : Fin 3} (hij : i ≠ j)
    {T : ℝ} (hT : 0 < T) (ha : T ≤ a.len)
    (hmap : MapsTo a.path (Icc 0 T) (range (flat i j)))
    (o : P) (ho : flat i j o = p) :
    ∃ v : P, ‖v‖ = 1 ∧ ∀ s ∈ Icc 0 T, a.path s = flat i j (o + s • v) := by
  obtain ⟨q, hq⟩ := hmap (x := T) ⟨hT.le, le_rfl⟩
  have hlen : dist o q = T := by
    rw [← (isometry_flat hij).dist_eq, ho, hq]
    exact edge_dist a ⟨hT.le, ha⟩
  let v : P := T⁻¹ • (q - o)
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le), ← dist_eq_norm,
      dist_comm q o, hlen, inv_mul_cancel₀ hT.ne']
  refine ⟨v, hv, ?_⟩
  intro s hs
  obtain ⟨x, hx⟩ := hmap hs
  have hox : dist o x = s := by
    rw [← (isometry_flat hij).dist_eq, ho, hx]
    exact edge_dist a ⟨hs.1, hs.2.trans ha⟩
  have hxq : dist x q = T - s := by
    rw [← (isometry_flat hij).dist_eq, hx, hq, a.arc _ ⟨hs.1, hs.2.trans ha⟩ _ ⟨hT.le, ha⟩,
      abs_of_nonpos (sub_nonpos.mpr hs.2)]
    ring
  have hm₁ : dist o x = s / T * dist o q := by rw [hox, hlen, div_mul_cancel₀ _ hT.ne']
  have hm₂ : dist x q = (1 - s / T) * dist o q := by rw [hxq, hlen, sub_mul, one_mul, div_mul_cancel₀ _ hT.ne']
  have H := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hm₁ hm₂
  rw [← hx, H, AffineMap.lineMap_apply_module', add_comm o]
  dsimp only [v]
  rw [smul_smul, div_eq_mul_inv]

open scoped RealInnerProductSpace

private lemma compare_in_plane (o v w : P) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ModelCos 0 s t (dist (o + s • v) (o + t • w)) = ⟪v, w⟫ := by
  simp only [ModelCos, lt_irrefl, if_false]
  rw [dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, hv, hw,
    real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

private lemma pointwise_book : Pointwise (X := Book) 0 := by
  intro p a b
  obtain ⟨i, j, T, hij, hT, ha, hb, h₁, h₂⟩ := pair_initial_flat a b
  obtain ⟨o, ho⟩ := h₁ (x := (0 : ℝ)) ⟨le_rfl, hT.le⟩
  have ho' := ho.trans a.start
  obtain ⟨v, hv, h₁'⟩ := flat_edge a hij hT ha h₁ o ho'
  obtain ⟨w, hw, h₂'⟩ := flat_edge b hij hT hb h₂ o ho'
  have hconst {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hsT : s < T) (htT : t < T) :
      ModelCos 0 s t (dist (a.path s) (b.path t)) = ⟪v, w⟫ := by
    rw [h₁' s ⟨hs.le, hsT.le⟩, h₂' t ⟨ht.le, htT.le⟩, (isometry_flat hij).dist_eq]
    exact compare_in_plane o v w hv hw hs ht
  refine ⟨⟪v, w⟫, T, hT, ⟨?_, ?_⟩, ?_⟩
  · apply abs_le.mp
    simpa [hv, hw] using abs_real_inner_le_norm v w
  · intro ε hε
    refine ⟨T, hT, ?_⟩
    intro s hs t ht hsT htT
    simpa [hconst hs.1 ht.1 hsT htT] using hε
  · intro s hs t ht hsT htT _
    rw [hconst hs.1 ht.1 hsT htT]

private lemma horiz_dist (s t : ℝ) : dist (xy s 0) (xy t 0) = |s - t| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_sq, xy_fst, xy_fst, xy_snd, xy_snd, sub_self, zero_pow (by decide), add_zero, sq_abs]

private def horizontal (e : ℝ) (he : 0 < e) (j : Fin 3) (hj : (0 : Fin 3) ≠ j) :
    Edge Book (pt 0 e 0 he.le) where
  len := 2 * e
  len_pos := by positivity
  path := fun t => flat 0 j (xy (e-t) 0)
  start := by simpa only [sub_zero] using flat_pos 0 j e 0 he.le
  arc := by
    intro s _ t _
    rw [(isometry_flat hj).dist_eq, horiz_dist]
    have hd : (e - s) - (e - t) = -(s - t) := by ring
    rw [hd, abs_neg]

private lemma model0_same (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ModelCos 0 s t |s-t| = 1 := by
  simp only [ModelCos, lt_irrefl, if_false, sq_abs]
  field_simp
  ring

private lemma germ_eq_one {p : Book} (a b : Edge Book p) {e : ℝ} (he : 0 < e)
    (hmodel : ∀ s ∈ Ioc 0 a.len, ∀ t ∈ Ioc 0 b.len, s < e → t < e →
      ModelCos 0 s t (dist (a.path s) (b.path t)) = 1) {u : ℝ} (hu : AngleCos a b u) :
    u = 1 := by
  by_contra hne
  have hpos : 0 < |1 - u| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨r, hr, hlimit⟩ := hu.2 (|1 - u| / 2) (by linarith)
  let v := min (min a.len b.len) (min e r) / 2
  have H : 0 < min (min a.len b.len) (min e r) :=
    lt_min (lt_min a.len_pos b.len_pos) (lt_min he hr)
  have hv : 0 < v := by dsimp [v]; linarith
  have hv₀ : v < min (min a.len b.len) (min e r) := by dsimp [v]; linarith
  have hva : v ≤ a.len :=
    hv₀.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hvb : v ≤ b.len :=
    hv₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hve : v < e := hv₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvr : v < r := hv₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have herr := hlimit v ⟨hv, hva⟩ v ⟨hv, hvb⟩ hvr hvr
  rw [hmodel v ⟨hv, hva⟩ v ⟨hv, hvb⟩ hve hve] at herr
  linarith

private lemma not_uniform : ¬ LocallyUniform (X := Book) 0 := by
  intro h
  let O : Book := pt 0 0 0 le_rfl
  obtain ⟨K, r, _, hOK, hr, hunif⟩ := h O
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp isOpen_interior O hOK
  let e := min r R / 4
  have he₀ : 0 < min r R := lt_min hr hR
  have he : 0 < e := by dsimp [e]; linarith
  have heR : e < R := by dsimp [e]; linarith [min_le_right r R]
  have her : 2 * e < r := by dsimp [e]; linarith [min_le_left r R]
  let a := horizontal e he 1 (by decide)
  let b := horizontal e he 2 (by decide)
  have hmap (j : Fin 3) (hj : (0 : Fin 3) ≠ j) :
      MapsTo (horizontal e he j hj).path (Icc 0 (horizontal e he j hj).len) K := by
    intro s hs
    apply interior_subset
    apply hball
    rw [Metric.mem_ball]
    change dist (flat 0 j (xy (e - s) 0)) O < R
    have h0 : O = flat 0 j (xy 0 0) := (flat_pos 0 j 0 0 le_rfl).symm
    rw [h0, (isometry_flat hj).dist_eq, horiz_dist, sub_zero]
    have hs' : 0 ≤ s ∧ s ≤ 2 * e := hs
    exact ((abs_le.mpr (by constructor <;> linarith [hs'.1, hs'.2]) :
      |e - s| ≤ e)).trans_lt heR
  obtain ⟨u, hu, hcompare⟩ :=
    hunif (pt 0 e 0 he.le) a b (hmap 1 (by decide)) (hmap 2 (by decide))
  have fu : u = 1 := by
    apply germ_eq_one a b he _ hu
    intro s hs t ht hse hte
    change ModelCos 0 s t (dist (flat 0 1 (xy (e - s) 0)) (flat 0 2 (xy (e - t) 0))) = 1
    rw [flat_pos 0 2 _ _ (sub_nonneg.mpr hte.le), ← flat_pos 0 1 _ _ (sub_nonneg.mpr hte.le),
      (isometry_flat (show (0 : Fin 3) ≠ 1 by decide)).dist_eq, horiz_dist]
    have hdiff : (e - s) - (e - t) = -(s - t) := by ring
    rw [hdiff, abs_neg]
    exact model0_same s t hs.1 ht.1
  have hlast := hcompare (2*e) ⟨by positivity, le_rfl⟩ (2*e) ⟨by positivity, le_rfl⟩
    her her (fun h => (lt_irrefl _ h).elim)
  rw [fu] at hlast
  change 1 ≤ ModelCos 0 (2*e) (2*e)
    (dist (flat 0 1 (xy (e - 2*e) 0)) (flat 0 2 (xy (e - 2*e) 0))) at hlast
  have hen : e - 2*e = -e := by ring
  rw [hen, flat_neg 0 1 e 0 he.le, flat_neg 0 2 e 0 he.le] at hlast
  simp only [ModelCos, lt_irrefl, if_false, book_sq,
    if_neg (show (1 : Fin 3) ≠ 2 by decide), sub_self, zero_pow (show (2 : ℕ) ≠ 0 by decide), add_zero] at hlast
  have hn : 0 < 2 * (2 * e) * (2 * e) := by positivity
  have hc := (le_div_iff₀ hn).mp hlast
  nlinarith [sq_pos_of_pos he]

end

end OMA.Book511701

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511701.main) := by
  intro h
  exact OMA.Book511701.not_uniform
    (h 0 OMA.Book511701.Book OMA.Book511701.length_book OMA.Book511701.pointwise_book)
