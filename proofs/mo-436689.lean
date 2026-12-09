import OMAStatements.S_mo_436689

open OMA.S_mo_436689

open Set
open scoped Cardinal

private def levelFinite {J : Type*} [LT J] (i : J) (e : J → ℕ) : Prop :=
  ∀ n, {x | x < i ∧ e x ≤ n}.Finite

private def agreeBelow {J : Type*} [LT J] (i : J) (e f : J → ℕ) : Prop :=
  {x | x < i ∧ e x ≠ f x}.Finite

private theorem extendLevels {J : Type*} [LinearOrder J] (i : J)
    (hc : (Iio i).Countable) (pre : ∀ j, j < i → J → ℕ)
    (hfin : ∀ j hj, levelFinite j (pre j hj))
    (hagr : ∀ j hj k hk, j < k → agreeBelow j (pre j hj) (pre k hk)) :
    ∃ e, levelFinite i e ∧ ∀ j hj, agreeBelow j (pre j hj) e := by
  classical
  by_cases he : ∃ x, x < i
  · by_cases hm : ∃ j, j < i ∧ ∀ x < i, x ≤ j
    · obtain ⟨j, hj, hjmax⟩ := hm
      let e := pre j hj
      refine ⟨e, ?_, ?_⟩
      · intro n
        refine ((hfin j hj n).union (finite_singleton j)).subset ?_
        intro x hx
        rcases lt_or_eq_of_le (hjmax x hx.1) with h | h
        · exact Or.inl ⟨h, hx.2⟩
        · exact Or.inr h
      · intro k hk
        rcases lt_or_eq_of_le (hjmax k hk) with h | rfl
        · exact hagr k hk j hj h
        · simp [agreeBelow, e]
    · have hn : Nonempty (Iio i) := by
        obtain ⟨x, hx⟩ := he
        exact ⟨⟨x, hx⟩⟩
      let : Countable (Iio i) := hc.to_subtype
      let : Nonempty (Iio i) := hn
      obtain ⟨r, hr⟩ := exists_surjective_nat (Iio i)
      have hnext (x : J) (hx : x < i) : ∃ n, x < (r n).1 := by
        have h : ∃ y, y < i ∧ x < y := by
          by_contra! hy
          exact hm ⟨x, hx, fun y hyi => hy y hyi⟩
        obtain ⟨y, hyi, hxy⟩ := h
        obtain ⟨n, hn⟩ := hr ⟨y, hyi⟩
        exact ⟨n, hn ▸ hxy⟩
      let e (x : J) : ℕ :=
        if hx : x < i then
          let n := Nat.find (hnext x hx)
          max n (pre (r n).1 (r n).2 x)
        else 0
      refine ⟨e, ?_, ?_⟩
      · intro d
        refine (finite_le_nat d).biUnion
          (fun n _ => hfin (r n).1 (r n).2 d) |>.subset ?_
        intro x hx
        have hi : x < i := hx.1
        let n := Nat.find (hnext x hi)
        have hmax : max n (pre (r n).1 (r n).2 x) ≤ d := by
          simpa [e, hi, n] using hx.2
        exact mem_iUnion₂.mpr ⟨n, le_trans (le_max_left _ _) hmax,
          Nat.find_spec (hnext x hi), le_trans (le_max_right _ _) hmax⟩
      · intro j hj
        obtain ⟨N, hN⟩ := hr ⟨j, hj⟩
        have hc (n : ℕ) :
            {x | (x < j ∧ x < (r n).1) ∧ pre j hj x ≠ pre (r n).1 (r n).2 x}.Finite := by
          rcases lt_trichotomy j (r n).1 with hn | hn | hn
          · exact (hagr j hj (r n).1 (r n).2 hn).subset fun x hx => ⟨hx.1.1, hx.2⟩
          · subst j
            simp
          · exact (hagr (r n).1 (r n).2 j hj hn).subset fun x hx => ⟨hx.1.2, Ne.symm hx.2⟩
        refine (finite_le_nat N).biUnion
          (fun n _ => (hfin (r n).1 (r n).2 n).union (hc n)) |>.subset ?_
        intro x hx
        have hi : x < i := hx.1.trans hj
        let n := Nat.find (hnext x hi)
        have hn : n ≤ N := Nat.find_min' (hnext x hi) (hN ▸ hx.1)
        have hxr : x < (r n).1 := Nat.find_spec (hnext x hi)
        refine mem_iUnion₂.mpr ⟨n, hn, ?_⟩
        by_cases hb : pre (r n).1 (r n).2 x ≤ n
        · exact Or.inl ⟨hxr, hb⟩
        · refine Or.inr ⟨⟨hx.1, hxr⟩, ?_⟩
          have heq : e x = pre (r n).1 (r n).2 x := by
            simp [e, hi, n, max_eq_right (le_of_not_ge hb)]
          exact heq ▸ hx.2
  · refine ⟨fun _ => 0, ?_, fun j hj => False.elim (he ⟨j, hj⟩)⟩
    intro n
    have h : {x | x < i ∧ (0 : ℕ) ≤ n} = ∅ := by
      ext x
      exact ⟨fun hx => False.elim (he ⟨x, hx.1⟩), False.elim⟩
    rw [h]
    exact finite_empty

private theorem coherentLevels {J : Type*} [LinearOrder J] [WellFoundedLT J]
    (hc : ∀ i : J, (Iio i).Countable) :
    ∃ e : J → J → ℕ, (∀ i, levelFinite i (e i)) ∧
      ∀ i j, i < j → agreeBelow i (e i) (e j) := by
  classical
  let Q (i : J) (old : ∀ j, j < i → J → ℕ) (e : J → ℕ) :=
    levelFinite i e ∧ ∀ j hj, agreeBelow j (old j hj) e
  have wf : WellFounded ((· < ·) : J → J → Prop) := wellFounded_lt
  let e : J → J → ℕ := wf.fix fun i old =>
    if h : ∃ f, Q i old f then Classical.choose h else fun _ => 0
  have hE (i : J) : Q i (fun j _ => e j) (e i) := by
    induction i using wf.induction with
    | h i ih =>
      have hex : ∃ f, Q i (fun j _ => e j) f :=
        extendLevels i (hc i) (fun j _ => e j) (fun j hj => (ih j hj).1)
          (fun j _ k hk hjk => (ih k hk).2 j hjk)
      have hdef : e i = Classical.choose hex := by
        dsimp only [e]
        rw [WellFounded.fix_eq]
        exact dif_pos hex
      rw [hdef]
      exact Classical.choose_spec hex
  exact ⟨e, fun i => (hE i).1, fun i j h => (hE j).2 i h⟩

private abbrev OrderIndex : Type 1 := (ℵ₁ : Cardinal.{1}).ord.ToType

private theorem countableInitial (i : OrderIndex) : (Iio i).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt i (by simp)

private theorem uncountableIndex : ¬ Countable OrderIndex := by
  intro hc
  have h := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_ord_toType] at h
  exact Cardinal.aleph0_lt_aleph_one.not_ge h

private theorem countableBound {s : Set OrderIndex} (hs : s.Countable) :
    ∃ i : OrderIndex, ∀ x ∈ s, x < i := by
  by_contra! h
  have hcover : (univ : Set OrderIndex) ⊆ ⋃ i ∈ s, Iio i ∪ {i} := by
    intro x _
    obtain ⟨i, hi, hxi⟩ := h x
    exact mem_iUnion₂.mpr ⟨i, hi, (lt_or_eq_of_le hxi).elim Or.inl Or.inr⟩
  exact uncountableIndex (countable_univ_iff.mp
    ((hs.biUnion fun i _ => (countableInitial i).union (countable_singleton i)).mono hcover))
open Set Filter
open scoped Topology BigOperators

private def weightedSpace {J : Type*} [LinearOrder J] (i : J) (w : J → ℝ)
    (hw : ∀ x, 0 ≤ w x) : Submodule ℝ (J → ℝ) where
  carrier := {f | (∀ x, i ≤ x → f x = 0) ∧ ∃ C : ℝ, ∀ x, w x * |f x| ≤ C}
  zero_mem' := ⟨fun _ _ => rfl, 0, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, A, hA⟩ ⟨hg, B, hB⟩
    refine ⟨fun x hx => by simp [hf x hx, hg x hx], A + B, fun x => ?_⟩
    change w x * |f x + g x| ≤ A + B
    calc
      _ ≤ w x * (|f x| + |g x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw x)
      _ = w x * |f x| + w x * |g x| := mul_add ..
      _ ≤ A + B := add_le_add (hA x) (hB x)
  smul_mem' := by
    rintro a f ⟨hf, A, hA⟩
    refine ⟨fun x hx => by simp [hf x hx], |a| * A, fun x => ?_⟩
    change w x * |a * f x| ≤ |a| * A
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)

private theorem mem_weightedSpace {J : Type*} [LinearOrder J] {i : J} {w : J → ℝ}
    {hw : ∀ x, 0 ≤ w x} {f : J → ℝ} :
    f ∈ weightedSpace i w hw ↔
      (∀ x, i ≤ x → f x = 0) ∧ ∃ C : ℝ, ∀ x, w x * |f x| ≤ C := Iff.rfl

private noncomputable def coordSup {J : Type*} (w f : J → ℝ) : ℝ :=
  sSup (range fun x => w x * |f x|)

private theorem le_coordSup {J : Type*} [LinearOrder J] {i : J} {w : J → ℝ}
    {hw : ∀ x, 0 ≤ w x} {f : J → ℝ} (hf : f ∈ weightedSpace i w hw) (x : J) :
    w x * |f x| ≤ coordSup w f := by
  obtain ⟨A, hA⟩ := (mem_weightedSpace.mp hf).2
  exact le_csSup ⟨A, by simpa [mem_upperBounds] using hA⟩ (mem_range_self x)

private theorem coordSup_le {J : Type*} [Nonempty J] {w f : J → ℝ} {C : ℝ}
    (h : ∀ x, w x * |f x| ≤ C) : coordSup w f ≤ C :=
  csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

private noncomputable def weightedNorm {J : Type*} [LinearOrder J] [Nonempty J]
    (i : J) (w : J → ℝ) (hw : ∀ x, 0 < w x) :
    StageNorm (weightedSpace i w fun x => (hw x).le) where
  value f := coordSup w f.1
  nonneg f := by
    obtain ⟨x⟩ := ‹Nonempty J›
    exact (mul_nonneg (hw x).le (abs_nonneg _)).trans (le_coordSup f.2 x)
  eq_zero := by
    intro f
    constructor
    · intro hf
      apply Subtype.ext
      funext x
      have hx := le_coordSup f.2 x
      rw [hf] at hx
      have hz : |f.1 x| = 0 := by
        by_contra hn
        exact (not_lt_of_ge hx) (mul_pos (hw x) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)))
      exact abs_eq_zero.mp hz
    · rintro rfl
      refine le_antisymm (coordSup_le fun x => by simp) ?_
      obtain ⟨x⟩ := ‹Nonempty J›
      simpa using le_coordSup (Submodule.zero_mem (weightedSpace i w fun x => (hw x).le)) x
  add_le f g := coordSup_le fun x => by
    change w x * |f.1 x + g.1 x| ≤ coordSup w f.1 + coordSup w g.1
    calc
      _ ≤ w x * (|f.1 x| + |g.1 x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw x).le
      _ = w x * |f.1 x| + w x * |g.1 x| := mul_add ..
      _ ≤ _ := add_le_add (le_coordSup f.2 x) (le_coordSup g.2 x)
  smul a f := by
    change coordSup w (a • f.1) = |a| * coordSup w f.1
    by_cases ha : a = 0
    · subst a
      rw [zero_smul, abs_zero, zero_mul]
      refine le_antisymm (coordSup_le fun x => by simp) ?_
      obtain ⟨x⟩ := ‹Nonempty J›
      simpa using le_coordSup (Submodule.zero_mem (weightedSpace i w fun x => (hw x).le)) x
    · have hp := abs_pos.mpr ha
      apply le_antisymm
      · apply coordSup_le
        intro x
        change w x * |a * f.1 x| ≤ |a| * coordSup w f.1
        rw [abs_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_coordSup f.2 x) hp.le
      · rw [mul_comm |a|]
        apply (le_div_iff₀ hp).mp
        apply coordSup_le
        intro x
        apply (le_div_iff₀ hp).mpr
        have h := le_coordSup ((a • f).2) x
        change w x * |a * f.1 x| ≤ coordSup w (a • f.1) at h
        simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using h

private theorem weightedComplete {J : Type*} [LinearOrder J] [Nonempty J]
    (i : J) (w : J → ℝ) (hw : ∀ x, 1 ≤ w x) :
    (weightedNorm i w (fun x => zero_lt_one.trans_le (hw x))).complete := by
  intro u hu
  let f (n : ℕ) (x : J) : ℝ := (u n).1 x
  have hpoint (x : J) : CauchySeq (fun n => f n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hb := le_coordSup (u m - u n).2 x
    change w x * |f m x - f n x| ≤ _ at hb
    have hwle : |f m x - f n x| ≤ w x * |f m x - f n x| := by
      simpa using mul_le_mul_of_nonneg_right (hw x) (abs_nonneg (f m x - f n x))
    exact (hwle.trans hb).trans_lt (hN m n hm hn)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hpoint x)
  have hlimit (ε : ℝ) (N : ℕ)
      (hN : ∀ m n, N ≤ m → N ≤ n → coordSup w (f m - f n) < ε)
      (m : ℕ) (hm : N ≤ m) (x : J) :
      w x * |f m x - g x| ≤ ε := by
    have hconv : Tendsto (fun n => w x * |f m x - f n x|) atTop
        (𝓝 (w x * |f m x - g x|)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hg x)).abs
    apply le_of_tendsto hconv
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (le_coordSup (u m - u n).2 x).trans (hN m n hm hn).le
  have hmem : g ∈ weightedSpace i w (fun x => zero_le_one.trans (hw x)) := by
    apply mem_weightedSpace.mpr
    constructor
    · intro x hx
      have hz (n) : f n x = 0 := (mem_weightedSpace.mp (u n).2).1 x hx
      exact tendsto_nhds_unique (hg x) (by simp only [hz]; exact tendsto_const_nhds)
    · obtain ⟨N, hN⟩ := hu 1 zero_lt_one
      refine ⟨1 + coordSup w (f N), fun x => ?_⟩
      have he : g x = f N x - (f N x - g x) := by ring
      calc
        w x * |g x| = w x * |f N x - (f N x - g x)| := by rw [← he]
        _ ≤ w x * (|f N x| + |f N x - g x|) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw x))
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f N x) (-(f N x - g x))
        _ = w x * |f N x| + w x * |f N x - g x| := mul_add ..
        _ ≤ 1 + coordSup w (f N) :=
          add_comm (coordSup w (f N)) 1 ▸
            add_le_add (le_coordSup (u N).2 x) (hlimit 1 N hN N le_rfl x)
  refine ⟨⟨g, hmem⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (by linarith)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (by linarith : ε / 2 < ε)⟩
  apply coordSup_le
  exact hlimit (ε / 2) N hN n hn

private def weight {J : Type*} (levels : J → J → ℕ) (i x : J) : ℝ :=
  2 ^ levels i x

private theorem one_le_weight {J : Type*} (levels : J → J → ℕ) (i x : J) :
    1 ≤ weight levels i x :=
  one_le_pow₀ (by norm_num)

private theorem compareWeights {J : Type*} [LinearOrder J] {levels : J → J → ℕ}
    {i j : J} (h : agreeBelow i (levels i) (levels j)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x < i,
      weight levels j x ≤ K * weight levels i x ∧
      weight levels i x ≤ K * weight levels j x := by
  classical
  let s := h.toFinset
  let N := ∑ x ∈ s, (levels i x + levels j x)
  refine ⟨(2 : ℝ) ^ N, one_le_pow₀ (by norm_num), ?_⟩
  intro x hx
  have hBounds : levels j x ≤ levels i x + N ∧ levels i x ≤ levels j x + N := by
    by_cases hx' : levels i x = levels j x
    · omega
    · have hs : x ∈ s := h.mem_toFinset.mpr ⟨hx, hx'⟩
      have hsum : levels i x + levels j x ≤ N :=
        Finset.single_le_sum (f := fun y => levels i y + levels j y)
          (fun y _ => Nat.zero_le _) hs
      omega
  constructor
  · calc
      weight levels j x ≤ (2 : ℝ) ^ (levels i x + N) :=
        pow_le_pow_right₀ (by norm_num) hBounds.1
      _ = _ := by rw [pow_add, weight, mul_comm]
  · calc
      weight levels i x ≤ (2 : ℝ) ^ (levels j x + N) :=
        pow_le_pow_right₀ (by norm_num) hBounds.2
      _ = _ := by rw [pow_add, weight, mul_comm]

private def weightStage {J : Type*} [LinearOrder J] (levels : J → J → ℕ) (i : J) :
    Submodule ℝ (J → ℝ) :=
  weightedSpace i (weight levels i) fun x => zero_le_one.trans (one_le_weight levels i x)

private theorem monotoneStages {J : Type*} [LinearOrder J] {levels : J → J → ℕ}
    (hc : ∀ i j, i < j → agreeBelow i (levels i) (levels j)) :
    Monotone (weightStage levels) := by
  intro i j hij f hf
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact hf
  obtain ⟨K, hK, hW⟩ := compareWeights (hc i j hij')
  obtain ⟨hzero, A, hA⟩ := mem_weightedSpace.mp hf
  apply mem_weightedSpace.mpr
  refine ⟨fun x hx => hzero x (hij.trans hx), K * A, fun x => ?_⟩
  by_cases hx : x < i
  · calc
      _ ≤ (K * weight levels i x) * |f x| :=
        mul_le_mul_of_nonneg_right (hW x hx).1 (abs_nonneg _)
      _ = K * (weight levels i x * |f x|) := mul_assoc ..
      _ ≤ K * A := mul_le_mul_of_nonneg_left (hA x) (zero_le_one.trans hK)
  · have hfx := hzero x (le_of_not_gt hx)
    have hAz : 0 ≤ A := by simpa [hfx] using hA x
    simpa [hfx] using mul_nonneg (zero_le_one.trans hK) hAz

private def unionStages {J E : Type*} [LinearOrder J] [Nonempty J] [AddCommGroup E]
    [Module ℝ E] (W : J → Submodule ℝ E) (hW : Monotone W) : Submodule ℝ E where
  carrier := {f | ∃ i, f ∈ W i}
  zero_mem' := by
    obtain ⟨i⟩ := ‹Nonempty J›
    exact ⟨i, (W i).zero_mem⟩
  add_mem' := by
    rintro f g ⟨i, hf⟩ ⟨j, hg⟩
    exact ⟨max i j, (W (max i j)).add_mem (hW (le_max_left _ _) hf) (hW (le_max_right _ _) hg)⟩
  smul_mem' := by
    rintro a f ⟨i, hf⟩
    exact ⟨i, (W i).smul_mem a hf⟩

private def pulledNorm {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y) (p : StageNorm Y) : StageNorm X where
  value x := p.value (e x)
  nonneg x := p.nonneg (e x)
  eq_zero x := by rw [p.eq_zero, EmbeddingLike.map_eq_zero_iff]
  add_le x y := by rw [map_add]; exact p.add_le _ _
  smul a x := by rw [map_smul]; exact p.smul _ _

private theorem pulledComplete {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y) {p : StageNorm Y}
    (hp : p.complete) : (pulledNorm e p).complete := by
  intro u hu
  obtain ⟨y, hy⟩ := hp (fun n => e (u n)) (by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m n hm hn => by
      rw [← map_sub]
      exact hN m n hm hn⟩)
  refine ⟨e.symm y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun n hn => by
    change p.value (e (u n - e.symm y)) < ε
    rw [map_sub, e.apply_symm_apply]
    exact hN n hn⟩

private theorem compareSup {J : Type*} [LinearOrder J] [Nonempty J]
    {levels : J → J → ℕ} {i j : J} {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ x < i, weight levels j x ≤ K * weight levels i x ∧
      weight levels i x ≤ K * weight levels j x) {f : J → ℝ}
    (hi : f ∈ weightStage levels i) (hj : f ∈ weightStage levels j) :
    coordSup (weight levels j) f ≤ K * coordSup (weight levels i) f ∧
      coordSup (weight levels i) f ≤ K * coordSup (weight levels j) f := by
  have hzero (x : J) (hx : ¬x < i) : f x = 0 :=
    (mem_weightedSpace.mp hi).1 x (le_of_not_gt hx)
  have h1 (x : J) : weight levels j x * |f x| ≤ (K * weight levels i x) * |f x| := by
    by_cases hx : x < i
    · exact mul_le_mul_of_nonneg_right (hW x hx).1 (abs_nonneg _)
    · simp [hzero x hx]
  have h2 (x : J) : weight levels i x * |f x| ≤ (K * weight levels j x) * |f x| := by
    by_cases hx : x < i
    · exact mul_le_mul_of_nonneg_right (hW x hx).2 (abs_nonneg _)
    · simp [hzero x hx]
  constructor
  · apply coordSup_le
    intro x
    calc
      _ ≤ (K * weight levels i x) * |f x| := h1 x
      _ = K * (weight levels i x * |f x|) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_coordSup hi x) hK
  · apply coordSup_le
    intro x
    calc
      _ ≤ (K * weight levels j x) * |f x| := h2 x
      _ = K * (weight levels j x * |f x|) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_coordSup hj x) hK

private theorem noNormsOnCoordinates {levels : OrderIndex → OrderIndex → ℕ}
    (hfin : ∀ i, levelFinite i (levels i)) (value : OrderIndex → ℝ)
    (hLower : ∀ i, ∃ a > 0, ∀ x < i, a * weight levels i x ≤ value x) : False := by
  have hLevel (m : ℕ) : {x | value x ≤ (m : ℝ)}.Finite := by
    by_contra hf
    obtain ⟨s, hs, hc, hi⟩ :=
      (show {x | value x ≤ (m : ℝ)}.Infinite from hf).exists_subset_countable_infinite
    obtain ⟨i, hsi⟩ := countableBound hc
    obtain ⟨a, ha, hLower'⟩ := hLower i
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((m : ℝ) / a) (by norm_num : 1 < (2 : ℝ))
    have hsN : s ⊆ {x | x < i ∧ levels i x ≤ N} := by
      intro x hx
      refine ⟨hsi x hx, ?_⟩
      by_contra! hn
      have hp : (2 : ℝ) ^ N ≤ weight levels i x :=
        pow_le_pow_right₀ (by norm_num) hn.le
      have hq : (m : ℝ) < a * (2 : ℝ) ^ N := by
        rw [mul_comm a]
        exact (div_lt_iff₀ ha).mp hN
      have hle := (mul_le_mul_of_nonneg_left hp ha.le).trans
        ((hLower' x (hsi x hx)).trans (hs hx))
      exact hq.not_ge hle
    exact hi ((hfin i N).subset hsN)
  have hcover : (univ : Set OrderIndex) ⊆ ⋃ m : ℕ, {x | value x ≤ (m : ℝ)} := by
    intro x _
    obtain ⟨m, hm⟩ := exists_nat_ge (value x)
    exact mem_iUnion.mpr ⟨m, hm⟩
  exact uncountableIndex (countable_univ_iff.mp
    ((countable_iUnion fun m => (hLevel m).countable).mono hcover))

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_436689.main := by
  classical
  have nonemptyIndex : Nonempty OrderIndex := by
    by_contra! h
    exact uncountableIndex inferInstance
  obtain ⟨levels, hfin, hcoh⟩ := coherentLevels countableInitial
  let W := weightStage levels
  have hW : Monotone W := monotoneStages hcoh
  let V := unionStages W hW
  let U (i : OrderIndex) : Submodule ℝ V := (W i).comap V.subtype
  have hU : Monotone U := fun i j hij x hx => hW hij hx
  let e (i : OrderIndex) : U i ≃ₗ[ℝ] W i :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, ⟨i, x.2⟩⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let original (i : OrderIndex) : StageNorm (W i) :=
    weightedNorm i (weight levels i)
      (fun x => zero_lt_one.trans_le (one_le_weight levels i x))
  let norms (i : OrderIndex) : StageNorm (U i) :=
    pulledNorm (e i) (original i)
  have hComplete (i : OrderIndex) : (norms i).complete := by
    have hOriginal : (original i).complete :=
      weightedComplete i (weight levels i) (one_le_weight levels i)
    exact pulledComplete (X := ↥(U i)) (Y := ↥(W i)) (e i) (p := original i) hOriginal
  refine ⟨V, inferInstance, inferInstance, OrderIndex, inferInstance, U, hU,
    fun x => x.2, norms, hComplete, ?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij'
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x => ?_⟩
      have hid : Submodule.inclusion (hU hij) x = x := rfl
      simp [hid]
    obtain ⟨K, hK, hcomp⟩ := compareWeights (hcoh i j hij')
    have hKpos := zero_lt_one.trans_le hK
    refine ⟨K⁻¹, K, inv_pos.mpr hKpos, hKpos, fun x => ?_⟩
    have hx : x.1.1 ∈ W i := x.2
    have hy : x.1.1 ∈ W j := hW hij hx
    obtain ⟨hupper, hlower⟩ := compareSup (zero_le_one.trans hK) hcomp hx hy
    change K⁻¹ * coordSup (weight levels i) x.1.1 ≤ coordSup (weight levels j) x.1.1 ∧
      coordSup (weight levels j) x.1.1 ≤ K * coordSup (weight levels i) x.1.1
    refine ⟨?_, hupper⟩
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hKpos).mpr (by simpa [mul_comm K] using hlower)
  · rintro ⟨newNorms, hequiv, hiso⟩
    have hNext (x : OrderIndex) : ∃ i : OrderIndex, x < i := by
      obtain ⟨i, hi⟩ := countableBound (countable_singleton x)
      exact ⟨i, hi x rfl⟩
    choose next hnext using hNext
    let δ (x y : OrderIndex) : ℝ := if y = x then 1 else 0
    have hδ (x i : OrderIndex) (hx : x < i) : δ x ∈ W i := by
      apply mem_weightedSpace.mpr
      refine ⟨fun y hy => ?_, weight levels i x, fun y => ?_⟩
      · have hne : y ≠ x := fun h => hx.not_ge (h ▸ hy)
        simp [δ, hne]
      · by_cases h : y = x
        · subst y
          simp [δ]
        · simpa [δ, h] using zero_le_one.trans (one_le_weight levels i x)
    let coordinate (x : OrderIndex) : V := ⟨δ x, ⟨next x, hδ x (next x) (hnext x)⟩⟩
    let vector (x i : OrderIndex) (h : x < i) : U i := ⟨coordinate x, hδ x i h⟩
    let value (x : OrderIndex) : ℝ := (newNorms (next x)).value (vector x (next x) (hnext x))
    have hval (x i : OrderIndex) (h : x < i) :
        value x = (newNorms i).value (vector x i h) := by
      rcases le_total (next x) i with hi | hi
      · exact (hiso (next x) i hi (vector x (next x) (hnext x))).symm
      · exact hiso i (next x) hi (vector x i h)
    apply noNormsOnCoordinates hfin value
    intro i
    obtain ⟨a, b, ha, hb, h⟩ := hequiv i
    refine ⟨a, ha, fun x hx => ?_⟩
    have hunit : weight levels i x ≤ (norms i).value (vector x i hx) := by
      change weight levels i x ≤ coordSup (weight levels i) (δ x)
      simpa [δ] using le_coordSup (hδ x i hx) x
    rw [hval x i hx]
    exact (mul_le_mul_of_nonneg_left hunit ha.le).trans (h (vector x i hx)).1
