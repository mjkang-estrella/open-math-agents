import OMAStatements.S_mo_480048

open CategoryTheory CategoryTheory.Limits OMA.S_mo_480048
open scoped BigOperators

private theorem singleton_id : 𝟙 Obj.singleton = 0 := by
  apply Subtype.ext
  funext t
  change t = (0 : Fin 1)
  exact @Subsingleton.elim (Fin 1) inferInstance t 0

private theorem pair_id_ne_zero : 𝟙 Obj.pair ≠ 0 := by
  intro h
  have h' := congrArg (fun f : BasedHom Obj.pair Obj.pair => f.val 1) h
  exact (by decide : (1 : Fin 2) ≠ 0) h'

private theorem pair_simple : Simple Obj.pair := by
  constructor
  intro X f _
  constructor
  · intro hf h
    haveI : IsIso f := hf
    apply pair_id_ne_zero
    calc
      𝟙 Obj.pair = inv f ≫ f := by simp
      _ = 0 := by simp [h]
  · intro hf
    cases X with
    | singleton =>
      exfalso
      apply hf
      apply Subtype.ext
      funext t
      change f.val t = 0
      have ht : (t : Fin 1) = 0 := @Subsingleton.elim (Fin 1) inferInstance t 0
      rw [ht]
      exact f.property
    | pair =>
      have hid : f = 𝟙 Obj.pair := by
        have h1 : f.val 1 ≠ 0 := by
          intro h
          apply hf
          apply Subtype.ext
          funext t
          change f.val t = 0
          fin_cases t
          · exact f.property
          · exact h
        have h2 : f.val 1 = 1 := Fin.eq_one_of_ne_zero (f.val 1) h1
        apply Subtype.ext
        funext t
        change f.val t = t
        fin_cases t
        · exact f.property
        · exact h2
      rw [hid]
      infer_instance

private theorem pair_card : Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2 := by
  decide

private theorem chain_bound (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] (M : ℕ) (hobj : Fintype.card D ≤ M)
    (hHom : ∀ X Y : D, Fintype.card (X ⟶ Y) ≤ M) (m : ℕ) :
    chainCount D m ≤ M * (M ^ 2) ^ m := by
  classical
  unfold chainCount
  calc
    _ ≤ ∑ _ : Fin (m + 1) → D, ∏ _ : Fin m, M :=
      Finset.sum_le_sum fun X _ => Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        fun j _ => hHom (X j.castSucc) (X j.succ)
    _ = (Fintype.card D) ^ (m + 1) * M ^ m := by
      simp [mul_comm]
    _ ≤ M ^ (m + 1) * M ^ m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hobj _)
    _ = M * (M ^ 2) ^ m := by
      rw [pow_succ, ← pow_mul, two_mul, pow_add]
      ring

private theorem zeta_ne_for_finite (D : Type) [Category D] [Fintype D]
    [∀ X Y : D, Fintype (X ⟶ Y)] :
    ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s := by
  classical
  let M := Fintype.card D + (∑ X : D, ∑ Y : D, Fintype.card (X ⟶ Y)) + 1
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hobj : Fintype.card D ≤ M := by dsimp [M]; omega
  have hHom (X Y : D) : Fintype.card (X ⟶ Y) ≤ M := by
    calc
      _ ≤ ∑ Z : D, Fintype.card (X ⟶ Z) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ Y)
      _ ≤ ∑ W : D, ∑ Z : D, Fintype.card (W ⟶ Z) :=
        Finset.single_le_sum (f := fun W : D => ∑ Z : D, Fintype.card (W ⟶ Z))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
      _ ≤ M := by dsimp [M]; omega
  let d : ℝ := M
  have hd : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast hM
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let s : ℝ := 1 / (8 * d ^ 3)
  let r : ℝ := d ^ 2 * s
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by
    dsimp [s]
    apply (div_le_one (by positivity : 0 < 8 * d ^ 3)).2
    have hpow : 1 ≤ d ^ 3 := one_le_pow₀ hd
    linarith
  have hr0 : 0 ≤ r := mul_nonneg (sq_nonneg d) hs.le
  have hdr : d * r = 1 / 8 := by
    dsimp [r, s]
    field_simp
  have hr₁ : r ≤ 1 / 8 := by
    calc
      r = 1 * r := (one_mul _).symm
      _ ≤ d * r := mul_le_mul_of_nonneg_right hd hr0
      _ = 1 / 8 := hdr
  have hrlt : r < 1 := by linarith
  have hterm (m : ℕ) : noguchiTerms D s m ≤ (d * r) * r ^ m := by
    have hcnt : (chainCount D (m + 1) : ℝ) ≤ d * (d ^ 2) ^ (m + 1) := by
      dsimp only [d]
      exact_mod_cast chain_bound D M hobj hHom (m + 1)
    have hden : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    unfold noguchiTerms
    calc
      _ ≤ (chainCount D (m + 1) : ℝ) * s ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) (by positivity)
      _ ≤ (d * (d ^ 2) ^ (m + 1)) * s ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = _ := by
        rw [mul_assoc, ← mul_pow]
        change d * r ^ (m + 1) = _
        rw [pow_succ']
        ring
  have hgeom : Summable (fun m : ℕ => (d * r) * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hrlt).mul_left _
  have hnonneg (m : ℕ) : 0 ≤ noguchiTerms D s m := by
    unfold noguchiTerms
    positivity
  have hsum : Summable (noguchiTerms D s) := Summable.of_nonneg_of_le hnonneg hterm hgeom
  have hsum_le : (∑' m, noguchiTerms D s m) ≤ 1 / 4 := by
    calc
      _ ≤ ∑' m : ℕ, (d * r) * r ^ m := hsum.tsum_le_tsum hterm hgeom
      _ = (1 / 8) / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hrlt, hdr, ← div_eq_mul_inv]
      _ ≤ 1 / 4 := by
        apply (div_le_iff₀ (sub_pos.mpr hrlt)).2
        linarith
  have hright : noguchi D s < 2 := by
    unfold noguchi
    rw [← Real.lt_log_iff_exp_lt (by norm_num)]
    exact hsum_le.trans_lt (Real.log_two_gt_d9.trans_le' (by norm_num))
  have hleft : 2 ≤ eulerFactor s := by
    unfold eulerFactor
    rw [pair_card]
    norm_num only [Nat.cast_ofNat]
    have hpos : 0 < 1 - (2 : ℝ) ^ (-s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs))
    have hle : 1 / 2 ≤ (2 : ℝ) ^ (-s) := by
      calc
        (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hpos).2
    linarith
  exact ⟨s, hs, hsum, (hright.trans_le hleft).ne.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_480048.main := by
  have hzero : IsZero Obj.singleton := (IsZero.iff_id_eq_zero _).2 singleton_id
  refine ⟨hzero, ?_, pair_card, ?_, zeta_ne_for_finite⟩
  · intro X
    cases X with
    | pair => exact ⟨fun _ => rfl, fun _ => pair_simple⟩
    | singleton =>
      constructor
      · intro hs
        letI := hs
        exact False.elim ((Simple.mono_isIso_iff_nonzero (𝟙 Obj.singleton)).1 inferInstance singleton_id)
      · intro h
        cases h
  · apply Functor.IsLocalization.for_id
    intro X Y f hf
    cases X with
    | pair => exact (hf.1 rfl).elim
    | singleton =>
      cases Y with
      | pair => exact (hf.2 rfl).elim
      | singleton =>
        have he : f = 𝟙 Obj.singleton := hzero.eq_of_src _ _
        subst f
        infer_instance
