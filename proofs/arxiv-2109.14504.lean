import OMAStatements.S_arxiv_2109_14504

open scoped NNReal ENNReal
open OMA.S_arxiv_2109_14504

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  classical
  intro m n K N q CK CX hCK hCX hsym hadd _ hsmul htri
  have hqneg (x : V m) : q (-x) = q x := by
    simpa using hsmul (-1) x
  have hCKnorm : ‖(CK : ℝ)‖₊ = CK := by
    apply NNReal.eq
    exact abs_of_nonneg CK.coe_nonneg
  constructor
  · unfold recoveryError
    refine le_iInf fun φ => ?_
    let E : ℝ≥0∞ := ⨆ (x : V m) (_ : x ∈ K), (q (x - φ (N x)) : ℝ≥0∞)
    change (CX : ℝ≥0∞)⁻¹ * sectionRadius K N q ≤ E
    apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hCX.ne') ENNReal.coe_ne_top).2
    unfold sectionRadius
    refine iSup_le fun x => iSup_le fun hx => ?_
    have hNx : N x = 0 := hx.2
    have h1 : (q (x - φ 0) : ℝ≥0∞) ≤ E := by
      simpa only [hNx] using
        (le_iSup_of_le x (le_iSup_of_le hx.1 le_rfl) :
          (q (x - φ (N x)) : ℝ≥0∞) ≤ E)
    have h2 : (q (-x - φ 0) : ℝ≥0∞) ≤ E := by
      simpa only [map_neg, hNx, neg_zero] using
        (le_iSup_of_le (-x) (le_iSup_of_le (hsym x hx.1) le_rfl) :
          (q (-x - φ (N (-x))) : ℝ≥0∞) ≤ E)
    have hsplit : (2 : ℝ) • x = (x - φ 0) + -(-x - φ 0) := by
      rw [two_smul]
      abel
    have ht : 2 * q x ≤ CX * (q (x - φ 0) + q (-x - φ 0)) := by
      calc
        2 * q x = q ((2 : ℝ) • x) := by rw [hsmul, Real.nnnorm_two]
        _ ≤ _ := by simpa only [hsplit, hqneg] using htri (x - φ 0) (-(-x - φ 0))
    apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
    calc
      2 * (q x : ℝ≥0∞) ≤ CX * ((q (x - φ 0) : ℝ≥0∞) + (q (-x - φ 0) : ℝ≥0∞)) := by
        exact_mod_cast ht
      _ ≤ CX * (E + E) := mul_le_mul_right (add_le_add h1 h2) _
      _ = 2 * (CX * E) := by rw [← two_mul, mul_left_comm]
  · let φ : V n → V m := fun y =>
      if h : ∃ x ∈ K, N x = y then Classical.choose h else 0
    have hφ (x : V m) (hx : x ∈ K) : φ (N x) ∈ K ∧ N (φ (N x)) = N x := by
      have h : ∃ z ∈ K, N z = N x := ⟨x, hx, rfl⟩
      simpa only [φ, dif_pos h] using Classical.choose_spec h
    unfold recoveryError
    refine iInf_le_of_le φ (iSup_le fun x => iSup_le fun hx => ?_)
    obtain ⟨z, hz, hsum⟩ := hadd x hx (-φ (N x)) (hsym _ (hφ x hx).1)
    have hdiff : x - φ (N x) = (CK : ℝ) • z := by
      simpa only [sub_eq_add_neg] using hsum
    have hCKzero : (CK : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 2) hCK).ne'
    have hNz : z ∈ N.ker := by
      apply LinearMap.mem_ker.mpr
      apply (smul_eq_zero.mp ?_).resolve_left hCKzero
      rw [← N.map_smul, ← hdiff, N.map_sub, (hφ x hx).2, sub_self]
    have hr : (q z : ℝ≥0∞) ≤ sectionRadius K N q := by
      unfold sectionRadius
      exact le_iSup_of_le z (le_iSup_of_le (show z ∈ K ∩ ↑N.ker from ⟨hz, hNz⟩) le_rfl)
    calc
      (q (x - φ (N x)) : ℝ≥0∞) = CK * (q z : ℝ≥0∞) := by
        rw [hdiff, hsmul, hCKnorm, ENNReal.coe_mul]
      _ ≤ CK * sectionRadius K N q :=
        mul_le_mul_right hr _
