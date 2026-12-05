import OMAStatements.S_mo_259331

open Finset OMA.S_mo_259331

theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc hc1
  let R := r n c
  let D := delta n c
  let P := potential n c
  let S := survival n c
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < R := div_pos hc (by positivity)
  have hR1 : R < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hD : 0 < D := mul_pos (sub_pos.mpr hR1) (pow_pos hR _)
  have hD1 : D < 1 := by
    have hpow : R^n ≤ 1 := pow_le_one₀ hR.le hR1.le
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hR1.le) hpow).trans_lt (by linarith)
  have hP (k : ℕ) : 0 ≤ P k := sub_nonneg.mpr (pow_le_one₀ hR.le hR1.le)
  have hcoef (k : ℕ) (hk : k ≤ n) :
      0 ≤ up n c k ∧ 0 ≤ down n c k ∧ 0 ≤ 1-up n c k-down n c k ∧ up n c k ≤ 1 := by
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have hx : 0 ≤ (k:ℝ)/(n:ℝ) := by positivity
    have hx' : (k:ℝ)/(n:ℝ) ≤ 1 := (div_le_one hn').mpr hk'
    have hu : up n c k ≤ 1-(k:ℝ)/n :=
      mul_le_of_le_one_right (sub_nonneg.mpr hx') (by linarith)
    have hd : down n c k ≤ (k:ℝ)/n := by
      unfold down
      rw [mul_div_assoc]
      exact mul_le_of_le_one_left hx hc1.le
    refine ⟨mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hc1.le),by unfold down; positivity, ?_,?_⟩
    · linarith
    · linarith
  have hstep (k : ℕ) (hk : k ≤ n) : kernel n c P k ≤ (1-D)*P k := by
    by_cases hzero : k=0
    · subst k
      simp [kernel,P,potential]
    have hk0 : 0 < k := Nat.pos_of_ne_zero hzero
    have hkm : k-1+1=k := by omega
    have hun : up n c k * P (min (k+1) n) = up n c k * P (k+1) := by
      rcases hk.eq_or_lt with heq | hlt
      · subst k
        simp [up,ne_of_gt hn']
      · rw [min_eq_left (by omega)]
    have hrk : R^k = R^(k-1)*R := by nth_rw 1 [← hkm]; exact pow_succ _ _
    have hdiff : kernel n c P k =
        P k - (1-R)*R^(k-1)*(down n c k-R*up n c k) := by
      rw [kernel,if_neg hzero,hun]
      dsimp only [P,potential]
      change up n c k*(1-R^(k+1)) + down n c k*(1-R^(k-1)) +
        (1-up n c k-down n c k)*(1-R^k) =
        1-R^k - (1-R)*R^(k-1)*(down n c k-R*up n c k)
      rw [pow_succ,hrk]
      ring
    have hd : 2*R ≤ down n c k := by
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk0
      have hh : c ≤ c*(k:ℝ) := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hk')]
      dsimp [R,r,down]
      rw [show 2*(c/(2*(n:ℝ))) = c/n by ring]
      exact div_le_div_of_nonneg_right hh hn'.le
    have hh : R ≤ down n c k-R*up n c k := by
      linarith [mul_le_of_le_one_right hR.le (hcoef k hk).2.2.2]
    have hp : R^n ≤ R^k := pow_le_pow_of_le_one hR.le hR1.le hk
    have hloss : D*P k ≤ (1-R)*R^(k-1)*(down n c k-R*up n c k) := by
      calc
        _ ≤ D := mul_le_of_le_one_right hD.le (by dsimp [P,potential]; linarith [pow_nonneg hR.le k])
        _ ≤ (1-R)*R^k := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hR1.le)
        _ = (1-R)*R^(k-1)*R := by rw [hrk, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    rw [hdiff]
    nlinarith only [hloss]
  have hsurv (t k : ℕ) (hk : k ≤ n) : (1-R)*S t k ≤ P k*(1-D)^t := by
    induction t generalizing k with
    | zero =>
      by_cases hz : k=0
      · simp [S,survival,P,potential,hz]
      · simp only [S,survival,hz,if_false,pow_zero,mul_one]
        have hh : R^k ≤ R := by
          simpa using pow_le_pow_of_le_one hR.le hR1.le (show 1 ≤ k by omega) 
        dsimp [P,potential]
        linarith
    | succ t ih =>
      by_cases hz : k=0
      · simp [S,survival,kernel,P,potential,hz]
      · have hC := hcoef k hk
        have hu := mul_le_mul_of_nonneg_left (ih (min (k+1) n) (min_le_right _ _)) hC.1
        have hd := mul_le_mul_of_nonneg_left (ih (k-1) (by omega)) hC.2.1
        have hs := mul_le_mul_of_nonneg_left (ih k hk) hC.2.2.1
        calc
          _ ≤ kernel n c P k*(1-D)^t := by
            simp only [S,survival,kernel,if_neg hz]
            nlinarith only [hu,hd,hs]
          _ ≤ (1-D)*P k*(1-D)^t :=
            mul_le_mul_of_nonneg_right (hstep k hk) (pow_nonneg (sub_nonneg.mpr hD1.le) _)
          _ = _ := by rw [pow_succ]; ring
  refine ⟨hD,hD1,hstep,hsurv,?_⟩
  intro T k hk
  have hgeom (T : ℕ) : D*(∑ t ∈ range T, (1-D)^t) = 1-(1-D)^T := by
    induction T with
    | zero => simp
    | succ T ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring
  have hs := sum_le_sum (fun t (_ : t ∈ range T) => hsurv t k hk)
  rw [← mul_sum,← mul_sum] at hs
  change D*(1-R)*(∑ t ∈ range T, S t k) ≤ P k
  calc
    _ ≤ D*(P k*(∑ t ∈ range T, (1-D)^t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs hD.le
    _ = P k*(D*(∑ t ∈ range T, (1-D)^t)) := by ring
    _ ≤ P k := by
      rw [hgeom]
      exact mul_le_of_le_one_right (hP k) (by linarith [pow_nonneg (sub_nonneg.mpr hD1.le) T])
