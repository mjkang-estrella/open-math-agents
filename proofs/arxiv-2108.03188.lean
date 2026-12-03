import OMAStatements.S_arxiv_2108_03188

open PowerSeries Finset Nat OMA.S_arxiv_2108_03188
open scoped PowerSeries

namespace OMA.X_arxiv_2108_03188

private theorem exponent_add {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : PowerSeries R) (hp : p.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    (exp R).subst (p+q) = (exp R).subst p * (exp R).subst q := by
  let E (f : PowerSeries R) : PowerSeries R := (exp R).subst f
  have hd (f : PowerSeries R) (h : f.constantCoeff = 0) :
      derivative R (E f) = E f * derivative R f := by
    unfold E
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' h), derivative_exp]
  have hc (f : PowerSeries R) (h : f.constantCoeff = 0) : (E f).constantCoeff = 1 := by
    unfold E
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero' h)]
    rw [finsum_eq_single _ 0]
    · simp [coeff_zero_eq_constantCoeff]
    · intro n hn
      rw [coeff_zero_eq_constantCoeff, map_pow, h, zero_pow hn, smul_zero]
  let W := E (p+q) - E p * E q
  have hadd : (p+q).constantCoeff = 0 := by simp [hp,hq]
  have hW : derivative R W = derivative R (p+q) * W := by
    unfold W
    rw [map_sub, (derivative R).leibniz, hd _ hadd, hd _ hp, hd _ hq, map_add]
    simp only [smul_eq_mul]
    ring
  have hW0 : W.constantCoeff = 0 := by simp [W,hc _ hadd,hc _ hp,hc _ hq]
  have hcoef (n : ℕ) : coeff n W = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa only [coeff_zero_eq_constantCoeff] using hW0
      | succ n =>
        have h := congrArg (coeff n) hW
        rw [coeff_derivative,coeff_mul] at h
        have hz : ∑ ij ∈ antidiagonal n, coeff ij.1 (derivative R (p+q)) * coeff ij.2 W = 0 := by
          apply sum_eq_zero
          intro ij hij
          have he := mem_antidiagonal.mp hij
          rw [ih ij.2 (by omega),mul_zero]
        rw [hz] at h
        have hu : IsUnit ((n : R)+1) := by
          have hh : IsUnit ((n : ℚ)+1) := isUnit_iff_ne_zero.mpr (by positivity)
          simpa only [map_add,map_natCast,map_one] using hh.map (algebraMap ℚ R)
        obtain ⟨u,hu⟩ := hu
        calc
          _ = (coeff (n+1) W * (u : R)) * ((u⁻¹ : Rˣ) : R) := by simp [mul_assoc]
          _ = _ := by rw [hu,h,zero_mul]
  have hz : W = 0 := by
    ext n
    simpa only [map_zero] using hcoef n
  exact sub_eq_zero.mp hz

end OMA.X_arxiv_2108_03188

open OMA.X_arxiv_2108_03188

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  have h (b : Bool) : powerSumLog (p+q) b = powerSumLog p b + powerSumLog q b := by
    ext j
    cases b <;> cases j <;> simp [powerSumLog,coeff_mk,Pi.add_apply] <;> ring
  have hz (v : ℕ → R) (b : Bool) : (powerSumLog v b).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [powerSumLog,coeff_mk]
  have he (b : Bool) : symmetricSeries (p+q) b = symmetricSeries p b * symmetricSeries q b := by
    unfold symmetricSeries
    rw [h b]
    exact exponent_add _ _ (hz p b) (hz q b)
  constructor
  · rw [he,coeff_mul]
  · rw [he,coeff_mul]
