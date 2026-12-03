import OMAStatements.S_arxiv_1904_00702

open Polynomial

namespace OMA.X_arxiv_1904_00702

private theorem bound (z : ℂ) (hz : z ≠ 0) (F : ℂ[X]) (hF : F ≠ 0) :
    F.rootMultiplicity z < F.support.card := by
  induction F using WellFounded.induction
    (InvImage.wf (fun F : ℂ[X] => F.support.card) Nat.lt_wfRel.wf) with
  | h F ih =>
    let G := X * F.derivative - C (F.natDegree : ℂ) * F
    have coeffG (i : ℕ) : G.coeff i = ((i : ℂ) - F.natDegree) * F.coeff i := by
      cases i with
      | zero => simp [G, coeff_sub]
      | succ i => simp only [G, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, Nat.cast_succ]; ring
    have hGmem (i : ℕ) : i ∈ G.support ↔ i ∈ F.support.erase F.natDegree := by
      rw [mem_support_iff, coeffG, Finset.mem_erase, mem_support_iff, mul_ne_zero_iff, sub_ne_zero]
      norm_cast
    have htop := natDegree_mem_support_of_nonzero hF
    by_cases hG : G = 0
    · have hmono : F = monomial F.natDegree (F.coeff F.natDegree) := by
        ext i
        by_cases hi : F.natDegree = i
        · simp [hi]
        · simp only [coeff_monomial, if_neg hi]
          by_contra hc
          have hm := (hGmem i).mpr (Finset.mem_erase.mpr ⟨Ne.symm hi, mem_support_iff.mpr hc⟩)
          simp [hG] at hm
      have hroot : ¬ F.IsRoot z := by
        rw [hmono, IsRoot, eval_monomial]
        exact mul_ne_zero (mem_support_iff.mp htop) (pow_ne_zero _ hz)
      rw [rootMultiplicity_eq_zero hroot]
      exact Finset.card_pos.mpr ⟨_, htop⟩
    · have hsub : G.support ⊆ F.support.erase F.natDegree :=
        fun i hi => (hGmem i).mp hi
      have hcard : G.support.card < F.support.card :=
        (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem htop)
      have hbound := ih G hcard hG
      let q := X - C z
      have hdF : q ^ F.rootMultiplicity z ∣ F := F.pow_rootMultiplicity_dvd z
      have hdDeriv : q ^ (F.rootMultiplicity z - 1) ∣ F.derivative :=
        pow_sub_one_dvd_derivative_of_pow_dvd hdF
      have hdF' : q ^ (F.rootMultiplicity z - 1) ∣ F :=
        (pow_dvd_pow q (Nat.sub_le _ _)).trans hdF
      have hdiv : q ^ (F.rootMultiplicity z - 1) ∣ G :=
        dvd_sub (dvd_mul_of_dvd_right hdDeriv _) (dvd_mul_of_dvd_right hdF' _)
      have hmult := (le_rootMultiplicity_iff hG).mpr hdiv
      omega

end OMA.X_arxiv_1904_00702

open OMA.X_arxiv_1904_00702

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro F z hF hz _
  have h := bound z hz F hF
  omega
