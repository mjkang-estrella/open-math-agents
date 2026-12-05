import OMAStatements.S_arxiv_2506_22522

open Finset RCLike

namespace OMA.X_arxiv_2506_22522

private theorem box_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℕ → E) (δ : ℝ) (c : ℕ → ℝ) (A : Finset ℕ) (v : E)
    (hc : ∀ i ∈ A, 0 ≤ c i ∧ c i ≤ 1)
    (hz : ∀ B ⊆ A, ‖v+∑ i ∈ B,z i‖ ≤ δ) :
    ‖v+∑ i ∈ A,c i • z i‖ ≤ δ := by
  induction A using Finset.induction_on generalizing v with
  | empty => exact by simpa using hz ∅ (empty_subset _)
  | insert i A hi ih =>
    obtain ⟨hci,hci'⟩ := hc i (mem_insert_self _ _)
    have hc' (j) (hj : j ∈ A) := hc j (mem_insert_of_mem hj)
    let u := ∑ j ∈ A, c j • z j
    have h₁ : ‖v+u‖ ≤ δ := ih v hc' (fun B hB => hz B (hB.trans (subset_insert _ _)))
    have h₂ : ‖(v+z i)+u‖ ≤ δ := by
      apply ih (v+z i) hc'
      intro B hB
      have hiB : i ∉ B := fun h => hi (hB h)
      have hsub : insert i B ⊆ insert i A := by
        intro j hj
        rcases mem_insert.mp hj with rfl | he
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hB he)
      simpa [sum_insert hiB,add_assoc] using hz _ hsub
    have he : v+(c i • z i+u) = (1-c i) • (v+u)+c i • ((v+z i)+u) := by
      module
    rw [sum_insert hi,he]
    calc
      _ ≤ ‖(1-c i) • (v+u)‖+‖c i • ((v+z i)+u)‖ := norm_add_le _ _
      _ = (1-c i)*‖v+u‖+c i*‖(v+z i)+u‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hci'),abs_of_nonneg hci]
      _ ≤ (1-c i)*δ+c i*δ := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hci'))
        (mul_le_mul_of_nonneg_left h₂ hci)
      _ = δ := by ring

private theorem signed_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℕ → E) (δ : ℝ) (c : ℕ → ℝ) (A : Finset ℕ) (hc : ∀ i ∈ A, |c i| ≤ 1)
    (hz : ∀ B ⊆ A, ‖∑ i ∈ B,z i‖ ≤ δ) :
    ‖∑ i ∈ A,c i • z i‖ ≤ 2*δ := by
  let p (i : ℕ) := max (c i) 0
  let n (i : ℕ) := max (-c i) 0
  have hpc (i) (hi : i ∈ A) : 0 ≤ p i ∧ p i ≤ 1 :=
    ⟨le_max_right _ _,max_le (abs_le.mp (hc i hi)).2 (by norm_num)⟩
  have hnc (i) (hi : i ∈ A) : 0 ≤ n i ∧ n i ≤ 1 :=
    ⟨le_max_right _ _,max_le (by linarith [(abs_le.mp (hc i hi)).1]) (by norm_num)⟩
  have hp := box_bound z δ p A 0 hpc (by simpa using hz)
  have hn := box_bound z δ n A 0 hnc (by simpa using hz)
  simp only [zero_add] at hp hn
  have hc' (i : ℕ) : c i = p i-n i := by
    dsimp [p,n]
    rcases le_total (c i) 0 with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  calc
    ‖∑ i ∈ A,c i • z i‖ = ‖(∑ i ∈ A,p i • z i)-(∑ i ∈ A,n i • z i)‖ := by
      simp_rw [← sum_sub_distrib,← sub_smul,← hc']
    _ ≤ ‖∑ i ∈ A,p i • z i‖ + ‖∑ i ∈ A,n i • z i‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end OMA.X_arxiv_2506_22522

open OMA.X_arxiv_2506_22522

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22522.main := by
  intro 𝕜 E _ _ _ _ z
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  rw [summable_iff_vanishing_norm]
  constructor
  · intro h ε hε
    obtain ⟨S,hS⟩ := h (ε/5) (by positivity)
    refine ⟨S.sup id+1,fun A hA c hc => ?_⟩
    have hz (B : Finset ℕ) (hB : B ⊆ A) : ‖∑ i ∈ B,z i‖ ≤ ε/5 := by
      apply (hS B _).le
      rw [disjoint_left]
      intro i hi his
      have hh := hA i (hB hi)
      have hs : i ≤ S.sup id := le_sup (f := id) his
      omega
    have hr := signed_bound z (ε/5) (fun i => re (c i)) A
      (fun i hi => (abs_re_le_norm _).trans (hc i hi)) hz
    have hm := signed_bound z (ε/5) (fun i => im (c i)) A
      (fun i hi => (abs_im_le_norm _).trans (hc i hi)) hz
    have hI : ‖(I : 𝕜)‖ ≤ 1 := by simp only [norm_I]; split <;> norm_num
    have he (i : ℕ) : c i • z i = re (c i) • z i + (I : 𝕜) • (im (c i) • z i) := by
      rw [real_smul_eq_coe_smul (K:=𝕜),real_smul_eq_coe_smul (K:=𝕜),smul_smul, mul_comm (I : 𝕜), ← add_smul, re_add_im]
    simp_rw [he,sum_add_distrib, ← smul_sum]
    have hi : ‖(I : 𝕜) • (∑ i ∈ A, im (c i) • z i)‖ ≤ 2*(ε/5) := by
      calc
        _ ≤ ‖(I : 𝕜)‖ * ‖∑ i ∈ A, im (c i) • z i‖ := norm_smul_le _ _
        _ ≤ 1 * (2*(ε/5)) := by gcongr
        _ = _ := one_mul _
    exact (norm_add_le _ _).trans_lt (by linarith)
  · intro h ε hε
    obtain ⟨M,hM⟩ := h ε hε
    refine ⟨range M,fun A hA => ?_⟩
    have hh := hM A (fun i hi => by
      by_contra! hlt
      exact (disjoint_left.mp hA hi (mem_range.mpr hlt))) (fun _ => (1:𝕜)) (by simp)
    simpa using hh
