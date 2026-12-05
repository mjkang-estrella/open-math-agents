import OMAStatements.S_arxiv_1805_09873

namespace OMA.X_arxiv_1805_09873
open OMA.S_arxiv_1805_09873 Set
open scoped InnerProductSpace

lemma projection {n : ℕ} (y : Sample n) (K : Set (Sample n)) (hn : K.Nonempty)
    (hclosed : IsClosed K) (hc : Convex ℝ K) : ∃! r, bestFit y K r := by
  obtain ⟨r,hr,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hclosed.isComplete hc y
  refine ⟨r, ⟨hr,?_⟩, ?_⟩
  · intro s hs
    have hle : ‖y-r‖ ≤ ‖y-s‖ := hmin.trans_le (ciInf_le ⟨0,Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨s,hs⟩ : K))
    gcongr
  · rintro s ⟨hs,hsmin⟩
    have hinner := (norm_eq_iInf_iff_real_inner_le_zero hc hr).mp hmin s hs
    have hle := hsmin r hr
    have hsq := norm_sub_sq_real (y-r) (s-r)
    rw [show y-r-(s-r) = y-s by abel] at hsq
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (s-r)]

lemma closed_set {n : ℕ} (x : Fin n → ℝ) : IsClosed (concaveValues x) := by
  simp only [concaveValues, Set.setOf_forall]
  repeat' apply isClosed_iInter; intro _
  apply isClosed_le <;> fun_prop

lemma convex_set {n : ℕ} (x : Fin n → ℝ) : Convex ℝ (concaveValues x) := by
  intro r hr s hs a b ha hb hab i j k hij hjk
  have h₁ := mul_le_mul_of_nonneg_left (hr i j k hij hjk) ha
  have h₂ := mul_le_mul_of_nonneg_left (hs i j k hij hjk) hb
  change ((a*r k+b*s k)-(a*r j+b*s j))*(x j-x i) ≤ ((a*r j+b*s j)-(a*r i+b*s i))*(x k-x j)
  linarith only [h₁,h₂]

lemma zero_mem {n : ℕ} (x : Fin n → ℝ) : (0 : Sample n) ∈ concaveValues x := by
  intro i j k hij hjk
  simp

end OMA.X_arxiv_1805_09873

open OMA.S_arxiv_1805_09873 OMA.X_arxiv_1805_09873

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09873.main := by
  constructor
  · intro n x _ y
    exact projection y _ ⟨0,zero_mem x⟩ (closed_set x) (convex_set x)
  · intro n x _ y k
    refine projection y (concaveValues x ∩ {r | r k = 0}) ⟨0,zero_mem x,rfl⟩ ?_ ?_
    · exact (closed_set x).inter (isClosed_eq (by fun_prop) continuous_const)
    · apply (convex_set x).inter
      intro r hr s hs a b ha hb hab
      change a * r k + b * s k = 0
      change r k = 0 at hr
      change s k = 0 at hs
      simp [hr,hs]
