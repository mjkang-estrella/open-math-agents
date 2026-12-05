import OMAStatements.S_mo_303109
open Matrix Set
open scoped BigOperators

namespace OMA.X_mo_303109

def q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ (A *ᵥ v)

def s {n : ℕ} (v : Fin n → ℝ) : ℝ := v ⬝ᵥ v

lemma s_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < s v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hc
    exact hv (funext hc)
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

lemma q_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (v : Fin n → ℝ) :
    q A (a • v) = a^2 * q A v := by
  rw [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    pow_two, mul_assoc, q]

lemma s_smul {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : s (a • v) = a^2 * s v := by
  rw [s,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc,s]

lemma bounds {n : ℕ} {U K : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A U)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < q (A x) v)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x ∈ K, ∀ v,
      c * s v ≤ q (A x) v ∧ q (A x) v ≤ C * s v := by
  let D := K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1
  let r (p : (Fin n → ℝ) × (Fin n → ℝ)) := q (A p.1) p.2 / s p.2
  have hnz (p : (Fin n → ℝ) × (Fin n → ℝ)) (hp : p ∈ D) : p.2 ≠ 0 := by
    have hnorm := Metric.mem_sphere.mp hp.2
    intro e
    simp [e] at hnorm
  have hA' : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1) D :=
    hA.comp continuous_fst.continuousOn (fun p hp => hKU hp.1)
  have hr : ContinuousOn r D := by
    apply ContinuousOn.div
    · unfold q Matrix.mulVec dotProduct
      apply continuousOn_finsetSum _
      intro i _
      refine (show ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i) D from by fun_prop).mul ?_
      apply continuousOn_finsetSum _
      intro j _
      exact ((continuous_apply_apply i j).comp_continuousOn hA').mul (by fun_prop)
    · unfold s dotProduct
      fun_prop
    · exact fun p hp => (s_pos (hnz p hp)).ne'
  have hD : IsCompact D := hK.prod (isCompact_sphere _ _)
  let E := insert (1 : ℝ) (r '' D)
  have hE : IsCompact E := (hD.image_of_continuousOn hr).insert _
  have hne : E.Nonempty := ⟨1, mem_insert _ _⟩
  have hpositive (y : ℝ) (hy : y ∈ E) : 0 < y := by
    rcases (mem_insert_iff.mp hy) with rfl | ⟨p,hp,rfl⟩
    · norm_num
    · exact div_pos (hpos _ (hKU hp.1) _ (hnz p hp)) (s_pos (hnz p hp))
  obtain ⟨c,hc,hmin⟩ := hE.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨C,hC,hmax⟩ := hE.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨c,C,hpositive c hc,hmin hC,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp [q,s]
  let w := ‖v‖⁻¹ • v
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    rw [show ‖w‖ = ‖(‖v‖⁻¹ : ℝ)‖ * ‖v‖ from norm_smul _ _,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvnorm), inv_mul_cancel₀ hvnorm.ne']
  have hmem : (x,w) ∈ D := ⟨hx, Metric.mem_sphere.mpr (by simpa using hw)⟩
  have hn : 0 < s w := s_pos (hnz _ hmem)
  have hp : r (x,w) ∈ E := mem_insert_of_mem _ ⟨_,hmem,rfl⟩
  have hleft := (le_div_iff₀ hn).mp (hmin hp)
  have hright := (div_le_iff₀ hn).mp (hmax hp)
  change c * s w ≤ q (A x) w at hleft
  change q (A x) w ≤ C * s w at hright
  dsimp only [w] at hleft hright
  rw [q_smul,s_smul,← mul_left_comm] at hleft
  rw [q_smul,s_smul,mul_left_comm C] at hright
  have hs : 0 < (‖v‖⁻¹ : ℝ)^2 := pow_pos (inv_pos.mpr hvnorm) 2
  exact ⟨(mul_le_mul_iff_right₀ hs).mp hleft,(mul_le_mul_iff_right₀ hs).mp hright⟩

end OMA.X_mo_303109

open OMA.X_mo_303109

theorem OMA.solution : type_of% @OMA.S_mo_303109.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n U A _ hA h
    exact fun K hKU hK => bounds hA h hKU hK
  · intro n U A _ _ h x hx v hv
    obtain ⟨c,C,hc,_,hb⟩ := h {x} (singleton_subset_iff.mpr hx) isCompact_singleton
    exact lt_of_lt_of_le (mul_pos hc (s_pos hv)) (hb x (mem_singleton _) v).1
  · intro n U A lam _ hA _ hpos h
    exact fun K hKU hK =>
      bounds hA (fun x hx v hv => lt_of_lt_of_le (mul_pos (hpos x hx) (s_pos hv)) (h x hx v))
        hKU hK
  · apply Continuous.continuousOn
    apply continuous_matrix
    intro i j
    fin_cases i
    fin_cases j
    simp only [Matrix.diagonal_apply_eq]
    fun_prop
  · intro x hx v hv
    have hv₀ : v 0 ≠ 0 := by
      intro h
      exact hv (funext fun i => Fin.cases h (fun j => Fin.elim0 j) i)
    simp only [Fin.sum_univ_one,Matrix.mulVec_diagonal]
    calc
      0 < x * (v 0 * v 0) := mul_pos hx.1 (mul_self_pos.mpr hv₀)
      _ = _ := by ring
  · rintro ⟨c,hc,h⟩
    let x := min (c/2) (1/2)
    have hx : x ∈ Ioo (0:ℝ) 1 := ⟨lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    have hxc : x < c := (min_le_left _ _).trans_lt (by linarith)
    have hh := h x hx (fun _ => 1)
    simp [Matrix.mulVec_diagonal] at hh
    exact (not_le_of_gt hxc) hh
