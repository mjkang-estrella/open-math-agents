import OMAStatements.S_mo_137321

namespace OMA.X_mo_137321

open OMA.S_mo_137321 Matrix

theorem int_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℤ)
    (hx : feasible A b x) : (fun i => (x i : ℝ)) ∈ realPoints A b := by
  intro i
  have h := hx i
  have e : (A.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ))) i = (((A *ᵥ x) i : ℤ) : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact_mod_cast h

theorem mulVec_le {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (hU : ∀ i j, 0 ≤ U i j)
    (y z : Fin m → ℝ) (h : ∀ j, y j ≤ z j) (i : Fin n) : (U *ᵥ y) i ≤ (U *ᵥ z) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hU i j)

end OMA.X_mo_137321

open OMA.X_mo_137321 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    have hs : OMA.S_mo_137321.search A b B = true ↔
        ∃ w : Fin n → Fin (2 * B + 1),
          OMA.S_mo_137321.feasible A b (OMA.S_mo_137321.latticePoint B w) := by
      unfold OMA.S_mo_137321.search
      exact decide_eq_true_iff
    rw [hs]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, hw⟩
    · rintro ⟨x, hx⟩
      have hr := hB _ (int_real A b x hx)
      have hxb : ∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ B := by
        intro i
        have := abs_le.mp (hr i)
        constructor
        · have h1 := this.1; exact_mod_cast h1
        · have h2 := this.2; exact_mod_cast h2
      refine ⟨fun i => ⟨(x i + B).toNat, ?_⟩, ?_⟩
      · have := hxb i
        omega
      · have e : OMA.S_mo_137321.latticePoint B (fun i => ⟨(x i + B).toNat, by have := hxb i; omega⟩) = x := by
          funext i
          simp only [OMA.S_mo_137321.latticePoint]
          have := hxb i
          omega
        rw [e]
        exact hx
  · intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    refine ⟨⌈C⌉₊, fun x hx i => ?_⟩
    have h1 := norm_le_pi_norm x i
    have h2 := hC x hx
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans h2).trans (Nat.le_ceil C)
  · intro B U V hUV hU hV hb x hx i
    have hAx : ∀ j, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) j ≤ (b j : ℝ) := hx
    have e1 : x = U *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have e2 : -x = V *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hV, Matrix.neg_mulVec, Matrix.one_mulVec]
    have u1 := mulVec_le U (fun i j => (hUV i j).1) _ _ hAx i
    have v1 := mulVec_le V (fun i j => (hUV i j).2) _ _ hAx i
    rw [← e1] at u1
    rw [← e2] at v1
    have hb1 := (hb i).1
    have hb2 := (hb i).2
    rw [Pi.neg_apply] at v1
    rw [abs_le]
    constructor <;> linarith
