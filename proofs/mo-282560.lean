import OMAStatements.S_mo_282560

open OMA.S_mo_282560
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_282560.main := by
  intro A _ _ _
  constructor
  · rintro ⟨x, y, hxy⟩ C hT hM
    have hp (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b = b * a := by
      have hab : 0 ≤ a * b := by
        simpa only [LinearMap.mul'_apply] using hM _ (hT a b ha hb)
      calc
        a * b = star (a * b) := (IsSelfAdjoint.of_nonneg hab).star_eq.symm
        _ = b * a := by rw [star_mul, (IsSelfAdjoint.of_nonneg ha).star_eq, (IsSelfAdjoint.of_nonneg hb).star_eq]
    have vanish (g : A →ₗ[ℂ] A) (hg : ∀ a, 0 ≤ a → g a = 0) (a : A) : g a = 0 := by
      have hh : Submodule.span ℂ {b : A | 0 ≤ b} ≤ LinearMap.ker g := by
        apply Submodule.span_le.mpr
        intro b hb
        exact LinearMap.mem_ker.mpr (hg b hb)
      rw [CStarAlgebra.span_nonneg] at hh
      exact LinearMap.mem_ker.mp (hh (Submodule.mem_top (R := ℂ)))
    let m (a : A) : A →ₗ[ℂ] A := LinearMap.mul ℂ A a - (LinearMap.mul ℂ A).flip a
    have hmp (a : A) (ha : 0 ≤ a) (b : A) : a * b = b * a := by
      have h := vanish (m a) (fun v hv => sub_eq_zero.mpr (hp a v ha hv)) b
      exact sub_eq_zero.mp h
    have h := vanish (m x) (fun v hv => sub_eq_zero.mpr (hmp v hv x).symm) y
    exact hxy (sub_eq_zero.mp h)
  · intro h
    intro t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hz
      rw [LinearMap.mul'_apply]
      exact Commute.mul_nonneg ha hb (h a b)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_nonneg ha hb
