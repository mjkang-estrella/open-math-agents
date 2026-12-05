import OMAStatements.S_mo_40802

namespace OMA.X_mo_40802

open Matrix OMA.S_mo_40802

theorem uniq {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A X Y : Matrix n n R)
    (hX : IsGroupInverse A X) (hY : IsGroupInverse A Y) : Y = X := by
  obtain ⟨x1, x2, x3⟩ := hX
  obtain ⟨y1, y2, y3⟩ := hY
  have hAX : A * X = Y * A := by
    calc A * X = (A * Y * A) * X := by rw [y1]
      _ = (A * Y) * (A * X) := by simp only [Matrix.mul_assoc]
      _ = (Y * A) * (X * A) := by rw [y3, x3]
      _ = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
      _ = Y * A := by rw [x1]
  have hAX' : A * X = A * Y := by rw [hAX, y3]
  calc Y = Y * A * Y := y2.symm
    _ = (A * X) * Y := by rw [← hAX]
    _ = (A * Y) * Y := by rw [hAX']
    _ = (X * A) * Y := by rw [← hAX', x3]
    _ = X * (A * Y) := by rw [Matrix.mul_assoc]
    _ = X * (A * X) := by rw [hAX']
    _ = X := by rw [← Matrix.mul_assoc, x2]

theorem part1 {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (v u : n → R) (hv : A.mulVec v = 0) (hu : Matrix.vecMul u A = 0)
    (huv : dotProduct u v = 1) (hB : IsUnit (A + Matrix.vecMulVec v u).det) :
    IsGroupInverse A ((A + Matrix.vecMulVec v u)⁻¹ - Matrix.vecMulVec v u) := by
  set E := Matrix.vecMulVec v u with hE
  set B := A + E with hBdef
  have AE : A * E = 0 := by rw [hE, mul_vecMulVec, hv, zero_vecMulVec]
  have EA : E * A = 0 := by rw [hE, vecMulVec_mul, hu, vecMulVec_zero]
  have EE : E * E = E := by rw [hE, vecMulVec_mul_vecMulVec, huv, one_smul]
  have BE : B * E = E := by rw [hBdef, Matrix.add_mul, AE, EE, zero_add]
  have EB : E * B = E := by rw [hBdef, Matrix.mul_add, EA, EE, zero_add]
  have hBi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hiB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have EBi : E * B⁻¹ = E := by
    calc E * B⁻¹ = (E * B) * B⁻¹ := by rw [EB]
      _ = E := by rw [Matrix.mul_assoc, hBi, Matrix.mul_one]
  have BiE : B⁻¹ * E = E := by
    calc B⁻¹ * E = B⁻¹ * (B * E) := by rw [BE]
      _ = E := by rw [← Matrix.mul_assoc, hiB, Matrix.one_mul]
  have ABi : A * B⁻¹ = 1 - E := by
    have : A = B - E := by rw [hBdef]; abel
    rw [this, Matrix.sub_mul, hBi, EBi]
  have BiA : B⁻¹ * A = 1 - E := by
    have : A = B - E := by rw [hBdef]; abel
    rw [this, Matrix.mul_sub, hiB, BiE]
  have AX : A * (B⁻¹ - E) = 1 - E := by rw [Matrix.mul_sub, ABi, AE, sub_zero]
  have XA : (B⁻¹ - E) * A = 1 - E := by rw [Matrix.sub_mul, BiA, EA, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [AX, Matrix.sub_mul, Matrix.one_mul, EA, sub_zero]
  · rw [XA, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, EBi, EE, sub_self, sub_zero]
  · rw [AX, XA]

theorem part2 {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (v u : n → K) (hv : A.mulVec v = 0)
    (hker : ∀ x, A.mulVec x = 0 → ∃ c : K, x = c • v)
    (hu : Matrix.vecMul u A = 0) (huv : dotProduct u v = 1) :
    IsUnit (A + Matrix.vecMulVec v u).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.add_mulVec, vecMulVec_mulVec, op_smul_eq_smul] at hx
  have h1 : u ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, hu, zero_dotProduct]
  have h2 : u ⬝ᵥ x = 0 := by
    have := congrArg (fun w => u ⬝ᵥ w) hx
    simp only [dotProduct_add, h1, zero_add, dotProduct_zero, dotProduct_smul, huv,
      smul_eq_mul, mul_one] at this
    exact this
  have hAx : A *ᵥ x = 0 := by
    rw [h2] at hx
    simpa using hx
  obtain ⟨c, rfl⟩ := hker x hAx
  rw [dotProduct_smul, huv, smul_eq_mul, mul_one] at h2
  exact hx0 (by rw [h2, zero_smul])

end OMA.X_mo_40802

open OMA.X_mo_40802 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_40802.main := by
  refine ⟨fun n R _ _ _ A v u hv hu huv hB => ?_, fun n K _ _ _ A v u hv hker hu huv =>
    part2 A v u hv hker hu huv, fun m P lam v u hPv huP huv hker => ?_⟩
  · exact ⟨part1 A v u hv hu huv hB, fun Y hY => uniq _ _ _ (part1 A v u hv hu huv hB) hY⟩
  · intro A E X
    have hv : A.mulVec v = 0 := by
      simp [A, Matrix.sub_mulVec, hPv, Matrix.smul_mulVec]
    have hu : Matrix.vecMul u A = 0 := by
      simp [A, Matrix.vecMul_sub, huP, Matrix.vecMul_smul]
    have hk : ∀ x, A.mulVec x = 0 → ∃ c : ℝ, x = c • v := by
      intro x hx
      apply hker
      simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec] at hx
      exact (sub_eq_zero.mp hx).symm
    have hB := part2 A v u hv hk hu huv
    exact ⟨hB, part1 A v u hv hu huv hB, fun Y hY => uniq _ _ _ (part1 A v u hv hu huv hB) hY⟩
