import OMAStatements.S_mo_412168
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace OMA.X_mo_412168

noncomputable def series (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)

private lemma exp_series (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private lemma exp_split (u z : ℂ) (hu : u ^ 3 = 1) :
    Complex.exp (u * z) = series 0 z + u * series 1 z + u ^ 2 * series 2 z := by
  have hsum := ((Equiv.prodComm (Fin 3) ℕ).trans (Nat.divModEquiv 3).symm).hasSum_iff.mpr (exp_series (u * z))
  dsimp [Function.comp_def] at hsum
  have h := hsum.prod_fiberwise (g := fun k : Fin 3 => u ^ k.val * series k.val z)
    (fun k => by
      have hsub := (exp_series z).summable.comp_injective
        (i := fun n : ℕ => 3 * n + k.val) (by intro i j hij; change 3 * i + k.val = 3 * j + k.val at hij; omega)
      have hs := hsub.hasSum.mul_left (u ^ k.val)
      change HasSum (fun n : ℕ => _) _
      refine hs.congr_fun fun n => ?_
      change (u * z) ^ (n * 3 + k.val) / ((n * 3 + k.val).factorial : ℂ) =
        u ^ k.val * (z ^ (3 * n + k.val) / ((3 * n + k.val).factorial : ℂ))
      rw [mul_comm n 3, mul_pow, pow_add u, pow_mul, hu, one_pow, one_mul]
      ring)
  have he := h.unique (hasSum_fintype _)
  rw [Fin.sum_univ_three] at he
  simpa using he

private lemma coeffs_zero (a b c w : ℂ) (hw₁ : w ≠ 1) (hw₂ : w ^ 2 ≠ 1)
    (hww : w ≠ w ^ 2) (h0 : a + b + c = 0)
    (h1 : a + w * b + w ^ 2 * c = 0)
    (h2 : a + w ^ 2 * b + (w ^ 2) ^ 2 * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have he1 : (w - 1) * (b + (w + 1) * c) = 0 := by linear_combination h1 - h0
  have he2 : (w ^ 2 - 1) * (b + (w ^ 2 + 1) * c) = 0 := by linear_combination h2 - h0
  have h1' := (mul_eq_zero.mp he1).resolve_left (sub_ne_zero.mpr hw₁)
  have h2' := (mul_eq_zero.mp he2).resolve_left (sub_ne_zero.mpr hw₂)
  have hc : (w - w ^ 2) * c = 0 := by linear_combination h1' - h2'
  have hc₀ := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hww)
  have hb₀ : b = 0 := by simpa [hc₀] using h1'
  exact ⟨by simpa [hc₀, hb₀] using h0, hb₀, hc₀⟩

end OMA.X_mo_412168

open OMA.X_mo_412168

theorem OMA.solution : type_of% @OMA.S_mo_412168.main := by
  intro x y
  change series 0 (x + y) = _ ∧ series 1 (x + y) = _ ∧ series 2 (x + y) = _
  let a := series 0 (x + y) - (series 0 x * series 0 y + series 2 x * series 1 y + series 1 x * series 2 y)
  let b := series 1 (x + y) - (series 1 x * series 0 y + series 0 x * series 1 y + series 2 x * series 2 y)
  let c := series 2 (x + y) - (series 2 x * series 0 y + series 1 x * series 1 y + series 0 x * series 2 y)
  have evaluate (u : ℂ) (hu : u ^ 3 = 1) : a + u * b + u ^ 2 * c = 0 := by
    have he : Complex.exp (u * (x + y)) = Complex.exp (u * x) * Complex.exp (u * y) := by
      rw [mul_add, Complex.exp_add]
    rw [exp_split u (x + y) hu, exp_split u x hu, exp_split u y hu] at he
    dsimp [a, b, c]
    linear_combination he + (series 1 x * series 2 y + series 2 x * series 1 y +
      u * series 2 x * series 2 y) * hu
  let w := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
  have hw : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hw₁ : w ≠ 1 := by
    intro h
    have hd := (hw.pow_eq_one_iff_dvd 1).mp (by simpa using h)
    norm_num at hd
  have hw₂ : w ^ 2 ≠ 1 := by
    intro h
    have hd := (hw.pow_eq_one_iff_dvd 2).mp h
    norm_num at hd
  have hw₀ : w ≠ 0 := Complex.exp_ne_zero _
  have hww : w ≠ w ^ 2 := by
    intro h
    apply hw₁
    apply mul_left_cancel₀ hw₀
    simpa [pow_two] using h.symm
  have hw₂' : (w ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, hw.pow_eq_one, one_pow]
  obtain ⟨ha, hb, hc⟩ := coeffs_zero a b c w hw₁ hw₂ hww
    (by simpa using evaluate 1 (by simp)) (evaluate w hw.pow_eq_one) (evaluate (w ^ 2) hw₂')
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩
