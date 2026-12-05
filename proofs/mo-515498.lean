import OMAStatements.S_mo_515498

namespace OMA.X_mo_515498

private theorem plane_dist_sq (x y u v : ℝ) :
    dist (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) !₂[u, v] ^ 2 = (x - u) ^ 2 + (y - v) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

end OMA.X_mo_515498

open OMA.X_mo_515498 in
set_option maxHeartbeats 1900000 in
theorem OMA.solution : type_of% @OMA.S_mo_515498.main := by
  intro w h a b c x ha hb hc hah hch hleft hright hAB hBC hBA' hAC' hBO
  have hpos : 0 < h := ha.trans hah
  have hAB₂ := congrArg (fun t : ℝ => t ^ 2) hAB
  have hBC₂ := congrArg (fun t : ℝ => t ^ 2) hBC
  have hBA₂ := congrArg (fun t : ℝ => t ^ 2) hBA'
  have hAC₂ := congrArg (fun t : ℝ => t ^ 2) hAC'
  have hBO₂ := congrArg (fun t : ℝ => t ^ 2) hBO
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i
    fin_cases i <;> rfl
  rw [hzero] at hBO₂
  simp only [plane_dist_sq, sub_zero] at hAB₂ hBC₂ hBA₂ hAC₂ hBO₂
  let A := Real.sqrt a
  let B := Real.sqrt b
  let C := Real.sqrt c
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hB : 0 < B := Real.sqrt_pos.mpr hb
  have hC : 0 < C := Real.sqrt_pos.mpr hc
  have hA₂ : A ^ 2 = a := Real.sq_sqrt ha.le
  have hB₂ : B ^ 2 = b := Real.sq_sqrt hb.le
  have hC₂ : C ^ 2 = c := Real.sq_sqrt hc.le
  have hAB₁ : w - a + x = 2 * A * B := by
    apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
    have he : (w - a + x) ^ 2 = 4 * a * b := by nlinarith only [hAB₂]
    rw [he, ← hA₂, ← hB₂]
    ring
  have hBC₁ : w - c - x = 2 * B * C := by
    apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
    have he : (w - c - x) ^ 2 = 4 * b * c := by nlinarith only [hBC₂]
    rw [he, ← hB₂, ← hC₂]
    ring
  have hAC₁ : 2 * h - a - c = 2 * A * C := by
    apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
    have he : (2 * h - a - c) ^ 2 = 4 * a * c := by nlinarith only [hAC₂]
    rw [he, ← hA₂, ← hC₂]
    ring
  have hh : h = (A + C) ^ 2 / 2 := by
    linear_combination (1 / 2) * hAC₁ - (1 / 2) * hA₂ - (1 / 2) * hC₂
  have hh₂ : (A + C) ^ 2 = 2 * h := by rw [hh]; ring
  have hx : x = (A - C) * (B + (A + C) / 2) := by
    linear_combination (1 / 2) * hAB₁ - (1 / 2) * hBC₁ - (1 / 2) * hA₂ + (1 / 2) * hC₂
  have hfactor : 4 * A * C * B = (A + C) * (A ^ 2 + C ^ 2) := by
    have he := hBO₂
    rw [hx, hh, ← hB₂] at he
    have hz : (2 * B + A + C) * (4 * A * C * B - (A + C) * (A ^ 2 + C ^ 2)) = 0 := by
      linear_combination -2 * he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
  have horth : x * (w - a) = (h - a) * (h - b) := by
    linear_combination (1 / 4) * hAB₂ - (1 / 4) * hBA₂
  let q := A * B - x
  have hq : q = C * B - (a - c) / 2 := by
    dsimp [q]
    linear_combination -(1 / 2) * hAB₁ + (1 / 2) * hBC₁
  have hq₂ : q ^ 2 = h * (a + b - h) := by
    have hab : (A * B) ^ 2 = a * b := by rw [mul_pow, hA₂, hB₂]
    dsimp [q]
    linear_combination hab + x * hAB₁ - horth
  have hline : 2 * A * q = (A + C) * (h - a) := by
    rw [hq, ← hA₂, ← hC₂, hh]
    linear_combination (1 / 2) * hfactor
  have heq := congrArg (fun t : ℝ => t ^ 2) hline
  simp only [mul_pow] at heq
  rw [hA₂, hq₂, hh₂] at heq
  have hres : a ^ 2 + 2 * a * b = h ^ 2 := by
    have hz : (2 * h) * (a ^ 2 + 2 * a * b - h ^ 2) = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
  have hnorm : (w - a) ^ 2 + (h - a) ^ 2 = a ^ 2 + 2 * a * b := by
    linear_combination hAB₂ - hBO₂ - 2 * horth
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [plane_dist_sq]
  linear_combination 4 * hnorm + 4 * hres
