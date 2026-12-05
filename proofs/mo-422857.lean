import OMAStatements.S_mo_422857

namespace OMA.X_mo_422857

open Polynomial

noncomputable def poly (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), monomial i (a (n - i))

lemma poly_eval (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    (poly n a).eval z = ∑ i ∈ Finset.range (n + 1), a (n - i) * z ^ i := by
  simp [poly, eval_finsetSum]

lemma poly_coeff (n : ℕ) (a : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    (poly n a).coeff i = a (n - i) := by
  rw [poly, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_monomial, hji]
  · simp [hi, Nat.lt_succ_iff]

lemma smoothDeriv {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv v) := by
  exact (contDiff_infty_iff_deriv.mp hv).2

lemma smoothHasDeriv {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : ℝ) :
    HasDerivAt v (deriv v x) x :=
  (hv.differentiable (by simp) x).hasDerivAt

lemma deriv_sum (n : ℕ) (v : ℕ → ℝ → ℝ) (hv : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (v i))
    (z x : ℝ) :
    deriv (fun y => ∑ i ∈ Finset.range (n + 1), v (n - i) y * z ^ i) x =
      ∑ i ∈ Finset.range (n + 1), deriv (v (n - i)) x * z ^ i :=
  (HasDerivAt.fun_sum fun i _ => (smoothHasDeriv (hv (n - i)) x).mul_const (z ^ i)).deriv

end OMA.X_mo_422857

open Polynomial OMA.X_mo_422857 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_422857.main := by
  intro n u f g h hu hf hg hh _ h1 h2 h3 l hl hln x
  let q : ℝ → ℝ := fun x => 4 * u x - deriv (deriv u) x
  let dq : ℝ → ℝ := fun x => 4 * deriv u x - deriv (deriv (deriv u)) x
  have hq (t : ℝ) : HasDerivAt q (dq t) t :=
    ((smoothHasDeriv hu t).const_mul 4).sub (smoothHasDeriv (smoothDeriv (smoothDeriv hu)) t)
  have hp1 (t : ℝ) :
      poly n (fun i => deriv (f i) t) =
        C 2 * (poly n (fun i => g i t) - poly n (fun i => f i t)) := by
    apply Polynomial.funext
    intro z
    simpa [poly_eval, deriv_sum n f hf] using h1 z t
  have hp2 (t : ℝ) :
      X * poly n (fun i => deriv (g i) t) =
        C (q t) * poly n (fun i => f i t) - poly n (fun i => h i t) := by
    apply Polynomial.funext
    intro z
    simpa [q, poly_eval, deriv_sum n g hg] using h2 z t
  have hp3 (t : ℝ) :
      poly n (fun i => deriv (h i) t) =
        C 2 * poly n (fun i => h i t) - C (2 * q t) * poly n (fun i => g i t) := by
    apply Polynomial.funext
    intro z
    simpa [q, poly_eval, deriv_sum n h hh] using h3 z t
  have hf₁ (j : ℕ) (hj : j ≤ n) (t : ℝ) :
      deriv (f j) t = 2 * (g j t - f j t) := by
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (n - j)) (hp1 t)
    simpa only [coeff_C_mul, coeff_sub, poly_coeff _ _ _ (by omega : n - j ≤ n),
      show n - (n - j) = j by omega] using hc
  have hg₁ (t : ℝ) : h (l - 1) t = q t * f (l - 1) t - deriv (g l) t := by
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (n - l + 1)) (hp2 t)
    simp only [coeff_X_mul, coeff_sub, coeff_C_mul,
      poly_coeff _ _ _ (by omega : n - l ≤ n), poly_coeff _ _ _ (by omega : n - l + 1 ≤ n),
      show n - (n - l) = l by omega, show n - (n - l + 1) = l - 1 by omega] at hc
    linarith
  have hh₁ (t : ℝ) :
      deriv (h (l - 1)) t = 2 * h (l - 1) t - 2 * q t * g (l - 1) t := by
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (n - (l - 1))) (hp3 t)
    simpa only [coeff_sub, coeff_C_mul, poly_coeff _ _ _ (by omega : n - (l - 1) ≤ n),
      show n - (n - (l - 1)) = l - 1 by omega] using hc
  have hgrepr : g l = fun t => f l t + deriv (f l) t / 2 := by
    funext t
    linarith only [hf₁ l hln t]
  have hgd : deriv (g l) = fun t => deriv (f l) t + deriv (deriv (f l)) t / 2 := by
    funext t
    rw [hgrepr]
    exact ((smoothHasDeriv (hf l) t).add ((smoothHasDeriv (smoothDeriv (hf l)) t).div_const 2)).deriv
  have hgdd : deriv (deriv (g l)) x =
      deriv (deriv (f l)) x + deriv (deriv (deriv (f l))) x / 2 := by
    rw [hgd]
    exact ((smoothHasDeriv (smoothDeriv (hf l)) x).add
      ((smoothHasDeriv (smoothDeriv (smoothDeriv (hf l))) x).div_const 2)).deriv
  have hrepr : h (l - 1) = fun t => q t * f (l - 1) t - deriv (g l) t := funext hg₁
  have hd : deriv (h (l - 1)) x =
      dq x * f (l - 1) x + q x * deriv (f (l - 1)) x - deriv (deriv (g l)) x := by
    rw [hrepr]
    exact (((hq x).mul (smoothHasDeriv (hf (l - 1)) x)).sub
      (smoothHasDeriv (smoothDeriv (hg l)) x)).deriv
  have he := hh₁ x
  rw [hd, hg₁, hgdd, hgd] at he
  have hprev : g (l - 1) x = f (l - 1) x + deriv (f (l - 1)) x / 2 := by
    linarith only [hf₁ (l - 1) (by omega) x]
  rw [hprev] at he
  change _ = -2 * (2 * q x * deriv (f (l - 1)) x + dq x * f (l - 1) x)
  linear_combination 2 * he
