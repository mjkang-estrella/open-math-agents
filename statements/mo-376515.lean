import Mathlib

/-!
# A simultaneous derivative shift in a double zeta function

Source: https://mathoverflow.net/questions/376515
Credit: @mjkang-estrella

The question asks for a zeta function in at least two exponents whose parameter
derivative shifts several exponents at once. Sum over positive integers m and n
with summand m to the power −s times (n + p m) to the power −t. At p = 1 this
is the Euler double zeta series, with the two positive indices m < n + m.
The shifts are −1 and +1, and the rational polynomial factor is −t.
The theorem gives a complex derivative and absolute convergence of both series
on an open domain. There is no posted answer on MathOverflow.
-/

namespace OMA.S_mo_376515

def indexVal (n : ℕ) : ℝ := (n : ℝ) + 1

noncomputable def term (s t p : ℂ) (i : ℕ × ℕ) : ℂ :=
  (indexVal i.1 : ℂ) ^ (-s) *
    ((indexVal i.2 : ℂ) + p * (indexVal i.1 : ℂ)) ^ (-t)

noncomputable def doubleZeta (s t p : ℂ) : ℂ := ∑' i, term s t p i

theorem main : ∀ s t p : ℂ, 1 < s.re → 1 < t.re → 0 < p.re →
    Summable (fun i => ‖term s t p i‖) ∧
    Summable (fun i => ‖term (s - 1) (t + 1) p i‖) ∧
    HasDerivAt (doubleZeta s t) (-t * doubleZeta (s - 1) (t + 1) p) p := by
  sorry

end OMA.S_mo_376515
