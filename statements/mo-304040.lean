import Mathlib

namespace OMA.S_mo_304040

open Filter
open scoped Topology BigOperators

/--
https://mathoverflow.net/questions/304040

The question proposes summing a divergent series by rewriting each
coefficient using a contour integral involving iterated exponentials
and the logarithmic derivative of a gamma quotient, then interchanging
the sum and integral. This asks whether the termwise contour formula
can give a limit for any series whose ordinary partial sums diverge.

The real parameter is the starting value of the exponential tower.
The residue at a nonnegative integer is the derivative weight from
the question, with residue at zero equal to one. Indexing starts at
zero, and the logarithmic derivative is written as the sum of simple
poles from zero through the term index, by the gamma recurrence.
An entire continuation of the numerator is allowed with precisely
the prescribed values at these poles. The circles have radii m plus
one half, enclose those poles in order, and avoid every pole. For
each fixed circle the termwise series is taken in its original order.

Already answered on MathOverflow: no.
Credit: @mjkang-estrella
-/
noncomputable def tower (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => Real.exp (tower x n)

noncomputable def residueWeight (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => residueWeight x n * tower x (n+1)

noncomputable def weight (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), residueWeight x j

noncomputable def contour (F : ℂ → ℂ) (m n : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ z in C(0, (m : ℝ) + 1/2), (∑ j ∈ Finset.range (n+1), (z - j)⁻¹) * F z

noncomputable def contourPartial (x : ℝ) (F : ℂ → ℂ) (a : ℕ → ℂ) (m N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), (contour F m n / weight x n) * a n

def ordinarySum (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), a j

theorem main :
    ∃ (x : ℝ) (F : ℂ → ℂ) (a G : ℕ → ℂ) (s : ℂ),
      Differentiable ℂ F ∧ (∀ n : ℕ, F n = residueWeight x n) ∧
      (∀ m, Tendsto (contourPartial x F a m) atTop (𝓝 (G m))) ∧
      Tendsto G atTop (𝓝 s) ∧ ¬ Tendsto (ordinarySum a) atTop (𝓝 s) := by
  sorry

end OMA.S_mo_304040
