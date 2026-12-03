import Mathlib

/-!
https://mathoverflow.net/questions/338376 asks for a polygonal trap for a parallel
beam under a modified reflection law or gravity. We use the suggested law which
multiplies the angle with the inward normal by a fixed factor r in (0,1).
Take a rectangle of height one, with its left side open and the other three
sides reflecting. Rays enter at (0,y) travelling down and right at angle a to
the vertical, with y ranging over the full open entrance. Their first impacts
are on the floor. The subsequent impacts alternate between floor and ceiling.
A vertical traversal of height one with angle b uses horizontal displacement
tan b and, at unit speed, time 1/cos b. The theorem places every impact
strictly between the ends of its mirror and every open flight segment inside
the rectangle, and proves that the flight times have unbounded total duration.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_338376

noncomputable def angle (r a : ℝ) (n : ℕ) : ℝ := r ^ (n + 1) * a

noncomputable def impact (r a y : ℝ) : ℕ → ℝ
  | 0 => y * Real.tan a
  | n + 1 => impact r a y n + Real.tan (angle r a n)

def level (n : ℕ) : ℝ := if Even n then 0 else 1

noncomputable def entry (a y t : ℝ) : ℝ × ℝ :=
  (t * (y * Real.tan a), (1 - t) * y)

noncomputable def flight (r a y : ℝ) (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (impact r a y n + t * Real.tan (angle r a n),
   (1-t) * level n + t * level (n+1))

theorem main : ∀ r a : ℝ, 0 < r → r < 1 → 0 < a → a < Real.pi / 2 →
    let W := 1 + (a / Real.cos a) / (1-r)
    0 < W ∧
      (∀ y ∈ Set.Ioo (0 : ℝ) 1,
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, entry a y t ∈ Set.Ioo 0 W ×ˢ Set.Ioo 0 1) ∧
        (∀ n, impact r a y n ∈ Set.Ioo 0 W) ∧
        (∀ n, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          flight r a y n t ∈ Set.Ioo 0 W ×ˢ Set.Ioo 0 1)) ∧
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (Real.cos (angle r a n))⁻¹)
        Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_338376
