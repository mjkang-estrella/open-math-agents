import Mathlib

/-!
https://mathoverflow.net/questions/197844 asks whether a function on a bounded
subgraph, zero on its base, has a zero-trace Sobolev extension to the upper
half-space with arbitrarily small exterior gradient energy. A MathOverflow
answer suggests a negative answer by minimizing an energy for a cube.

We write a point as horizontal coordinates and a real height. The coordinate
spaces use the product Lebesgue measure. The gradient is a Euclidean vector,
with its last coordinate vertical. We use the absolutely-continuous-on-lines
characterization of Sobolev functions: on almost every coordinate line there
is a continuous representative whose increments are integrals of the indicated
partial derivative. On a half-space membership in the zero-trace space is
equivalent to Sobolev membership of the extension by zero. Representatives
may be chosen to equal the prescribed data on the subgraph, including its base.
The energy is the iterated Lebesgue integral over the exterior.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_197844

open MeasureTheory Set
open scoped ENNReal

abbrev Horizontal (m : ℕ) := Fin m → ℝ
abbrev Point (m : ℕ) := Horizontal m × ℝ
abbrev Vector (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

def subgraph {m : ℕ} (D : Set (Horizontal m)) (A : Horizontal m → ℝ) : Set (Point m) :=
  {z | z.1 ∈ D ∧ 0 ≤ z.2 ∧ z.2 < A z.1}

def OnLine (v g : ℝ → ℝ) : Prop :=
  ∃ w : ℝ → ℝ, Continuous w ∧ v =ᵐ[volume] w ∧ ∀ a b,
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = w b - w a

def ZeroTrace {m : ℕ} (p : ℝ) (v : Point m → ℝ) (G : Point m → Vector m) : Prop :=
  MemLp v (ENNReal.ofReal p) volume ∧ MemLp G (ENNReal.ofReal p) volume ∧
  (∀ᵐ z ∂volume, z.2 ≤ 0 → v z = 0) ∧
  (∀ i : Fin m, ∀ᵐ y : ℝ ∂volume, ∀ᵐ x : Horizontal m ∂volume,
    OnLine (fun t => v (Function.update x i t, y))
      (fun t => G (Function.update x i t, y) i.castSucc)) ∧
  (∀ᵐ x : Horizontal m ∂volume, OnLine (fun t => v (x,t)) (fun t => G (x,t) (Fin.last m)))

noncomputable def exterior {m : ℕ} (U : Set (Point m)) (p : ℝ)
    (G : Point m → Vector m) : ℝ≥0∞ := by
  classical
  exact ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x, if (x,y) ∈ U then 0 else ENNReal.ofReal (‖G (x,y)‖ ^ p)

theorem main : ∀ (m : ℕ) (D : Set (Horizontal m)) (A : Horizontal m → ℝ) (u : Point m → ℝ),
    IsOpen D → D.Nonempty → Convex ℝ D → Bornology.IsBounded D →
    (∃ K, LipschitzOnWith K A D) → (∀ x ∈ D, 0 < A x) →
    Bornology.IsBounded (subgraph D A) → ContDiffOn ℝ 1 u (closure (subgraph D A)) →
    (∀ z ∈ closure (subgraph D A), z.2 = 0 → u z = 0) →
    ∀ p : ℝ, 1 < p → ∀ ε : ℝ, 0 < ε → ∃ (v : Point m → ℝ) (G : Point m → Vector m),
      ZeroTrace p v G ∧ Set.EqOn v u (subgraph D A) ∧
      exterior (subgraph D A) p G < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_197844
