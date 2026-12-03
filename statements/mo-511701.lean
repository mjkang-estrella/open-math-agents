import Mathlib

/-!
Source: https://mathoverflow.net/questions/511701

The question asks if pointwise hinge comparison on a locally compact length
space gives a radius uniform over hinges in a compact neighborhood of
each point. Pointwise comparison tests the initial subhinges of each fixed
pair of geodesics, with a radius depending on that pair.

Length is Euclidean-parameter variation of a continuous curve. A geodesic
edge is parameterized by arclength on a nontrivial closed interval.
The Euclidean comparison cosines define the Alexandrov angle by their
joint limit as both parameters decrease to zero. Comparison uses the
cosines from the three constant-curvature laws of cosines and reverses
the inequality since cosine decreases on the angular range. In positive
curvature the comparison is tested where the model triangle is defined.

The MathOverflow reply cites the open problem for comparison on entire
hinges. It does not settle the stated initial-subhinge hypothesis.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_511701

open Set

def LengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ p q : X, ∀ ε : ℝ, 0 < ε →
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist p q + ε)

structure Edge (X : Type*) [MetricSpace X] (p : X) where
  len : ℝ
  len_pos : 0 < len
  path : ℝ → X
  start : path 0 = p
  arc : ∀ s ∈ Icc 0 len, ∀ t ∈ Icc 0 len, dist (path s) (path t) = |s - t|

noncomputable def ModelCos (κ s t d : ℝ) : ℝ :=
  if 0 < κ then
    (Real.cos (Real.sqrt κ * d) - Real.cos (Real.sqrt κ * s) * Real.cos (Real.sqrt κ * t)) /
      (Real.sin (Real.sqrt κ * s) * Real.sin (Real.sqrt κ * t))
  else if κ < 0 then
    (Real.cosh (Real.sqrt (-κ) * s) * Real.cosh (Real.sqrt (-κ) * t) -
      Real.cosh (Real.sqrt (-κ) * d)) /
      (Real.sinh (Real.sqrt (-κ) * s) * Real.sinh (Real.sqrt (-κ) * t))
  else (s ^ 2 + t ^ 2 - d ^ 2) / (2 * s * t)

def Admissible (κ s t d : ℝ) : Prop :=
  0 < κ → s + t + d < 2 * Real.pi / Real.sqrt κ

def AngleCos {X : Type*} [MetricSpace X] {p : X} (a b : Edge X p) (u : ℝ) : Prop :=
  u ∈ Icc (-1) 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s ∈ Ioc 0 a.len, ∀ t ∈ Ioc 0 b.len, s < δ → t < δ →
      |ModelCos 0 s t (dist (a.path s) (b.path t)) - u| < ε

def Compares {X : Type*} [MetricSpace X] {p : X} (κ : ℝ) (a b : Edge X p)
    (u r : ℝ) : Prop :=
  ∀ s ∈ Ioc 0 a.len, ∀ t ∈ Ioc 0 b.len, s < r → t < r →
    Admissible κ s t (dist (a.path s) (b.path t)) →
      u ≤ ModelCos κ s t (dist (a.path s) (b.path t))

def Pointwise {X : Type*} [MetricSpace X] (κ : ℝ) : Prop :=
  ∀ p : X, ∀ a b : Edge X p, ∃ u r : ℝ, 0 < r ∧ AngleCos a b u ∧ Compares κ a b u r

def LocallyUniform {X : Type*} [MetricSpace X] (κ : ℝ) : Prop :=
  ∀ p : X, ∃ (K : Set X) (r : ℝ), IsCompact K ∧ p ∈ interior K ∧ 0 < r ∧
    ∀ q : X, ∀ a b : Edge X q,
      MapsTo a.path (Icc 0 a.len) K → MapsTo b.path (Icc 0 b.len) K →
      ∃ u : ℝ, AngleCos a b u ∧ Compares κ a b u r

theorem main : ∀ (κ : ℝ) (X : Type) [MetricSpace X] [LocallyCompactSpace X],
    LengthSpace X → Pointwise (X := X) κ → LocallyUniform (X := X) κ := by
  sorry

end OMA.S_mo_511701
