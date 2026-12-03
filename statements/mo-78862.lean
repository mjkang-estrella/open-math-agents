import Mathlib

/-!
# Monodromy after adjoining a right Euler derivative

https://mathoverflow.net/questions/78862

For δ = q d/dq, how are the monodromies of D₀ and D₀δ related, and does
the former determine the latter? The assertion tested below is determination up
to simultaneous change of basis. The proof also gives the general relation in
the lemma period_formula: a transported solution for D₀ acquires one extra
coordinate whose increment is the integral of that solution against dq/q.

An equation of order n+1 is written in monic Euler form, with δ^(n+1)y
equal to the linear combination of the lower Euler derivatives specified by a.
At a nonzero puncture the usual Fuchs pole bounds apply to these coefficients;
at zero they have removable singularities in Euler form. The ambient open
set Ω distinguishes the singularities of the equation from the boundary of
its domain. Monodromy is taken at an ordinary nonzero point, along smooth
based loops. Every homotopy class has such a representative. Transport is
specified by the differential equations for the jet along the loop.
For D₀δ the new coordinate precedes the jet of δy.

There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_78862

open Set Filter
open scoped Topology

abbrev Jet (n : ℕ) := Fin (n+1) → ℂ
abbrev Coeff (n : ℕ) := ℂ → Jet n

def Regular {n : ℕ} (Ω U : Set ℂ) (a : Coeff n) : Prop :=
  IsOpen Ω ∧ IsOpen U ∧ U ⊆ Ω ∧ 0 ∉ U ∧
  (∀ q ∈ U, ∀ i, AnalyticAt ℂ (fun z => a z i) q) ∧
  ∀ b ∈ Ω \ U, ∀ i : Fin (n+1), ∃ g : ℂ → ℂ, AnalyticAt ℂ g b ∧
    ∀ᶠ z in 𝓝[U] b, g z = (if b = 0 then 1 else (z-b)^(n+1-i.val)) * a z i

def Based (U : Set ℂ) (b : ℂ) (q : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 q ∧ (∀ t, q t ∈ U) ∧ q 0 = b ∧ q 1 = b

noncomputable def speed (q : ℝ → ℂ) (t : ℝ) : ℂ := deriv q t / q t

def entry {n : ℕ} (a : Coeff n) (z : ℂ) (v : Jet n) (i : Fin (n+1)) : ℂ :=
  if h : i.val+1 < n+1 then v ⟨i.val+1,h⟩ else ∑ j, a z j * v j

def Parallel {n : ℕ} (a : Coeff n) (q : ℝ → ℂ) (u : ℝ → Jet n) : Prop :=
  ∀ t i, HasDerivAt (fun s => u s i) (speed q t * entry a (q t) (u t) i) t

def Transport {n : ℕ} (a : Coeff n) (q : ℝ → ℂ) (v w : Jet n) : Prop :=
  ∃ u, Parallel a q u ∧ u 0 = v ∧ u 1 = w

def LiftTransport {n : ℕ} (a : Coeff n) (q : ℝ → ℂ) (v w : ℂ × Jet n) : Prop :=
  ∃ u h, Parallel a q u ∧ (∀ t, HasDerivAt h (speed q t * u t 0) t) ∧
    (h 0,u 0) = v ∧ (h 1,u 1) = w

def SameMonodromy {V : Type} [AddCommGroup V] [Module ℂ V] (U : Set ℂ) (b : ℂ)
    (P Q : (ℝ → ℂ) → V → V → Prop) : Prop :=
  ∃ e : V ≃ₗ[ℂ] V, ∀ q, Based U b q → ∀ v w, P q v w ↔ Q q (e v) (e w)

theorem main : ∀ (n : ℕ) (Ω U : Set ℂ) (b : ℂ) (a c : Coeff n),
    b ∈ U → Regular Ω U a → Regular Ω U c →
    SameMonodromy U b (Transport a) (Transport c) →
    SameMonodromy U b (LiftTransport a) (LiftTransport c) := by
  sorry

end OMA.S_mo_78862
