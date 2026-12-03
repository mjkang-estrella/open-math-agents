import Mathlib

/-!
https://mathoverflow.net/questions/180459 asks whether maximum likelihood
still has an optimal rate outside regular models, whether another
estimator can improve on it on a positive-measure set, and whether a
rescaled limiting error law is guaranteed. This example has no
consistency at all on the whole interval [2/5,3/5], although the
empirical mean has exact squared-error risk p(1-p)/n there.

One observation is a sequence of bits. The real parameter set is the
disjoint union of that interval and the integers j+2. At an interval
parameter p the zeroth coin has bias p. At parameter j+2 the (j+1)-st
coin has bias 3/4. Every other coin is fair and all flips are
independent. We arrange n independent observations by columns. Their
likelihood relative to fair flips is a product of n one-flip density
ratios for the sole distinguished column. Almost surely a fair column
contains all heads, and every likelihood maximizer is then at distance
at least one from the true interval parameter. Thus even tightness of
the error after multiplication by a positive power of n can fail.
Bananach gave a Gaussian mixture counterexample on MathOverflow.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_180459

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev Mid := Icc (2/5 : ℝ) (3/5)
abbrev Param := Mid ⊕ ℕ
abbrev Col (n : ℕ) := Fin n → Bool
abbrev Sample (n : ℕ) := ℕ → Col n

def number : Param → ℝ
  | .inl p => p.val
  | .inr j => (j:ℝ)+2

def coord : Param → ℕ
  | .inl _ => 0
  | .inr j => j+1

noncomputable def bias : Param → unitInterval
  | .inl p => ⟨p.val, by obtain ⟨h,k⟩ := p.property; constructor <;> linarith⟩
  | .inr _ => ⟨3/4, by constructor <;> norm_num⟩

noncomputable def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
noncomputable def coin (p : unitInterval) := bernoulliMeasure true false p
noncomputable def columnLaw (n : ℕ) (p : unitInterval) : Measure (Col n) :=
  Measure.pi (fun _ => coin p)

noncomputable def reference (n : ℕ) : Measure (Sample n) :=
  haveI : IsProbabilityMeasure (coin half) := by unfold coin; infer_instance
  haveI : IsProbabilityMeasure (columnLaw n half) := by unfold columnLaw; infer_instance
  Measure.infinitePi (fun _ => columnLaw n half)

noncomputable def factor {n : ℕ} (p : unitInterval) (a : Col n) : ℝ :=
  ∏ i, if a i then 2*(p:ℝ) else 2*(1-(p:ℝ))

noncomputable def likelihood {n : ℕ} (θ : Param) (x : Sample n) : ℝ :=
  factor (bias θ) (x (coord θ))

noncomputable def law (n : ℕ) (θ : Param) : Measure (Sample n) :=
  (reference n).withDensity (fun x => ENNReal.ofReal (likelihood θ x))

noncomputable def estimate {n : ℕ} (x : Sample n) : ℝ :=
  (∑ i, if x 0 i then (1:ℝ) else 0)/n

theorem main : (∀ n θ, IsProbabilityMeasure (law n θ) ∧
    (law n θ).map (fun x => x (coord θ)) = columnLaw n (bias θ)) ∧
    ∀ (n : ℕ), 0<n → ∀ p : Mid,
    (∫ x, (estimate x-p.val)^2 ∂law n (.inl p)) = p.val*(1-p.val)/n ∧
    ∀ᵐ x ∂law n (.inl p),
      (∃ θ : Param, ∀ η, likelihood η x ≤ likelihood θ x) ∧
      ∀ θ : Param, (∀ η, likelihood η x ≤ likelihood θ x) → 1 ≤ |number θ-p.val| := by
  sorry

end OMA.S_mo_180459
