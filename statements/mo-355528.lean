import Mathlib

/-!
# The two coordinates of the universal extension of Thompson's group T

https://mathoverflow.net/questions/355528

Why can one use the Euler cocycle and a representative A of the other integral
basis class α as the cocycle for the group law? The given identifications of
second homology with a free group of rank two and of the two cohomology
generators enter as hypotheses, together with the stated universal property.
The conclusion is the actual change of coordinates in the multiplication law:
a change of basis in the central kernel and a change of section in the extension.

T is the group of dyadic piecewise linear orientation preserving circle maps.
The subdivision condition describes lifts on one full period, with dyadic
breakpoints, dyadic initial image and slopes integral powers of two. The Euler
cocycle is the carry for lifts normalized at zero: the composite lift crosses
one when the representative of xy(0) precedes that of x(0) in the unit interval.
Cohomologous means that two inhomogeneous cocycles differ by a coboundary.

There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_355528

abbrev Circle := AddCircle (1 : ℝ)

def Dyadic (x : ℝ) : Prop := ∃ (m : ℤ) (n : ℕ), x = m / (2:ℝ)^n

def PiecewiseDyadic (g : Equiv.Perm Circle) : Prop :=
  ∃ (n : ℕ) (t : Fin (n+1) → ℝ) (F : ℝ → ℝ),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧ (∀ i, Dyadic (t i)) ∧
    Dyadic (F 0) ∧ F 1 = F 0 + 1 ∧
    (∀ i : Fin n, ∃ k : ℤ, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ),
      F x = F (t i.castSucc) + (2:ℝ)^k * (x-t i.castSucc)) ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, g (x : Circle) = (F x : Circle)

def Thompson : Subgroup (Equiv.Perm Circle) := Subgroup.closure {g | PiecewiseDyadic g}

abbrev T := ↥Thompson
abbrev H := ℤ × ℤ
abbrev Cochain (A : Type) := T × T → A

noncomputable def eu (p : T × T) : ℤ :=
  let repr := fun z : Circle => ((AddCircle.equivIco (1:ℝ) 0 z).val)
  if repr (p.1.val (p.2.val 0)) < repr (p.1.val 0) then 1 else 0

def Cocycle {A : Type} [AddCommGroup A] (c : Cochain A) : Prop :=
  c ∈ groupCohomology.cocycles₂ (Rep.trivial ℤ T A)

def Cohomologous {A : Type} [AddCommGroup A] (c d : Cochain A) : Prop :=
  ∃ s : T → A, ∀ x y, c (x,y) = d (x,y) + s x + s y - s (x*y)

def BasisClasses (a : Cochain ℤ) : Prop := Cocycle eu ∧ Cocycle a ∧
  ∀ c : Cochain ℤ, Cocycle c →
    ∃! b : H, Cohomologous c (fun p => b.1 * eu p + b.2 * a p)

def Universal (u : Cochain H) : Prop := Cocycle u ∧
  ∀ (A : Type) [AddCommGroup A] (c : Cochain A), Cocycle c →
    ∃! f : H →+ A, Cohomologous (fun p => f (u p)) c

theorem main : ∀ (a : Cochain ℤ) (u : Cochain H), BasisClasses a → Universal u →
    ∃ (e : H ≃+ H) (s : T → H), ∀ (z z' : H) (x y : T),
      e (z + z' + u (x,y)) + s (x*y) =
        (e z + s x) + (e z' + s y) + (eu (x,y), a (x,y)) := by
  sorry

end OMA.S_mo_355528
