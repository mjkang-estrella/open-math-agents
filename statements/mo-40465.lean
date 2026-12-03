import Mathlib

namespace OMA.S_mo_40465

open Finset Polynomial

/-- https://mathoverflow.net/questions/40465 asks which generating functions and
rational-argument values can occur when the coefficients count kernel dimensions
of bounded integer band matrices recognized by their diagonal windows. The four
automaton states are pairs of signs. A transition reads one two-by-two window;
overlapping signs must match, the first outside sign is positive and the last is
negative. Every permitted entry is an integer from minus two to two, represented
in the rationals to take matrix rank. A subset records the positive internal
edge signs. Family is a finite set of matrices, so no accepting run is counted
twice. Dimension n+1 has n internal signs; dimensions zero and one are excluded
by the window size. The question had no posted answer on MathOverflow.
Credit: @mjkang-estrella -/
def sign (b : Bool) : ℚ := if b then 1 else -1

def nextSign (n : ℕ) (S : Finset ℕ) (i : ℕ) : Bool := decide (i<n ∧ i∈S)

def prevSign (n : ℕ) (S : Finset ℕ) (i : ℕ) : Bool := if i=0 then true else nextSign n S (i-1)

def path (n : ℕ) (S : Finset ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := fun i j =>
  if i=j then sign (prevSign n S i)+sign (nextSign n S i)
  else if i.val+1=j.val then -sign (nextSign n S i)
  else if j.val+1=i.val then -sign (nextSign n S j) else 0

def family (n : ℕ) := (range n).powerset.image (path n)

def accepts {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) : Prop :=
  0<n ∧ (∀ i j : Fin (n+1), i.val+1 < j.val ∨ j.val+1 < i.val → M i j=0) ∧
  ∃ q : Fin (n+1) → Bool × Bool, (q 0).1=true ∧ (q (Fin.last n)).2=false ∧
    ∀ i : Fin n, let l := i.castSucc; let r := i.succ
      (q l).2=(q r).1 ∧ M l l=sign (q l).1+sign (q l).2 ∧
      M l r= -sign (q l).2 ∧ M r l= -sign (q l).2 ∧ M r r=sign (q r).1+sign (q r).2

noncomputable def coeff (n : ℕ) := if n=0 then 0 else ∑ M ∈ family n, (n+1-M.rank)

noncomputable def value (x : ℝ) := x*((Real.sqrt (1-4*x^2))⁻¹-1)

theorem main :
    (∀ n (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ), accepts M ↔ 0<n ∧ M∈family n) ∧
    (∀ x : ℝ, |x|<1/2 → HasSum (fun n => (coeff n:ℝ)*x^(n+1)) (value x)) ∧
    (∀ x : ℝ, |x|<1/2 → (1-4*x^2)*(value x+x)^2=x^2) ∧
    (¬ ∃ P Q : ℂ[X], Q≠0 ∧ ∀ x : ℝ, 0<x → x<1/2 → Q.eval (x:ℂ)*(value x:ℂ)=P.eval (x:ℂ)) ∧
    Irrational (value (1/3)) := by
  sorry

end OMA.S_mo_40465
