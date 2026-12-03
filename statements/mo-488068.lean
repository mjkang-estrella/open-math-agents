import Mathlib

/-!
https://mathoverflow.net/questions/488068 asks whether the polynomial functions
are closed among mean periodic continuous functions on the real line in the
locally convex inductive limit topology. A convolution stage is the kernel of
a nonzero continuous linear operator commuting with all translations. This
is the compactly supported measure description in the question: evaluate the
operator at zero to obtain the compactly supported functional, and translate
the input to recover the full convolution. The span of the stages describes
their directed union. We use the defining locally convex final topology, whose
basic balls come from seminorms continuous on each stage. The ambient space
of continuous functions always has its compact-open topology.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_488068

open Set

abbrev E := C(ℝ,ℂ)
abbrev Op := E →L[ℂ] E

noncomputable def shift (s : ℝ) : Op :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun x : ℝ => x+s,continuous_id.add_const _⟩

def invariant (T : Op) : Prop := ∀ s, T.comp (shift s) = (shift s).comp T

def stage (T : Op) : Prop := T ≠ 0 ∧ invariant T

noncomputable def MP : Submodule ℂ E := ⨆ (T : Op) (_ : stage T), T.ker

noncomputable def polys : Submodule ℂ E :=
  Submodule.span ℂ (range (fun n : ℕ => (⟨fun x : ℝ => (x : ℂ)^n, by fun_prop⟩ : E)))

def intoMP {T : Op} (h : stage T) (f : T.ker) : MP :=
  ⟨f.val, (le_iSup_of_le T (le_iSup_of_le h le_rfl) : T.ker ≤ MP) f.property⟩

def admissible (p : Seminorm ℂ MP) : Prop :=
  ∀ (T : Op) (h : stage T), Continuous (fun f : T.ker => p (intoMP h f))

def limitTopology : TopologicalSpace MP :=
  TopologicalSpace.generateFrom {U | ∃ (p : Seminorm ℂ MP) (x : MP) (r : ℝ),
    admissible p ∧ 0 < r ∧ U = {y | p (y-x) < r}}

theorem main : @IsClosed MP limitTopology {f : MP | f.val ∈ polys} := by
  sorry

end OMA.S_mo_488068
