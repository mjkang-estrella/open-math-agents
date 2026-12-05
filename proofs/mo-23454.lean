import OMAStatements.S_mo_23454
import Mathlib

open OMA.S_mo_23454 in
theorem OMA.solution : type_of% @OMA.S_mo_23454.main := by
  refine ⟨fun _ => (0, 0), fun p => (0, p.1), contDiff_const, contDiff_const.prodMk contDiff_fst, ?_⟩
  rintro ⟨g, k, hg, hk, hkg, hgk, hD⟩
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have D : ∀ (q : E) (u : P), fderiv ℝ g q (u, 0) = g q * (q.1.1 * u.2) := by
    intro q u
    have := hD q u
    simpa [liftV] using this
  have hpath1 : ∀ (p2 z t : ℝ), HasDerivAt (fun t : ℝ => g ((t, p2), z)) 0 t := by
    intro p2 z t
    have hp : HasDerivAt (fun t : ℝ => (((t, p2), z) : E)) (((1, 0), 0) : E) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p2)).prodMk (hasDerivAt_const t z)
    have := (hgd ((t, p2), z)).hasFDerivAt.comp_hasDerivAt t hp
    rw [D] at this
    exact this.congr_deriv (by ring)
  have hpath2 : ∀ (t z s : ℝ), HasDerivAt (fun s : ℝ => g ((t, s), z)) (g ((t, s), z) * t) s := by
    intro t z s
    have hp : HasDerivAt (fun s : ℝ => (((t, s), z) : E)) (((0, 1), 0) : E) s :=
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)).prodMk (hasDerivAt_const s z)
    have := (hgd ((t, s), z)).hasFDerivAt.comp_hasDerivAt s hp
    rw [D] at this
    exact this.congr_deriv (by ring)
  have hconst : ∀ t s z : ℝ, g ((t, s), z) = g ((0, s), z) := by
    intro t s z
    have hdiff : Differentiable ℝ (fun t : ℝ => g ((t, s), z)) :=
      fun t => (hpath1 s z t).differentiableAt
    exact is_const_of_deriv_eq_zero hdiff (fun t => (hpath1 s z t).deriv) t 0
  have hzero : ∀ s z : ℝ, g ((1, s), z) = 0 := by
    intro s z
    have hfun : (fun s : ℝ => g ((1, s), z)) = (fun s : ℝ => g ((0, s), z)) := by
      funext s
      exact hconst 1 s z
    have h1 := (hpath2 1 z s).deriv
    have h0 := (hpath2 0 z s).deriv
    rw [hfun, h0] at h1
    simpa using h1.symm
  have hall : ∀ q : E, g q = 0 := by
    rintro ⟨⟨t, s⟩, z⟩
    rw [hconst t s z, ← hconst 1 s z, hzero]
  have := hgk (0, 0) 1
  rw [hall] at this
  exact zero_ne_one this
