import OMAStatements.S_mo_490873
import Mathlib

namespace OMA.X_mo_490873

private theorem convolution {G : Type} [Group G] [Fintype G]
    (f g : MonoidAlgebra ℤ G) (x : G) :
    (f*g).coeff x = ∑ y : G, f.coeff y * g.coeff (y⁻¹*x) := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro i
  simp

end OMA.X_mo_490873

open OMA.X_mo_490873 in
theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  intro G _ _
  constructor
  · intro A f g hf hg a ha x
    rw [convolution,convolution]
    let e : G ≃ G := a.toEquiv
    let F (y : G) := f.coeff y * g.coeff (y⁻¹*(a x))
    change ∑ y, F y = _
    rw [← e.sum_comp F]
    apply Finset.sum_congr rfl
    intro y _
    change f.coeff (a y) * g.coeff ((a y)⁻¹ * a x) = _
    rw [← map_inv, ← map_mul, hf a ha, hg a ha]
  · intro H f g hf hg a ha b hb x
    rw [convolution,convolution]
    let e : G ≃ G := Equiv.mulLeft a
    let F (y : G) := f.coeff y * g.coeff (y⁻¹*(a*x*b))
    change ∑ y, F y = _
    rw [← e.sum_comp F]
    apply Finset.sum_congr rfl
    intro y _
    change f.coeff (a*y) * g.coeff ((a*y)⁻¹*(a*x*b)) = _
    have hc : (a*y)⁻¹*(a*x*b) = (y⁻¹*x)*b := by group
    rw [hc]
    have hF : f.coeff (a*y) = f.coeff y := by simpa using hf a ha 1 H.one_mem y
    have hG : g.coeff ((y⁻¹*x)*b) = g.coeff (y⁻¹*x) := by
      simpa using hg 1 H.one_mem b hb (y⁻¹*x)
    rw [hF,hG]
