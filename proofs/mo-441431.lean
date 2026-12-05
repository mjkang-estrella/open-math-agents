import OMAStatements.S_mo_441431
import Mathlib

open OMA.S_mo_441431 in
theorem OMA.solution : type_of% @OMA.S_mo_441431.main := by
  intro K G H D V _ _ _ _ _ _ _ _ _ dual i j coords hi hj coG coH _ _ hcomm
  let _ : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End K V) := LieAlgebra.ofAssociativeAlgebra
  intro ρ τ
  have hdec : ∀ d : D, d = i (coords d).1 + j (coords d).2 := by
    intro d
    apply coords.injective
    rw [map_add, hi, hj]
    simp
  constructor
  · intro hcompat
    let Lf : D →ₗ[K] Module.End K V :=
      (ρ.toLinearMap ∘ₗ LinearMap.fst K G H + τ.toLinearMap ∘ₗ LinearMap.snd K G H) ∘ₗ
        coords.toLinearMap
    have hLf : ∀ d, Lf d = ρ (coords d).1 + τ (coords d).2 := fun d => rfl
    have hLi : ∀ x, Lf (i x) = ρ x := by intro x; rw [hLf, hi]; simp
    have hLj : ∀ a, Lf (j a) = τ a := by intro a; rw [hLf, hj]; simp
    let π : D →ₗ⁅K⁆ Module.End K V :=
      { Lf with
        map_lie' := by
          intro d d'
          show Lf ⁅d, d'⁆ = ⁅Lf d, Lf d'⁆
          rw [hdec d, hdec d']
          set g := (coords d).1
          set h := (coords d).2
          set g' := (coords d').1
          set h' := (coords d').2
          have e1 : ⁅j h, i g'⁆ = -(j (coG g' h) - i (coH h g')) := by
            rw [← lie_skew, hcomm]
          simp only [lie_add, add_lie, ← LieHom.map_lie, hcomm, e1, map_add, map_sub, map_neg,
            hLi, hLj]
          rw [← lie_skew (τ h) (ρ g'), hcompat g h', hcompat g' h] <;> abel }
    refine ⟨π, ⟨LieHom.ext hLi, LieHom.ext hLj⟩, ?_⟩
    rintro π' ⟨h1, h2⟩
    apply LieHom.ext
    intro d
    rw [hdec d, map_add, map_add]
    have e1 : π' (i (coords d).1) = ρ (coords d).1 := by rw [← h1]; rfl
    have e2 : π' (j (coords d).2) = τ (coords d).2 := by rw [← h2]; rfl
    rw [e1, e2]
    show ρ (coords d).1 + τ (coords d).2 = Lf (i (coords d).1) + Lf (j (coords d).2)
    rw [hLi, hLj]
  · rintro ⟨π, ⟨h1, h2⟩, _⟩ x a
    have e1 : ∀ x, π (i x) = ρ x := fun x => by rw [← h1]; rfl
    have e2 : ∀ a, π (j a) = τ a := fun a => by rw [← h2]; rfl
    rw [← e1, ← e2, ← LieHom.map_lie, hcomm, map_sub, e1, e2]
