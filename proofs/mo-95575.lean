import OMAStatements.S_mo_95575
import Mathlib

open Set
open OMA.S_mo_95575

theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  constructor
  · intro h X Y Z _ hY _
    obtain ⟨y,hy⟩ := hY
    ext a
    simp only [setMul, mem_image2]
    constructor
    · rintro ⟨_, ⟨x,hx,y',_,rfl⟩, z,hz,rfl⟩
      exact ⟨x,hx,z,hz,(h x y' z).symm⟩
    · rintro ⟨x,hx,z,hz,rfl⟩
      exact ⟨x*y,⟨x,hx,y,hy,rfl⟩,z,hz,h x y z⟩
  · rintro ⟨x⟩
    refine ⟨{x}, ∅, {x}, ?_⟩
    simp [setMul]
